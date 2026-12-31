# ts a file that came from discord.gg/tbjBPTRnp
"""Generate decoding-only VM walkers and build graphs from their complete paths."""
import re
from collections import defaultdict
from dataclasses import dataclass, field

from ir import decrypts, EXPR, FIELD, SWITCH, Step, closure_target
import native
from lift import lift
from vm import dispatch_limit, loop_body


def concrete(vm, text):
    text = re.sub(r"REG\[(" + FIELD + r")\]", lambda m: vm.reg + "[" + operand(vm, m[1]) + "]", text)
    return re.sub(FIELD, lambda m: operand(vm, m[0]), text)


def abstract(vm, text):
    match = EXPR.fullmatch(text)
    if match:
        operator = match[3] or (match[1] or "").strip()
        args = [match[2]] + ([match[4]] if match[4] else [])
        return '__abstract152("' + operator + '",' + ",".join(concrete(vm, arg) for arg in args) + ")"
    return "__unknown152"


def equality(vm, text):
    """Extra branch arguments for `register == literal`: one side fixes the register's value."""
    match = re.fullmatch(r"(?:REG\[(?P<a>" + FIELD + r")\](?P<o>==|~=)(?P<b>" + FIELD + r")"
                         r"|(?P<d>" + FIELD + r")(?P<p>==|~=)REG\[(?P<c>" + FIELD + r")\])", text)
    if not match:
        return ""
    name, literal, sign = match["a"] or match["c"], match["b"] or match["d"], match["o"] or match["p"]
    return "," + vm.reg + "," + operand(vm, name) + "," + operand(vm, literal) + "," + ("true" if sign == "==" else "false")


def slot(vm, item):
    """Register index expression of an R operand from lift.py."""
    name, _, shift = item[1:].partition("+")
    return operand(vm, name) + ("+" + shift if shift else "")


def source(vm, item):
    """Decoder value of an operand; captured variables stay unknown."""
    if item.startswith("R"):
        return vm.reg + "[" + slot(vm, item) + "]"
    if item.startswith("L"):
        number = vm.private_registers().get(item[len("L@__local_"):]) if item.startswith("L@__local_") else None
        return vm.reg + "[" + str(number) + "]" if number else operand(vm, item[1:])
    if item in ("=true", "=false") or re.fullmatch(r"=\d+(?:\.\d+)?", item):
        return item[1:]
    if item[0] in "UE" and item[1] == "@":
        # A captured variable: known only when it is a key constant the parent set up.
        return "__captured152(" + operand(vm, item[1:]) + ")"
    return "__nil152" if item == "=nil" else "__unknown152"


def updates(vm, part):
    """Walker code with the register effects of one non-control handler part."""
    try:
        sym = lift(part)
    except ValueError:
        return None
    if sym.kind == "close":
        return "__close152(" + ",".join([vm.reg] + [slot(vm, a) for a in sym.args if a.startswith("R")]) + ");"
    if sym.kind == "array":
        base, count, _, spread = sym.span
        return "__escaperange152(" + vm.reg + "," + operand(vm, base) + "," + operand(vm, count) + ");"
    if sym.kind in ("set", "store"):
        return "__escape152(" + ",".join(source(vm, a) for a in sym.args) + ");"
    if sym.kind == "vm":
        return ""
    if sym.kind == "leave":
        return "__leave152();"
    if sym.kind in ("return", "tail"):
        return leaving(vm, sym) + "__end152(" + vm.reg + ");do return end;"
    if sym.kind in ("clear", "collect"):
        base, last = operand(vm, sym.span[0]), operand(vm, sym.span[1])
        if sym.kind == "clear":
            return "__clear152(" + vm.reg + "," + base + "," + last + ");"
        return ("__escaperange152(" + vm.reg + "," + base + "-1," + last + "-" + base + "+1);"
                + "__invalidate152(" + vm.reg + "," + slot(vm, sym.out[0]) + ",1);")
    outs = [slot(vm, x) for x in sym.out if x.startswith("R")]
    code = effects(vm, sym, outs)
    if code is None:
        return None
    wrote = "".join("__wrote152(" + operand(vm, x[1:]) + ");" for x in sym.out if x[0] in "UE" and x[1] == "@")
    if any(x[0] in "UE" and x[1] == "@" for x in sym.out):
        wrote += "__escape152(" + ",".join(source(vm, a) for a in sym.args) + ");"
    called = "__called152(" + vm.reg + ");" if sym.kind in ("call", "pack") else ""
    return code + wrote + called


def plain(args):
    """The arguments before a packed rest, and whether there is one."""
    for i, arg in enumerate(args):
        if arg.startswith("*"):
            return args[:i], "true"
    return args, "false"


def leaving(vm, sym):
    """Note what a function hands back, or the call it ends with."""
    if sym.span:
        base, count, extra, spread = sym.span
        size = operand(vm, count)
        if sym.kind == "return":
            return "__returnedrange152(" + ",".join([vm.reg, operand(vm, base), "nil" if spread else size]) + ");"
        size += "-1" if spread else ""
        return "__tailrange152(" + ",".join([vm.reg, operand(vm, base), size, str(spread).lower()]) + ");"
    args, spread = plain(sym.args)
    values = ",".join([spread] + [source(vm, a) for a in args])
    return "__returned152(" + values + ");" if sym.kind == "return" else "__tail152(" + values + ");"


def effects(vm, sym, outs):
    known = {
        "expr": lambda: ['__abstract152("' + sym.detail + '",' + ",".join(source(vm, a) for a in sym.args) + ")"]
        if sym.detail else [source(vm, a) for a in sym.args],
        "not": lambda: ['__abstract152("not",__abstract152("' + sym.detail + '",'
                        + ",".join(source(vm, a) for a in sym.args) + "))"],
        "table": lambda: ["__table152"],
        "bit": lambda: ["__bit152(" + sym.detail + "," + ",".join(source(vm, a) for a in sym.args) + ")"],
        "uint32": lambda: ["__uint32152(" + source(vm, sym.args[0]) + ")"],
        "get": lambda: ["__field152(" + ",".join(source(vm, a) for a in sym.args) + ")"],
        "u32mul": lambda: ["__multiply152(" + ",".join(source(vm, a) for a in sym.args) + ")"],
    }.get(sym.kind)
    if sym.kind == "call" and len(outs) == 1 and not any(a.startswith("*") for a in sym.args):
        known = lambda: ["__one152(" + ",".join(source(vm, a) for a in sym.args) + ")"]
    elif sym.kind == "call" and not sym.span and not any(a.startswith("*") for a in sym.args) and outs:
        fn = source(vm, sym.args[0])
        deps = "," + fn[len(vm.reg) + 1:-1] if fn.startswith(vm.reg + "[") else ""
        return "do local " + ",".join(f"o{i}_152" for i in range(len(outs))) + "=__calls152(" + ",".join(
            [str(len(outs))] + [source(vm, a) for a in sym.args]) + ");" + "".join(
            "__depends152(" + out + deps + ");" + vm.reg + "[" + out + "]=" + f"o{i}_152;" for i, out in enumerate(outs)
        ) + "end;"
    if known and outs:
        values = known()
        joint = len(values) != len(outs)
        code = ""
        for out, value in zip(outs, values):
            code += "__depends152(" + ",".join(
                [out] + [source(vm, a)[len(vm.reg) + 1:-1] for a, v in zip(sym.args, sym.args if len(values) == 1 else values)
                         if source(vm, a).startswith(vm.reg + "[") and (len(values) == 1 or source(vm, a) == value)]) + ");"
        if joint:
            raise ValueError("inconsistent lifted outputs")
        return code + ",".join(vm.reg + "[" + out + "]" for out in outs) + "=" + ",".join(values) + ";"
    if sym.kind == "args":
        base, count = operand(vm, sym.span[0]), operand(vm, sym.span[1])
        return "__arguments152(" + vm.reg + "," + base + "," + count + ");"
    code = ""
    if sym.kind in ("call", "pack") and sym.args:
        args, spread = plain(sym.args)
        code = "__site152(" + ",".join([spread] + [source(vm, a) for a in args]) + ");"
    elif sym.kind in ("call", "pack") and sym.span and not (sym.results and not sym.span[3]):
        spread = sym.span[3]
        code = "__siterange152(" + ",".join([
            vm.reg, operand(vm, sym.span[0]), operand(vm, sym.span[1]) + ("-1" if spread else ""), str(bool(spread)).lower()
        ]) + ");"
    code += "".join("__invalidate152(" + vm.reg + "," + out + ",1);" for out in outs)
    if sym.results:
        base, count = (operand(vm, x) for x in sym.results)
        if sym.span and not sym.span[3]:
            return code + "__callrange152(" + vm.reg + "," + base + "," + operand(vm, sym.span[1]) + "," + count + ");"
        code += "__invalidate152(" + vm.reg + "," + base + "," + count + ");"
    return code


def watched(vm):
    """Handlers whose register operand decides which code runs next: "loop:opcode" -> operand."""
    found = []
    for loop, desc in enumerate(vm.loops, 1):
        for opcode in range(min(dispatch_limit(desc) + 2, 256)):
            match = re.fullmatch(r"(?:@__local_\w+|PC)=REG\[@(" + FIELD[1:] + r")\];", vm.handler(loop, opcode))
            if match:
                found.append(f'["{loop + vm.offset}:{opcode}"]="{match[1]}"')
    return "{" + ",".join(found) + "}"


def makers(vm):
    """Handlers that create a guest function."""
    found = []
    for loop, desc in enumerate(vm.loops, 1):
        for opcode in range(min(dispatch_limit(desc) + 2, 256)):
            if any(is_closure(part) for part in Step.parts(vm.handler(loop, opcode))):
                found.append(f'"{loop + vm.offset}:{opcode}"')
    return "{" + ",".join(found) + "}"


def captured_values(vm, params):
    """Arguments naming the captured-variable list and the two fields of a cell."""
    for loop, desc in enumerate(vm.loops, 1):
        for opcode in range(min(dispatch_limit(desc) + 2, 256)):
            match = re.fullmatch(
                r"(\w+)=(\w+)\[" + FIELD + r"\];REG\[" + FIELD + r"\]=\1\[(\d+)\]\[\1\[(\d+)\]\];", vm.handler(loop, opcode)
            )
            if match and match[2] in params:
                return "," + ",".join(match.group(2, 3, 4))
    return ""


def key_uses(vm, loop, opcode):
    """Decrypting code needs the exact value of a private variable; copying it does not."""
    text = vm.handler(loop, opcode)
    code = ""
    for name, number in vm.private_registers().items():
        if re.search(r"(?<![.\w])" + name + r"\b", text) and not re.search(r"\blocal [\w,]*\b" + name + r"\b", text):
            code += name + "=__uses152(" + vm.reg + "," + str(number) + ");"
    return code


def is_closure(part):
    fields = {f: "n:4" for f in re.findall(FIELD, part)}
    try:
        return Step(0, 1, 1, 0, {}, part, reads=fields).decode_part(part, 0).kind == "closure"
    except (KeyError, ValueError, IndexError):
        return False


def control(vm, part):
    """Walker code for a part that chooses the next instruction, or None."""
    simple = re.fullmatch(r"PC=(" + FIELD + r");", part)
    if simple:
        return vm.pc + "=" + operand(vm, simple[1]) + ";"
    indirect = re.fullmatch(r"PC=REG\[(" + FIELD + r")\];", part)
    if indirect:
        return vm.pc + "=__jump152(" + vm.reg + "," + operand(vm, indirect[1]) + ");"
    if SWITCH.fullmatch(part):
        return re.sub(r"\bPC\b", vm.pc, concrete(vm, part)).replace("break;", "do break end;")
    test = re.fullmatch(
        r"(?:if (?P<a>.+?)\s*then PC=(?P<b>" + FIELD + r")(?P<k>-\d+)?;end;"
        r"|PC=if (?P<c>.+?)\s*then (?P<d>" + FIELD + r")\s*else (?P<e>" + FIELD + r");)", part
    )
    if test:
        condition = (test["a"] or test["c"]).strip()
        invert = condition.startswith("not(") and condition.endswith(")")
        if invert:
            condition = condition[4:-1]
        if not EXPR.fullmatch(condition):
            return None
        plain = re.fullmatch(r"(not )?REG\[(" + FIELD + r")\]", condition)
        extra = equality(vm, condition) or (
            "," + vm.reg + "," + operand(vm, plain[2]) + ",__truth152," + ("false" if plain[1] else "true") if plain else "")
        code = "if " + ("not " if invert else "") + "__branch152(" + abstract(vm, condition) + extra + ") then "
        # A fused handler jumps to the target less what it adds to PC at its end.
        code += vm.pc + "=" + operand(vm, test["b"] or test["d"]) + (test["k"] or "") + ";"
        if test["e"]:
            code += "else " + vm.pc + "=" + operand(vm, test["e"]) + ";"
        return code + "end;"
    fields = re.findall(FIELD, part)
    if "else PC=" in part and "then REG[" in part:
        yes = re.search(r"then REG\[.*?;PC(?:,\w+)?=(" + FIELD + ")", part)
        no = re.search(r"else PC=(" + FIELD + ")", part)
        if not yes or not no:
            return None
        base = operand(vm, next(f for f in fields if not f.startswith("@__local_")))
        numeric = "true" if re.search(r"\b\w+(?:=\w+\+|\+=)\w+;", part) else "false"
        return (
            "if __next152(" + vm.reg + "," + base + "," + str(part.count("]=")) + "," + numeric + ") then "
            + vm.pc + "=" + operand(vm, yes[1]) + ";else " + vm.pc + "=" + operand(vm, no[1]) + ";end;"
        )
    numeric = "+2]+0;" in part and "+1]+0;" in part
    if numeric or ("{[" in part and "+2]" in part and "PC" in part and "REG[" in part):
        jump = re.search(r"(?:\bPC(?:,\w+)?=|\w+,PC=[^;,]*,)(" + FIELD + ")", part)
        if jump:
            return (
                "__for152(" + vm.reg + "," + operand(vm, fields[0]) + "," + ("true" if numeric else "false") + ");"
                + vm.pc + "=" + operand(vm, jump[1]) + ";"
            )
    return None


def instruction(vm, loop, opcode):
    raw = vm.raw_handler(loop, opcode)
    handler = vm.handler(loop, opcode)
    if not handler:
        return raw
    if decrypts(handler):
        # Decrypts later instructions: the walker needs the real effect, and a note of which
        # instructions changed, because two paths can decrypt one block with different keys.
        block = re.match(
            r"(\w+),(\w+)=(" + FIELD + r")\+1,(.+?);local (\w+)=PC;for \w+=1,(\w+)\[\5\],1 do ", handler
        )
        if not block:
            return raw
        return (
            "__patch152(" + operand(vm, block[3]) + "," + block[6] + "[" + vm.pc + "],"
            + concrete(vm, block[4]) + ("" if re.search(r"[*/%]|\+(?!1\b)", handler[block.end():]) else ",true") + ");" + raw
        )
    key = re.fullmatch(r"@__local_(\w+)=REG\[(" + FIELD + r")\];", handler)
    if key:
        number = str(vm.private_registers()[key[1]])
        return (
            '__instruction152({"' + key[2] + '","@__local_' + key[1] + '"},{},' + operand(vm, key[2]) + ",__keyname152("
            + number + "));" + key[1] + "=__key152(" + vm.reg + "," + operand(vm, key[2]) + "," + number + ");"
        )
    parts = Step.parts(handler)
    reads, names, body = [], [], ""
    for part in parts:
        fields = re.findall(FIELD, part)
        if is_closure(part):
            fields = [closure_target(part)]
            base = operand(vm, fields[0])
            text = re.sub(r"\bPC\b", vm.pc, re.sub(r"\bREG\b", vm.reg, concrete(vm, part)))
            code = (
                vm.track_captures(re.sub(re.escape(vm.pc) + r"\+=\d+;$", "", text))
                + "local made152=__made152(" + vm.reg + "[" + base + "]);__depends152(" + base + ");" + vm.reg + "[" + base + "]=made152;"
            )
        else:
            code = control(vm, part)
            if code is not None:
                if "else PC=" in part and "then REG[" in part:
                    fields = [f for f in fields if not f.startswith("@__local_")]
            else:
                code = updates(vm, part)
        if code is None:
            moves = re.search(r"\bPC\b(?!\+=)", part) or "return" in part or "break" in part
            code = '__lost152(' + vm.reg + ',"' + str(loop + vm.offset) + ":" + str(opcode) + '",' + ("true" if moves else "false") + ");"
        body += code
        names += [f for f in fields if f not in names and not f.startswith("@__num")]
    for name in names:
        column, _, offset = name[1:].partition(":")
        index = vm.pc + ("+" + offset if offset else "")
        private = column[len("__local_"):] if column.startswith("__local_") else None
        if private in vm.private_registers():
            reads.append("__keyname152(" + str(vm.private_registers()[private]) + ")")
        elif column.startswith("__var_"):
            reads.append(operand(vm, name))
        else:
            reads.append(private or column + "[" + index + "]")
    helpers = []
    for part in parts:
        try:
            sym = lift(part)
        except ValueError:
            continue
        if sym.kind == "bit":
            helpers.append(sym.detail + "=" + sym.detail)
    extra = sum(map(int, re.findall(r"\bPC(?:\+=|(?:,\w+)*=PC\+)(\d+)[;,]", handler)))
    # One call can take at most some 200 values: a combined instruction can have more operands.
    calls = "".join(
        "__instruction152({" + ",".join('"' + f + '"' for f in names[i:i + 100]) + "},{"
        + (",".join(helpers) if not i else "") + "}"
        + "".join("," + value for value in reads[i:i + 100]) + ");"
        for i in range(0, max(len(names), 1), 100)
    )
    # Keep the dispatcher's working values up to date, whichever form of the handler is used.
    rewrite = getattr(vm, "analyses", {}).get((loop, opcode)) if follows_state(vm) else None
    state = rewrite.walker(lambda f: operand(vm, f)) if rewrite else ""
    return (
        state + calls + body
        + (vm.pc + "=" + vm.pc + "+" + str(extra) + ";" if extra else "")
    )


def follows_state(vm):
    """Whether some handler takes over a working value from the one before it (fused.py)."""
    if not getattr(vm, "state_vars", ()):
        return False
    if not hasattr(vm, "state_followed"):
        for loop in range(1, len(vm.loops) + 1):
            for opcode in range(min(dispatch_limit(vm.loops[loop - 1]) + 2, 256)):
                try:
                    vm.handler(loop, opcode)
                except ValueError:
                    pass
        vm.state_followed = any(rewrite.inputs for rewrite in vm.rewrites.values())
    return vm.state_followed


def operand(vm, name):
    column, _, offset = name[1:].partition(":")
    if column.startswith("__num"):
        return column[len("__num"):]
    if column.startswith("__var_"):
        return "__v152_" + column[len("__var_"):]
    if column.startswith("__local_"):
        return column[len("__local_"):]
    return column + "[" + vm.pc + ("+" + offset if offset else "") + "]"


def factory_parameters(vm):
    factory = list(re.finditer(r"\[\d+\]=function\(([\w,]+)\)", vm.code[:vm.entry]))[-1]
    end = vm.code.rindex("local function ", factory.end(), vm.entry)
    return visible_locals(vm.code[factory.end():end], factory[1].split(","))


def visible_locals(prefix, parameters):
    """Collect only bindings still in scope at the inserted VM walker."""
    token_pattern = re.compile(
        r'--\[(?P<c>=*)\[.*?\](?P=c)\]|--[^\r\n]*|\[(?P<s>=*)\[.*?\](?P=s)\]|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_]\w*|[^\s]',
        re.S,
    )
    tokens = [m[0] for m in token_pattern.finditer(prefix) if not m[0].startswith("--")]
    scopes = [dict.fromkeys(parameters)]
    index = 0
    while index < len(tokens):
        token = tokens[index]
        if token == "local":
            cursor = index + 1
            if tokens[cursor] == "function":
                scopes[-1][tokens[cursor + 1]] = None
            else:
                while cursor < len(tokens) and re.fullmatch(r"[A-Za-z_]\w*", tokens[cursor]):
                    scopes[-1][tokens[cursor]] = None
                    cursor += 1
                    if cursor >= len(tokens) or tokens[cursor] != ",":
                        break
                    cursor += 1
        elif token == "function":
            cursor = index + 1
            while cursor < len(tokens) and tokens[cursor] != "(":
                cursor += 1
            bindings = {}
            cursor += 1
            while cursor < len(tokens) and tokens[cursor] != ")":
                if re.fullmatch(r"[A-Za-z_]\w*", tokens[cursor]):
                    bindings[tokens[cursor]] = None
                cursor += 1
            scopes.append(bindings)
            index = cursor
        elif token in ("if", "do", "repeat"):
            scopes.append({})
        elif token in ("else", "elseif"):
            scopes[-1] = {}
        elif token in ("end", "until"):
            if len(scopes) == 1:
                raise ValueError("VM factory scope ended before closure")
            scopes.pop()
        index += 1
    return list(dict.fromkeys(name for scope in scopes for name in scope))


def walker(vm):
    edits = []

    fetched = {m.start() for m in vm.fetch.finditer(vm.body)}
    for match in re.finditer("while true do ", vm.body):
        if match.start() in fetched:
            continue
        tail = loop_body(vm.body[match.end():])
        if tail.endswith("return false,false;") and tail.count("return ") == 1:
            edits.append((match.start(), match.end() + len(tail), "do __end152();return;"))
        else:
            raise ValueError("unrecognized terminal VM loop")
    for loop, match in enumerate(vm.fetch.finditer(vm.body), 1):
        desc = vm.loops[loop - 1]
        limit = dispatch_limit(desc)
        cases = []
        for opcode in range(limit + 1):
            body = key_uses(vm, loop, opcode) + instruction(vm, loop, opcode)
            if cases and cases[-1][1] == body:
                cases[-1] = (opcode, body)
            else:
                cases.append((opcode, body))
        fallback = key_uses(vm, loop, limit + 1) + instruction(vm, loop, limit + 1) if limit < 255 else '__unsupported152("invalid decode opcode");'
        dispatch = ""
        for index, (upper, body) in enumerate(cases):
            if len(cases) == 1 and body == fallback:
                dispatch += "do " + body + "end;"
            else:
                dispatch += ("elseif " if index else "if ") + desc.variable + "<=" + str(upper) + " then " + body
        if len(cases) == 1 and cases[0][1] != fallback:
            dispatch += "else " + fallback + "end;"
        elif len(cases) > 1:
            dispatch += "else " + fallback + "end;"
        replacement = (
            match[0]
            + "if not __visit152("
            + str(loop + vm.offset)
            + ","
            + vm.pc
            + ","
            + match[1]
            + ","
            + vm.reg
            + ") then return;end;"
            + dispatch
            + vm.pc
            + "="
            + vm.pc
            + "+1;"
        )
        edits.append((match.start(), match.end() + len(desc.body), replacement))
    body = vm.body
    for start, end, replacement in sorted(edits, reverse=True):
        body = body[:start] + replacement + body[end:]
    setup = vm.code[vm.entry:vm.dispatch]
    if vm.wrapped:
        setup = setup[:setup.rfind("local ")]
    upvalues = set()
    for loop in range(1, len(vm.loops) + 1):
        limit = dispatch_limit(vm.loops[loop - 1])
        for opcode in range(limit + 1):
            h = vm.handler(loop, opcode)
            if "/2 or 0;" in h:
                upvalues.update(re.findall(r"local \w+,\w+=@\w+,(\w+);local \w+=\w+ and ?#", h))
            if "/3;" in h:
                upvalues.update(re.findall(r"\w+\[\w+\]=(\w+)\[\w+\];", h))
    prelude = "".join("local " + name + "={};" for name in sorted(upvalues) if name not in vm.cols and name != "REG")
    # The other kind of dispatcher sets its private variables just in front of each loop.
    entering = {}
    for names, values in re.findall(r"\b((?:\w+,)+\w+)=((?:\w+,)*\w+);while true do ", vm.body):
        for name, given in zip(names.split(","), values.split(",")):
            entering.setdefault(name, set()).add(given)
    params = set(factory_parameters(vm))
    first = {name: min(given) for name, given in entering.items() if len(given) == 1 and given <= params}
    initial = "".join(
        f"__private152({vm.reg},{number},{first.get(name, name)});" for name, number in vm.private_registers().items())
    return (
        "function(" + ",".join(factory_parameters(vm)) + ")" + prelude + setup + vm.reg + "=__registers152();"
        + initial + body + "end"
    )


def instrument(vm, code):
    factory = list(re.finditer(r"\[\d+\]=function\(([\w,]+)\)", vm.code[:vm.entry]))[-1]
    local = vm.code.rindex("local function ", factory.end(), vm.entry)
    marker = vm.code[local:vm.code.index("(", local) + 1]
    params = factory_parameters(vm)
    insertion = (
        "__watched152(" + watched(vm) + "," + makers(vm) + ");local __proto152=__prototype152("
        + vm.loops[0].column
        + ","
        + walker(vm)
        + ",{n="
        + str(len(params))
        + ","
        + ",".join(params)
        + "}" + captured_values(vm, params) + ");"
    )
    pos = code.index(marker, factory.end())
    return code[:pos] + insertion + code[pos:]


def mark_natives(vm, code):
    natives = native.find(code)
    if len(natives) != len(vm.natives):
        raise ValueError("functions outside the VM changed while instrumenting")
    for ordinal, item in reversed(list(enumerate(natives))):
        code = (code[:item.start] + f"__native152({ordinal}," + code[item.start:item.stop] + "end)"
                + code[item.stop + len("end"):])
    return code


QUIET = ("vm", "jump", "leave", "close")
QUIET_NEXT = QUIET + ("next",)


def location(value):
    return None if value == "end" else tuple(map(int, value.split(":")))


@dataclass
class Prototype:
    steps: dict = field(default_factory=dict)
    edges: dict = field(default_factory=lambda: defaultdict(dict))
    constants: dict = field(default_factory=dict)
    children: dict = field(default_factory=dict)
    keys: dict = field(default_factory=dict)
    assumed: dict = field(default_factory=dict)
    captures: dict = field(default_factory=lambda: defaultdict(dict))
    entry: tuple | None = None
    frames: list = field(default_factory=list)
    done: bool = False
    broken: dict = field(default_factory=dict)  # instruction -> why decoding stopped there
    invalid: str | None = None  # the whole body is unusable

    def reject(self, reason):
        self.invalid = self.invalid or reason


class Recovery:
    def __init__(self, vm, lines, trace):
        self.vm = vm
        self.prototypes = defaultdict(Prototype)
        self.frames, self.bits, self.failures = {}, {}, []
        self.cells = {}  # plain values that Luraph's loader gave the script's main function
        alternatives = defaultdict(lambda: defaultdict(dict))  # an ordered set of targets
        read_parts = defaultdict(dict)
        read_counts = {}
        self.complete = None
        for line in lines:
            tag, *args = line.split("\t")
            if not tag.startswith("R") or tag in ("READ", "RESULT"):
                continue
            if tag == "RFRAME":
                frame, proto = map(int, args)
                self.frames[frame] = proto
                self.prototypes[proto].frames.append(frame)
            elif tag == "RBIT":
                name, value = args
                if value.startswith(("global:bit.", "global:bit32.")):
                    self.bits[name] = value.rsplit(".", 1)[1]
            elif tag == "RCOMPLETE":
                self.complete = int(args[0])
            elif tag == "RFAIL":
                proto, reason = self.prototypes[int(args[0])], args[1].removeprefix("s:")
                self.failures.append(dict(prototype=int(args[0]), error=reason, at=args[2] if len(args) > 2 else None))
                if len(args) > 2 and args[2] != "-":
                    proto.broken.setdefault(location(args[2]), reason)
                else:
                    proto.reject(reason)
            elif tag == "RREADPART":
                proto_id = int(args[0])
                key = location(args[1])
                name, part, count, payload = args[2], int(args[3]), int(args[4]), args[5]
                identity = (proto_id, key, name)
                if (
                    not (1 <= part <= count <= 512)
                    or len(payload) > 32768
                    or len(payload) % 2
                    or not re.fullmatch("[0-9a-f]+", payload)
                ):
                    raise ValueError("invalid chunked decode operand")
                if identity in read_counts and read_counts[identity] != count:
                    raise ValueError("inconsistent chunked decode operand")
                read_counts[identity] = count
                if part in read_parts[identity] and read_parts[identity][part] != payload:
                    raise ValueError("conflicting chunked decode operand")
                read_parts[identity][part] = payload
            elif tag == "RCELL":
                self.cells[int(args[0])] = args[1]
            elif tag in ("RENTRY", "RSTEP", "RREAD", "REDGE", "RCONST", "RCHILD", "RNATIVE", "RCAPTURE", "RUSED", "RKEY", "RDONE"):
                proto = self.prototypes[int(args[0])]
                if tag == "RDONE":
                    proto.done = True
                    continue
                if tag == "RKEY":
                    proto.keys["r" + args[1]] = args[2]
                    continue
                key = location(args[1])
                if tag == "RENTRY":
                    if proto.entry is not None and proto.entry != key:
                        proto.reject("inconsistent recovered function entry")
                    proto.entry = key
                elif tag == "RSTEP":
                    loop, pc, opcode = key[:3]
                    proto.steps.setdefault(key, Step(0, loop, pc, opcode, {}, vm.handler(loop, opcode)))
                elif tag == "RREAD":
                    name, value = args[2:]
                    if proto.steps[key].reads.setdefault(name, value) != value:
                        proto.broken[key] = f"operand {name} is not a constant"
                elif tag == "REDGE":
                    outcome = {"true": True, "false": False, "-": None}[args[2]]
                    target = location(args[3])
                    alternatives[int(args[0]), key][outcome].pop(target, None)
                    alternatives[int(args[0]), key][outcome][target] = None
                elif tag == "RCONST":
                    outcome = args[2] == "true"
                    proto.constants[key] = outcome
                elif tag == "RCHILD":
                    child = int(args[2])
                    if proto.children.setdefault(key, child) != child:
                        proto.reject("inconsistent child prototype")
                elif tag == "RNATIVE":
                    child = ("native", int(args[2]))
                    if proto.children.setdefault(key, child) != child:
                        proto.reject("inconsistent child prototype")
                elif tag == "RUSED":
                    # A key or jump target the walker could not compute itself.
                    proto.assumed[key] = args[2]
                elif tag == "RCAPTURE":
                    index, mode, slot = args[2:]
                    capture = (mode, int(slot))
                    if proto.captures[key].setdefault(int(index), capture) != capture:
                        proto.reject("inconsistent recovered capture layout")
        for (proto_id, key, name), parts in read_parts.items():
            count = read_counts[proto_id, key, name]
            if set(parts) != set(range(1, count + 1)):
                raise ValueError("incomplete chunked decode operand")
            data = bytes.fromhex("".join(parts[index] for index in range(1, count + 1)))
            value = "s:" + "".join(
                f"\\x{byte:02x}" if byte < 32 or byte > 126 or byte == 92 else chr(byte)
                for byte in data
            )
            if self.prototypes[proto_id].steps[key].reads.setdefault(name, value) != value:
                self.prototypes[proto_id].reject(f"decode operand changed at {key}: {name}")
        self.unknown = self.loose = 0
        self.unknown_examples = []
        for proto_id, proto in self.prototypes.items():
            for key, step in proto.steps.items():
                arities = {len(trace.args[frame]) for frame in proto.frames}
                implicit = "{...}" in step.handler and len(re.findall(FIELD, step.handler)) == 1
                if implicit and (not arities or len(arities) != 1):
                    self.failures.append(dict(prototype=proto_id, pc=step.pc, error="unresolved implicit parameter count"))
                    proto.reject("unresolved implicit parameter count")
                step.ops = step.decode(next(iter(arities), 0))
                self.loose += step.loose
                unknown_ops = [op for op in step.ops if op.kind == "unknown"]
                self.unknown += len(unknown_ops)
                for op in unknown_ops:
                    if len(self.unknown_examples) < 20:
                        self.unknown_examples.append(
                            dict(
                                prototype=proto_id,
                                pc=step.pc,
                                loop=step.loop,
                                opcode=step.opcode,
                                handler=op.detail,
                            )
                        )
                if not alternatives.get((proto_id, key)) and key not in proto.broken:
                    reason = "missing recovered successor"
                    self.failures.append(dict(prototype=proto_id, pc=step.pc, error=reason))
                    proto.broken[key] = reason
        for proto_id, proto in self.prototypes.items():
            def endpoints(start, seen):
                if start is None:
                    return {None}
                if start in seen:
                    return set()
                step = proto.steps.get(start)
                if step is None or start in proto.broken:
                    return {start}
                if any(op.kind not in QUIET for op in step.ops):
                    return {start}
                seen = seen | {start}
                return set().union(
                    *(endpoints(target, seen) for targets in alternatives[proto_id, start].values() for target in targets)
                )

            for key in proto.steps:
                for outcome, targets in alternatives[proto_id, key].items():
                    if len(targets) > 1:
                        resolved = set().union(*(endpoints(target, set()) for target in targets))
                        if len({None if x is None else x[:3] for x in resolved}) != 1:
                            # Contexts that merged here go on to different places, so which one is
                            # meant is unknown: a gap at this instruction, not in the whole function.
                            reason = "leads to several places"
                            self.failures.append(dict(prototype=proto_id, pc=key[1], error=reason))
                            proto.broken[key] = reason
                            proto.edges[key].clear()
                            break
                    # What is known at an instruction only shrinks while the walk goes on, so the
                    # latest successor is the one that covers every path; older ones were left behind.
                    proto.edges[key][outcome] = next(reversed(targets))
            outcomes = defaultdict(set)
            for key, edges in proto.edges.items():
                outcomes[key[:3]].update(edges)
            sides = {}
            for key, edges in proto.edges.items():
                for outcome, target in edges.items():
                    sides.setdefault((key[:3], outcome), target)
            for key, value in proto.constants.items():
                # Decided in this context (say the first pass of a loop) but open in another. The
                # other side cannot happen here, so it may share the other context's code.
                other = key[:3], not value
                if set(proto.edges[key]) == {value} and other in sides:
                    proto.edges[key][not value] = sides[other]
            proto.constants = {
                key: value for key, value in proto.constants.items()
                if outcomes[key[:3]] == {value}
            }
        for proto in self.prototypes.values():
            # The VM keeps closures without captures, so only the first context creates one.
            shared = {key[:3]: child for key, child in proto.children.items()}
            for key, step in proto.steps.items():
                if key not in proto.children and key[:3] in shared and any(op.kind == "closure" for op in step.ops):
                    proto.children[key] = shared[key[:3]]
        self.validate(trace)

    def validate(self, trace):
        self.checked_instructions = self.checked_transitions = 0
        if self.complete != len(self.prototypes) or any(not p.done for p in self.prototypes.values()):
            self.failures.append(dict(error="prototype decoding did not finish"))
        if self.unknown:
            self.failures.append(dict(error=f"{self.unknown} unknown recovered operations", examples=self.unknown_examples))
        partial = {i for i, p in self.prototypes.items() if p.broken}
        self.executed = {i: set() for i in self.prototypes}
        for frame, steps in trace.frames.items():
            if frame in self.frames and self.prototypes[self.frames[frame]].invalid:
                continue
            if frame not in self.frames:
                self.failures.append(dict(frame=frame, error="unlinked observed frame"))
                continue
            proto = self.prototypes[self.frames[frame]]
            cache = {}

            def guest_entries(start):
                if start in cache:
                    return cache[start]
                found, seen, work = set(), set(), [start]
                while work:
                    key = work.pop()
                    if key is None or key in seen:
                        continue
                    seen.add(key)
                    recovered = proto.steps.get(key)
                    if recovered is None:
                        continue
                    if all(op.kind in QUIET for op in recovered.ops):
                        work.extend(proto.edges[key].values())
                    else:
                        found.add(key)
                cache[start] = found
                return found

            def lost(sources):
                """Whether the program may have gone where decoding stopped."""
                starts = [proto.entry] if sources is None else [
                    target for raw in sources for target in proto.edges[raw].values()]
                seen, work = set(), starts + list(sources or ())
                while work:
                    key = work.pop()
                    if key is None or key in seen:
                        continue
                    seen.add(key)
                    if key in proto.broken or key not in proto.steps or not proto.edges[key]:
                        return True
                    if any(op.kind == "unknown" for op in proto.steps[key].ops):
                        return True
                    if all(op.kind in QUIET for op in proto.steps[key].ops):
                        work.extend(proto.edges[key].values())
                return False

            possible = guest_entries(proto.entry)
            previous = previous_matches = None
            for step in steps:
                if all(op.kind in QUIET for op in step.ops):
                    continue
                if step is steps[-1] and any(op.kind == "unknown" for op in step.ops):
                    break  # the run was stopped in the middle of this instruction
                key = (step.loop, step.pc, step.opcode)
                actual = [op for op in step.ops if op.kind not in QUIET_NEXT]
                # The log only notes the length of a long string; the walk has all of it.
                shortened = any(str(value).startswith("bytes:") for value in step.reads.values())
                matches = {
                    raw for raw in possible
                    if raw[:3] == key and (shortened or actual == [op for op in proto.steps[raw].ops if op.kind not in QUIET_NEXT])
                }
                if not matches and self.frames[frame] in partial and lost(previous_matches):
                    break
                if not matches:
                    self.failures.append(
                        dict(
                            prototype=self.frames[frame],
                            frame=frame,
                            pc=step.pc,
                            previous=previous,
                            error="observed guest instruction or transition missing from recovery",
                        )
                    )
                    break
                self.checked_instructions += 1
                self.executed[self.frames[frame]].add((step.loop, step.pc))
                if previous is not None:
                    self.checked_transitions += 1
                possible = set()
                conditional = any(op.kind in ("test", "next") for op in step.ops)
                for raw in matches:
                    for outcome, target in proto.edges[raw].items():
                        if conditional and step.taken is not None and outcome != step.taken:
                            continue
                        possible.update(guest_entries(target))
                previous, previous_matches = step.pc, matches

    def points(self, proto):
        """Distinct guest instructions of a prototype, ignoring decoder contexts."""
        return {key[:2] for key, step in proto.steps.items() if any(op.kind not in QUIET for op in step.ops)}

    def metrics(self):
        guest = {i: self.points(p) for i, p in self.prototypes.items()}
        return dict(
            method="prototype-cfg-v2",
            complete=False,
            decode_complete=not self.failures,
            prototypes=len(self.prototypes),
            prototypes_with_gaps=sum(bool(p.broken or p.invalid) for p in self.prototypes.values()),
            prototypes_executed=sum(bool(p.frames) for p in self.prototypes.values()),
            instructions=len({(i, key[:2]) for i, p in self.prototypes.items() for key in p.steps}),
            guest_instructions=sum(map(len, guest.values())),
            guest_instructions_executed=sum(len(guest[i] & seen) for i, seen in self.executed.items()),
            unknown_operations=self.unknown,
            loosely_matched_operations=self.loose,
            branches=len({(i, key[:2]) for i, p in self.prototypes.items() for key, e in p.edges.items() if len(e) == 2}),
            constant_conditions=len({(i, key[:2]) for i, p in self.prototypes.items() for key in p.constants}),
            # Values the walk could not compute: "observed" ones come from the recorded run,
            # "argument" and "shared" ones from other places in the script. Inferred, not proven.
            inferred_values={
                kind: sum(list(p.assumed.values()).count(kind) for p in self.prototypes.values())
                for kind in ("observed", "argument", "shared", "result")
            },
            observed_instructions_checked=self.checked_instructions,
            observed_transitions_checked=self.checked_transitions,
            failure_count=len(self.failures),
            failures=self.failures[:60],
        )
