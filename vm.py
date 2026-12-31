# ts a file that came from discord.gg/tbjBPTRnp
"""Locate an application interpreter and specialize its dispatch trees by opcode."""
import operator
import os
import re

import native
from fused import Rewrite, state_variables
from dataclasses import dataclass

APP = re.compile(r"=\w+\(function\(\.\.\.\)(?:local [\w,]+;)?(?:if \w+==\d+ then )?while true do (?:local )?\w+=\w+\[(\w+)\];")
KEYWORD = re.compile(r"=if [^;]*?\bthen\b[^;]*?\belse\b[^;]*?;|\b(?:if|then|elseif|else|end|do|function|repeat|until)\b")
OPS = {"==": operator.eq, "~=": operator.ne, "<=": operator.le, ">=": operator.ge,
       "<": operator.lt, ">": operator.gt}


def branches(text):
    """Split one outer if at its own elseif/else boundaries, keeping nested blocks intact."""
    depth = 0
    start, cond, cases = 0, None, []
    for match in KEYWORD.finditer(text):
        word = match[0]
        if depth == 1 and word in ("end", "else", "elseif"):
            cases.append((cond, text[start:match.start()].strip()))
            cond = None
            if word == "end":
                return cases, text[match.end():].lstrip("; ")
            start = match.end()
        if word in ("if", "do", "function", "repeat"):
            depth += 1
            if depth == 1:
                start = match.end()
        elif word in ("end", "until"):
            depth -= 1
        elif depth == 1 and word == "then":
            cond = text[start:match.start()].strip()
            start = match.end()
    raise ValueError("unterminated dispatch tree")


def loop_body(text):
    depth = 0
    for match in KEYWORD.finditer(text):
        if match[0] in ("if", "do", "function", "repeat"):
            depth += 1
        elif match[0] in ("end", "until"):
            if not depth:
                return text[:match.start()]
            depth -= 1
    raise ValueError("incomplete VM loop")


def fold_expressions(text, var, opcode):
    """Resolve opcode tests inside conditional expressions: "PC=if op==3 then a else b;"."""
    token = re.compile(r"\b(?:if|then|else)\b")
    guard = re.compile(r"\s*" + var + r"(==|~=|>=|<=|<|>)(\d+)\s*")

    def fold(expr):
        match = re.match(r"\s*if\b", expr)
        if not match:
            return expr
        depth, then, other = 0, None, None
        for item in token.finditer(expr, match.end()):
            if item[0] == "if":
                depth += 1
            elif item[0] == "then" and depth == 0 and then is None:
                then = item
            elif item[0] == "else":
                if depth == 0:
                    other = item
                    break
                depth -= 1
        if then is None or other is None:
            return expr
        condition = expr[match.end():then.start()]
        yes, no = fold(expr[then.end():other.start()]), fold(expr[other.end():])
        test = guard.fullmatch(condition)
        if test:
            return yes if OPS[test[1]](opcode, int(test[2])) else no
        return " if" + condition + "then" + yes.rstrip() + " else" + no

    def replace(match):
        folded = fold(match[1])
        return "=" + (folded.strip() if folded != match[1] else match[1]) + ";"

    return re.sub(r"=(if [^;]*);", replace, text)


def specialize(body, var, opcode):
    test = re.compile(r"(not\()?" + var + r"(==|~=|>=|<=|<|>)(\d+)\)?")
    tail, saves = "", []

    def finish(text):
        """Code under a peeled save may still read the saved copy instead of the variable."""
        for name, copy in saves:
            uses = [m.start() for m in re.finditer(r"\b" + copy + r"\b", text)]
            if not uses or re.search(r"\blocal [\w,]*\b" + copy + r"\b|\bfor [\w,]*\b" + copy + r"\b", text):
                continue
            change = re.search(r"(?<![\w.\]])(?:\w+,)*" + name + r"(?:,\w+)*(?:[-+*/]|//)?=(?!=)", text)
            # The right side is still read before the assignment takes place.
            if change and text.find(";", change.start()) < uses[-1]:
                text = f"local {copy}={name};" + text
            else:
                text = re.sub(r"\b" + copy + r"\b", name, text)
        return text

    for _ in range(48):
        body = re.sub(r"^local [\w,]+;(?=if " + var + r"[=~<>])", "", body)
        # The obfuscator saves its scratch variables around a nested dispatch tree:
        # "local a,b=x,y;if op<3 then ... end;x,y=a,b;". Peel the pair, not only one name.
        saved = re.match(r"(?:(?:local )?[\w,]+=[\w,]+;)+(?=if " + var + r"[=~<>])", body)
        if saved:
            pairs = re.findall(r"(?:local )?([\w,]+)=([\w,]+);", saved[0])
            # "local a,b,c=x,y;" also declares c, for a pair that is saved further in.
            pairs = [(",".join(a.split(",")[:b.count(",") + 1]), b) for a, b in pairs]
            restore = ",".join(b for _, b in pairs) + "=" + ",".join(a for a, _ in pairs) + ";"
            inner = body[saved.end():-len(restore)]
            if body.endswith(restore):
                body = inner
                saves += [pair for a, b in pairs for pair in zip(b.split(","), a.split(","))]
            elif all(line.startswith("local ") for line in re.findall(r"[^;]+;", saved[0])):
                body = body[saved.end():]  # only another name, nothing to put back
                saves += [pair for a, b in pairs for pair in zip(b.split(","), a.split(","))]
        if not body.startswith("if "):
            break
        cases, rest = branches(body)
        for index, (cond, code) in enumerate(cases):
            if cond is None:
                body = code
                break
            match = test.fullmatch(cond)
            if not match:
                if not index:
                    return finish(body) + tail
                rest_cases = [("elseif " + c + " then " if c else "else ") + s for c, s in cases[index:]]
                return finish(" ".join(rest_cases)[4:] + "end;" + rest) + tail
            if OPS[match[2]](opcode, int(match[3])) != bool(match[1]):
                body = code
                break
        else:
            body = ""
        tail = rest + tail
    return finish(body) + tail


@dataclass
class Loop:
    variable: str
    column: str
    body: str


def dispatch_limit(loop):
    """Return the last explicit opcode in a comparison dispatch tree."""
    bounds = re.findall(r"\b" + loop.variable + r"(?:==|~=|<=|>=|<|>)(\d{1,3})\b", loop.body)
    return min(max(map(int, bounds), default=0), 255)


# The same dispatcher without the function around it that catches errors.
PLAIN = re.compile(
    r"function\(\.\.\.\)(?P<setup>(?:local [^;()]*(?:\([^;()]*\)[^;()]*)*;)+)"
    r"(?:if \w+(?:==\d+)? then (?:[\w,]+=[\w,]+;)?)?while true do (?:local )?\w+(?:,\w+)*=\w+\[(?P<pc>\w+)\];if"
)
KEY_BASE = 3000


def name_plain(text):
    """Give every dispatcher of the second kind a name, like those of the first kind have."""
    position = 0
    for number in range(8):
        match = PLAIN.search(text, position)
        while match and APP.search(text, max(0, match.start() - 12), match.end()):
            match = PLAIN.search(text, match.start() + 1)
        if not match:
            break
        stop = next((at for at, _, role in native.scan(text, match.start() + len("function(...)")) if role == "finish"), None)
        before = max(text.rfind(mark, 0, match.start()) + len(mark) for mark in (";", ")", " then ", " else ", " do "))
        if stop is None:
            raise ValueError("incomplete VM dispatcher")
        name = f"dispatch{number}_152"
        head = text[:before] + "local function " + name + text[match.start() + len("function"):stop] + "end;"
        position = len(head)
        text = head + text[before:match.start()] + name + text[stop + len("end"):]
    return text


class Interpreter:
    """The script's guest code runs in one dispatcher or several; their loops are numbered through."""

    def __init__(self, raw):
        self.code = name_plain(raw.decode("utf-8"))
        found = [(m.start(), m) for m in APP.finditer(self.code)]
        for match in re.finditer(r"local function dispatch\d+_152\(", self.code):
            found.append((match.start(), None))
        if not found:
            raise ValueError("no application dispatcher found")
        found.sort(key=lambda item: item[0])
        self.parts, self.loops = [], []
        from recovery import walker
        self.skipped = []  # why a dispatcher is left alone; its functions are then not recovered
        for start, match in found:
            try:
                part = Dispatcher(self.code, start, match, len(self.loops))
                part.key_slots = dict.fromkeys(part.private_names, KEY_BASE)
                walker(part)
            except ValueError as exc:
                self.skipped.append(str(exc))
                continue
            self.parts.append(part)
            self.loops += part.loops
        if not self.parts:
            raise ValueError(self.skipped[0])
        if len(self.loops) > 64:
            raise ValueError("unsupported VM layout")
        self.natives = native.find(self.code)
        names = sorted({name for part in self.parts for name in part.private_names})
        # Private VM variables that handlers load from registers, because later decryption depends
        # on them. Each gets a register number of its own, above every real register.
        self.key_slots = {name: KEY_BASE + i for i, name in enumerate(names)}
        for part in self.parts:
            part.key_slots = self.key_slots

    def part(self, loop):
        for part in reversed(self.parts):
            if loop > part.offset:
                return part
        raise ValueError("unexpected opcode or loop count")

    def handler(self, loop, opcode):
        part = self.part(loop)
        return part.handler(loop - part.offset, opcode)

    def private_registers(self):
        return self.key_slots

    def instrument(self):
        from recovery import instrument, mark_natives
        code = self.code
        for part in reversed(self.parts):
            code = code[:part.entry] + part.instrumented() + code[part.end:]
            code = instrument(part, code)
        return mark_natives(self, code).encode("utf-8")

    def mark_start(self):
        """The original VM with one call at its first guest frame and no other change."""
        code = self.code
        for part in reversed(self.parts):
            code = code[:part.head] + "__start152();" + code[part.head:]
        return code.encode("utf-8")

    def listing(self):
        out = ["# Luraph 15.2 / VM dispatch"]
        for part in self.parts:
            out.append(f"# REG={part.reg}, PC={part.pc}, @field = field[PC]")
            for idx, loop in enumerate(part.loops, 1):
                limit, shown = dispatch_limit(loop), idx + part.offset
                out.append(f"\n# loop {shown}, opcode @{loop.column}, candidate cases 0..{limit}")
                for opcode in range(limit + 1):
                    out.append(f"{shown}.{opcode:03d}  {part.handler(idx, opcode) or '-- nop'}")
                if limit < 255:
                    out.append(f"{shown}.default  {part.handler(idx, limit + 1) or '-- nop'}")
        return "\n".join(out) + "\n"


def unreadable(vm, handler):
    """Pieces of a handler that neither the walker nor the lifter understands (operands left open)."""
    from ir import Step, FIELD, Reads, decrypts
    from recovery import control, updates, is_closure
    if not handler or decrypts(handler):
        return 0
    count = 0
    for part in Step.parts(handler):
        reads = Reads({f: "n:4" for f in re.findall(FIELD, part)})
        try:
            walker = is_closure(part) or control(vm, part) is not None or updates(vm, part) is not None
            known = Step(0, 1, 1, 0, {}, part, reads=reads).decode_part(part, 2).kind != "unknown"
        except Exception:
            walker = known = False
        count += not (walker and known)
    return count


class Dispatcher:
    """One dispatcher function: its registers, columns, private variables and loops."""

    def __init__(self, text, at, main, offset):
        self.code, self.offset = text, offset
        start = text.rindex("local function ", 0, at + 1 if main else at + 15)
        self.function = text[start + len("local function "):text.index("(", start)]
        self.entry = text.index(")", start) + 1
        if main:
            self.dispatch = main.start()
            self.pc = pc = main[1]
            self.end = text.index("end,...);", main.start())
            setup = re.search(r"local (\w+)," + pc + r"(?:,\w+)*=\w+\([\w,]+\),\w+", text[self.entry:main.start()])
            if not setup:
                raise ValueError("unrecognized VM register allocation")
            self.reg = setup[1]
            self.head = text.index("function(...)", main.start()) + len("function(...)")
        else:
            match = PLAIN.match(text, start + len("local function " + self.function) - len("function"))                 or PLAIN.match("function" + text[self.entry - len("(...)"):self.entry + 4000])
            self.pc = pc = match["pc"]
            self.head = self.dispatch = self.entry + len(match["setup"])
            self.end = next(at for at, _, role in native.scan(text, self.entry) if role == "finish")
            uses = re.findall(r"\b(\w+)\[\w+\[" + pc + r"\]\]", text[self.head:self.end])
            self.reg = max(dict.fromkeys(uses), key=uses.count)
            if not re.search(r"\b" + self.reg + r"\b", match["setup"]):
                raise ValueError("unrecognized VM register allocation")
        self.wrapped = bool(main)
        self.body = body = text[self.head:self.end]
        # The count of a packed list, read as t[N] with N="n".
        names = set(re.findall(r"\((\w+\[\w+\[\w+\]\]),1,\1\[(\w+)\]\)", body))
        names = {name for _, name in names}
        if len(names) == 1 and '="n"' in text:
            count = re.escape("[" + names.pop() + "]")
            body = re.sub(r"(?<=[{,])" + count + "=", "n=", body)
            body = re.sub(count, ".n", body)
        # "local x=op<9;if x then": one more layer over the same dispatch tree.
        for variable in set(re.findall(r"while true do (?:local )?(\w+)", body)):
            body = re.sub(r"\blocal (\w+)=(" + variable + r"(?:==|~=|<=|>=|<|>)\d+);if \1 then", r"if \2 then", body)
        self.body = body
        if len(body) > 350000:
            raise ValueError("oversized VM dispatch")
        from recovery import factory_parameters, visible_locals
        params = re.findall(r"\[\d+\]=function\(([\w,]+)\)", text[:start])
        if not params:
            raise ValueError("missing VM columns")
        params = params[-1].split(",") if main else factory_parameters(self)
        self.cols = [k for k in dict.fromkeys(params) if k != pc and re.search(r"\b" + k + r"\[" + pc + r"\b", body)]
        self.fetch = re.compile(r"while true do (?:local )?(\w+)(?:,\w+)*=(\w+)\[" + pc + r"\];")
        self.loops = [Loop(m[1], m[2], loop_body(body[m.end():])) for m in self.fetch.finditer(body)]
        if not (1 <= len(self.loops) <= 32 and 1 <= len(self.cols) <= 32):
            raise ValueError("unsupported VM layout")
        self.operand = re.compile(r"\b(" + "|".join(self.cols) + r")\[" + pc + r"(?:\+(\d+))?\]")
        private = set(visible_locals(text[self.entry:self.head], factory_parameters(self)))
        self.local_reads = re.compile(r"\b" + self.reg + r"\[\w+\[" + pc + r"(?:\+\d+)?\]\]=(\w+);")
        self.private_reads = {m[1] for m in self.local_reads.finditer(body) if m[1] in private}
        self.cache = {}
        self.rewrites, self.analyses = {}, {}
        # Working values that fused handlers pass on to each other (fused.py).
        self.state_vars = state_variables(self.body) if self.wrapped and os.environ.get("LURAPH152_FUSED", "1") != "0" else ()
        self.key_slots = None
        self.private_names = self.private_loads()

    def raw_handler(self, loop, opcode):
        desc = self.loops[loop - 1]
        body = fold_expressions(specialize(desc.body, desc.variable, opcode), desc.variable, opcode)
        body = re.sub(r"\b" + self.pc + r"(?:\+=1|=" + self.pc + r"\+1);$", "", body)
        depth = 0
        increments = []
        for token in re.finditer(KEYWORD.pattern + r"|\bbreak\b", body):
            if token[0] == "break" and depth == 0:
                return body[:token.end()] + ";"
            if token[0] in ("if", "do", "function", "repeat"):
                depth += 1
            elif token[0] in ("end", "until"):
                depth -= 1
            if depth == 0:
                suffix = re.match(";" + self.pc + r"(?:\+=1|=" + self.pc + r"\+1);", body[token.end():])
                if suffix:
                    increments.append((token.end(), token.end() + suffix.end()))
        if increments:
            start, end = increments[-1]
            body = body[:start] + ";" + body[end:]
        return body

    def handler(self, loop, opcode):
        key = (loop, opcode)
        if key not in self.cache:
            if len(self.cache) >= 2048 or not (1 <= loop <= len(self.loops)):
                raise ValueError("unexpected opcode or loop count")
            body = self.raw_handler(loop, opcode)
            # A handler may use the name of a private variable for a local of its own.
            own = {name for m in re.finditer(r"\blocal ([\w,]+)", body) for name in m[1].split(",")}
            private = self.private_reads - own
            body = re.sub(r"\](then|and|or|else)\b", r"] \1", body)
            body = self.operand.sub(lambda m: "@" + m[1] + (":" + m[2] if m[2] else ""), body)
            body = re.sub(
                r"(\b" + self.reg + r"\[@\w+(?::\d+)?\]=)(\w+);",
                lambda m: m[1] + ("@__local_" + m[2] if m[2] in private else m[2]) + ";", body,
            )
            body = re.sub(
                r"\b(\w+)(=" + self.reg + r"\[@\w+(?::\d+)?\];)",
                lambda m: ("@__local_" + m[1] if m[1] in private else m[1]) + m[2], body,
            )
            identifier = r"(?:(?<![.@])|(?<=\.\.))\b"
            body = re.sub(identifier + self.reg + r"\b", "REG", body)
            body = re.sub(identifier + self.pc + r"\b", "PC", body)
            # "PC=if c then @a else PC;" stays or jumps, like the statement form.
            body = re.sub(r"\bPC=if ([^;]+?)\s*then (@\w+(?::\d+)?)\s*else PC;", r"if \1 then PC=\2;end;", body)
            body = re.sub(r"\bPC=if ([^;]+?)\s*then PC else (@\w+(?::\d+)?);", r"if not(\1)then PC=\2;end;", body)
            body = re.sub(r"\bREG\[(\d+)\]", r"REG[@__num\1]", body)
            # A fused handler names some registers by number: the same private variables apply.
            body = re.sub(
                r"(\bREG\[@__num\d+\]=)(\w+);",
                lambda m: m[1] + ("@__local_" + m[2] if m[2] in private else m[2]) + ";", body,
            )
            body = re.sub(
                r"(?:(?<=;)|^)(\w+)(=REG\[@__num\d+\];)",
                lambda m: ("@__local_" + m[1] if m[1] in private else m[1]) + m[2], body,
            )
            # "PC=@a-3;PC+=3;" goes to @a.
            trailing = re.search(r"(\bPC=[^;]*;PC\+=\d+;)((?:[A-Za-z_]\w*,)*[A-Za-z_]\w*=[\d,]+;)$", body)
            if trailing and "PC" not in trailing[2]:
                body = body[:trailing.start()] + trailing[2] + trailing[1]
            moved = re.search(r"\bPC=([^;]*);PC\+=(\d+);$", body)
            if moved and moved[1].count("@") - moved[1].count("[@") == moved[1].count("-" + moved[2]):
                body = body[:moved.start()] + "PC=" + re.sub("-" + moved[2] + r"\b", "", moved[1]) + ";"
            if self.state_vars:
                rewrite = Rewrite(body, self.state_vars)
                if rewrite.final or rewrite.inputs:
                    self.analyses[key] = rewrite
                # Only a handler that cannot be read as it is gets the followed version.
                if rewrite.text != body:
                    before = unreadable(self, body)
                    if before and unreadable(self, rewrite.text) < before:
                        body = rewrite.text
                        self.rewrites[key] = rewrite
            self.cache[key] = body
        return self.cache[key]

    def private_loads(self):
        found = set()
        for loop, desc in enumerate(self.loops, 1):
            for opcode in range(min(dispatch_limit(desc) + 2, 256)):
                found.update(re.findall(r"^@__local_(\w+)=REG\[@\w+(?::\d+)?\];", self.handler(loop, opcode)))
        return found

    def private_registers(self):
        """The numbers of the private variables that this dispatcher has."""
        return {name: number for name, number in self.key_slots.items() if name in self.private_names}

    def instrumented(self):
        """The dispatcher from its parameters on, with every step and operand read reported."""
        def read(m):
            if re.match(r"(?:,\w+\[[\w+]+\])*=(?!=)", self.body[m.end():m.end() + 200]):
                return m[0]
            name = m[1] + (":" + m[2] if m[2] else "")
            return f'__read152({self.reg},"{name}",{m[0]})'

        buf = [f"local __fn152={self.function};" + self.state_tables(), self.code[self.entry:self.head],
               f"__frame152({self.reg},__fn152,...);__link152({self.reg},__proto152);"]
        last = 0
        for i, m in enumerate(self.fetch.finditer(self.body), 1 + self.offset):
            buf += [self.replace_reads(read, last, m.start()), m[0],
                    f"__step152({i},{self.pc},{m[1]},{self.reg});" + self.state_reads(i - self.offset, m[1])]
            last = m.end()
        buf.append(self.replace_reads(read, last, len(self.body)))
        return self.track_captures("".join(buf))

    def state_reads(self, loop, variable):
        """Trace code: the state values that this opcode's handler takes over from the one before."""
        names, opcodes = self.state_needs(loop)
        if not names:
            return ""
        reads = "".join(f'__read152({self.reg},"__var_{name}",{name});' for name in names)
        return f"if __need152_{loop}[{variable}] then {reads}end;"

    def state_needs(self, loop):
        if not self.state_vars:
            return (), ()
        names, opcodes = set(), []
        for opcode in range(min(dispatch_limit(self.loops[loop - 1]) + 2, 256)):
            self.handler(loop, opcode)
            rewrite = self.rewrites.get((loop, opcode))
            if rewrite and rewrite.inputs:
                names |= rewrite.inputs
                opcodes.append(opcode)
        return sorted(names), opcodes

    def state_tables(self):
        """One lookup table per loop, made once, so a step costs a single index."""
        code = ""
        for loop in range(1, len(self.loops) + 1):
            names, opcodes = self.state_needs(loop)
            if names:
                code += f"local __need152_{loop}={{" + ",".join(f"[{o}]=true" for o in opcodes) + "};"
        return code

    def track_captures(self, code):
        def annotate(match):
            block = match[0]
            item = re.search(r"(\w+)\[(\w+)\]=" + self.reg + r"\[(\w+)\];", block)
            if not item:
                return block
            target, pos, slot = item.groups()
            assign = re.compile(
                target + r"\[" + pos + r"\]=(?:(\w+)(\[" + slot + r"\])?|\{(?=[^{}]*=" + self.reg + r"\b)[^{}]*\});")

            def save(m):
                how = ("value" if m[1] == self.reg else "outer") if m[2] else "ref"
                return f'__capture152({pos},"{how}",{slot});' + m[0]

            return assign.sub(save, block)

        # Reading a global can run other guest functions in between; say again whose closure this is.
        code = re.sub(r"if (\w+) then local (\w+)=#\1/3;if \2>0 then", lambda m: f"__making152({self.reg});" + m[0], code)
        # A second build of the VM lists two numbers for each captured variable, not three.
        code = re.sub(r"local \w+=(\w+) and ?#\1/2 or 0;", lambda m: f"__making152({self.reg});" + m[0], code)
        code = re.sub(r"for \w+=1,\w+,1 do local \w+=\(\w+-1\)\*2;.{1,1200}?=\w+\[\w+\];end;end;", annotate, code)
        return re.sub(r"for \w+=1,\w+,1 do local \w+=\(\w+-1\)\*3;.{1,1600}?end;end;end;end;end;", annotate, code)

    def replace_reads(self, read, start, end):
        result, edits = [], []
        for m in self.operand.finditer(self.body, start, end):
            edits.append((m.start(), m.end(), read(m)))
        for m in self.local_reads.finditer(self.body, start, end):
            if m[1] in self.private_reads:
                edits.append((m.start(1), m.end(1), f'__read152({self.reg},"__local_{m[1]}",{m[1]})'))
        for begin, finish, replacement in sorted(edits):
            result.extend([self.body[start:begin], replacement])
            start = finish
        return "".join(result) + self.body[start:end]
