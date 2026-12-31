"""Strict symbolic lifting of one VM handler part.

A handler is a short straight-line snippet. Scratch variables are inlined first, so the
many ways the obfuscator spells one operation collapse into one canonical text, and that
text must match a known form completely. Anything else is reported as unknown: a partial
match must never decide what an instruction does.

Operand tokens (resolved by ir.Step, compiled to walker code by recovery):
    R@f, R@f+1     guest register named by operand f (plus a constant)
    L@f            literal operand
    U@f            upvalue cell named by operand f
    E@f            environment entry (string operand) or captured value (numeric operand)
    =text          source text, such as true, 5 or a library name
    *token         every value of a packed list
"""

import re
from dataclasses import dataclass

FIELD = r"@\w+(?::\d+)?"
REG = r"REG\[" + FIELD + r"\]"
ATOM = "(?:" + REG + "|" + FIELD + ")"
OP = r"(?:\.\.|==|~=|<=|>=|//|[+*/%^<>-])"
NAME = r"[A-Za-z_]\w*"
UP = r"UP\[" + FIELD + r"\]"
CONTROL = re.compile(r"\b(?:if|for|while|repeat|function|do|end|until|then|else)\b")
UINT_LOOP = re.compile(
    r"repeat (?:local )?(\w+)=(\w+)%4294967296;if \1~=\1 then (\w+)=0;break;end;\3=\1-\1%1;until true;"
)
# Epilogue before a return: detach every captured register and vararg cell from the frame.
CLOSE_ALL = re.compile(
    r"if (\w+) then for [\w,]+ in \w+,\1,nil do (?:(?!\breturn\b).)*?=nil;end;end;end;(?:end;)?"
    r"(?:if (\w+) then for [\w,]+ in \w+,\2,nil do (?:(?!\breturn\b).)*?=nil;end;end;end;end;)?"
)
CLOSE_ONE = re.compile(r"(?:local \w+=@\w+(?::\d+)?;)?if (\w+) then (?:\w+=@\w+;)?local (?:(?!\b(?:for|while|return|PC)\b).)*end;end;")


@dataclass(frozen=True)
class Sym:
    kind: str
    out: tuple = ()
    args: tuple = ()
    detail: str = ""
    # (base operand, count operand or None, constant added to count, last value is packed)
    span: tuple | None = None
    results: tuple | None = None


def split(text, mark):
    parts, depth, start = [], 0, 0
    for pos, char in enumerate(text):
        if char in "([{":
            depth += 1
        elif char in ")]}":
            depth -= 1
        elif char == mark and depth == 0:
            parts.append(text[start:pos])
            start = pos + 1
    parts.append(text[start:])
    return parts


def canonical(text):
    """Inline scratch assignments; return the remaining statements joined with ';'."""
    text = UINT_LOOP.sub(lambda m: f"{m[3]}=U32({m[2]});", text)
    if CONTROL.search(text):
        return None
    values, kept = {}, []

    def inline(expr):
        return re.sub(
            r"(?<![@.:\w])(" + NAME + r")\b", lambda m: values.get(m[1], m[1]), expr
        )

    for statement in filter(None, split(text, ";")):
        if statement.startswith("return "):
            kept.append(inline(statement))
            break
        assign = re.match(r"(local )?([^=<>~+]+(?:\[[^=<>~]*\][^=<>~+]*)?)=(?!=)(.*)$", statement)
        if not assign:
            if re.fullmatch(r"local [\w,]+", statement):
                for name in statement[6:].split(","):
                    values.pop(name, None)
                continue
            kept.append(inline(statement))
            continue
        left = split(assign[2], ",")
        right = [inline(x) for x in split(assign[3], ",")]
        scratch = [bool(re.fullmatch(NAME, x)) and x not in ("REG", "PC") for x in left]
        if assign[1] and all(scratch) and len(right) < len(left) and not right[-1].endswith(")"):
            right += ["nil"] * (len(left) - len(right))
        if all(scratch) and len(left) == len(right):
            values.update(zip(left, right))
            if "nil" in right:
                for name, value in zip(left, right):
                    if value == "nil":
                        values.pop(name)
            continue
        if any(scratch):
            return None
        kept.append(",".join(inline(x) for x in left) + "=" + ",".join(right))
    result = ";".join(kept)
    # An upvalue cell is {store=..., slot=...}: cell[a][cell[b]] is the captured variable.
    return re.sub(
        r"\b(\w+)\[(" + FIELD + r")\]\[\d+\]\[\1\[\2\]\[\d+\]\]", lambda m: "UP[" + m[2] + "]", result
    )


def token(text):
    if text.startswith("REG["):
        return "R" + text[4:-1]
    if text.startswith("UP["):
        return "U" + text[3:-1]
    if text.startswith("@"):
        return "L" + text
    match = re.fullmatch(r"\w+\[(" + FIELD + r")\]", text)
    if match:
        return "E" + match[1]
    if re.fullmatch(NAME + r"|\d+(?:\.\d+)?", text):
        return "=" + text
    raise ValueError("unrecognized operand " + text[:80])


SPREAD = r"\w+\((" + REG + r"),1,\1(?:\.n|\[[A-Za-z_]\w*\])\)"


def arguments(text):
    result = []
    items = split(text, ",") if text else []
    for index, item in enumerate(items):
        spread = re.fullmatch(SPREAD, item)
        if spread:
            if index != len(items) - 1:
                raise ValueError("packed values are not last")
            result.append("*" + token(spread[1]))
        elif re.fullmatch(ATOM, item):
            result.append(token(item))
        else:
            raise ValueError("unrecognized argument " + item[:80])
    return tuple(result)


def value(out, text):
    """Lift the right side of a register assignment."""
    if text == "{}":
        return Sym("table", out)
    match = re.fullmatch(f"(#|not |-)?({ATOM})", text)
    if match:
        return Sym("expr", out, (token(match[2]),), (match[1] or "").strip())
    match = re.fullmatch(f"(not\\()?({ATOM})({OP})({ATOM})(\\))?", text)
    if match and bool(match[1]) == bool(match[5]):
        return Sym("not" if match[1] else "expr", out, (token(match[2]), token(match[4])), match[3])
    if re.fullmatch(UP, text):
        return Sym("expr", out, (token(text),))
    match = re.fullmatch(f"({REG}|{UP}|\\w+\\[{FIELD}\\])\\[({ATOM}|\\d+)\\]", text)
    if match:
        return Sym("get", out, (token(match[1]), token(match[2])))
    if re.fullmatch(r"\w+\[" + FIELD + r"\]", text):
        return Sym("expr", out, (token(text),))
    if re.fullmatch("true|false|nil", text):
        return Sym("expr", out, ("=" + text,))
    if re.fullmatch(NAME, text):
        return Sym("global", out, (), text)
    match = re.fullmatch(f"({REG})\\((.*)\\)", text)
    if match:
        return Sym("call", out, (token(match[1]), *arguments(match[2])))
    match = re.fullmatch(f"\\w+\\(({REG})\\((.*)\\)\\)", text)
    if match:
        return Sym("pack", out, (token(match[1]), *arguments(match[2])))
    match = re.fullmatch(f"(\\w+)\\(({ATOM})(?:,({ATOM}))?\\)", text)
    if match:
        if match[1] == "U32":
            if match[3]:
                raise ValueError("invalid 32-bit conversion")
            return Sym("uint32", out, (token(match[2]),))
        args = (token(match[2]),) + ((token(match[3]),) if match[3] else ())
        return Sym("bit", out, args, match[1])
    match = re.fullmatch(f"\\w+\\(\\w+\\(({REG}),({ATOM}),\\1\\.n\\)\\)", text)
    if match:
        return Sym("slice", out, (token(match[1]), token(match[2])))
    wide = r"\w+\({0},4294967295\)"
    product = re.fullmatch(
        r"U32\((?P<A>\w+)\((?P=A)\((?P=A)\((?P<x>" + ATOM + r"),M\),L\)\*(?P=A)\((?P=A)\((?P<y>" + ATOM
        + r"),M\),L\)\+\w+\((?P=A)\((?P=A)\((?P=A)\((?P=x),M\),L\)\*(?P<S>\w+)\((?P=A)\((?P=y),M\),16\)"
        r"\+(?P=S)\((?P=A)\((?P=x),M\),16\)\*(?P=A)\((?P=A)\((?P=y),M\),L\),L\),16\),M\)\)",
        text.replace("4294967295", "M").replace("65535", "L"),
    )
    if product:
        return Sym("u32mul", out, (token(product["x"]), token(product["y"])))
    raise ValueError("unrecognized value")


# return f(a, b, ...): fixed arguments in registers, the rest already packed in the next one.
SPREAD_TAIL = re.compile(
    r"(\w+),(\w+)=(?P<base>" + FIELD + r"),(?P<count>" + FIELD + r");(\w+)=\1\+\2;(\w+)=REG\[\5\];(\w+)=\6\.n;"
    r"(?:local \w+,\w+=\w+,\w+;)?"
    r"\6\.n=\2\+\7-1;\w+\(\6,1,\7,\2,\6\);\w+\(REG,\1\+1,\5-1,1,\6\);"
    r"return (?:true,true,\1,\6|REG\[\1\]\(\w+\(\6,1,\6\.n\)\));?"
)


def returning(text):
    ok = text[len("return "):].rstrip(";")
    if ok == "false,false":
        return Sym("return")
    match = re.fullmatch(f"false,false,({FIELD}),\\1\\+({FIELD})-1", ok)
    if match:
        return Sym("return", span=(match[1], match[2], 0, False))
    match = re.fullmatch(f"false,true,({REG})", ok)
    if match:
        return Sym("return", (), ("*" + token(match[1]),))
    match = re.fullmatch(r"false,true,\w+\((.*)\)", ok)
    if match:
        return Sym("return", (), arguments(match[1]))
    match = re.fullmatch(f"true,false,({FIELD}),\\1\\+({FIELD})", ok)
    if match:
        return Sym("tail", span=(match[1], match[2], 1, False))
    match = re.fullmatch(f"true,true,({FIELD}),\\w+\\((.*)\\)", ok)
    if match:
        return Sym("tail", (), ("R" + match[1], *arguments(match[2])))
    match = re.fullmatch(f"true,true,({FIELD}),({REG})", ok)
    if match:
        return Sym("tail", (), ("R" + match[1], "*" + token(match[2])))
    # A dispatcher without the function that catches errors returns the values themselves.
    if not ok:
        return Sym("return")
    match = re.fullmatch(f"({REG})\\(\\w+\\(REG,({FIELD})\\+1,\\2\\+({FIELD})\\)\\)", ok)
    if match and match[1] == f"REG[{match[2]}]":
        return Sym("tail", span=(match[2], match[3], 1, False))
    match = re.fullmatch(f"\\w+\\(REG,({FIELD}),\\1\\+({FIELD})-1\\)", ok)
    if match:
        return Sym("return", span=(match[1], match[2], 0, False))
    match = re.fullmatch(f"({REG})\\((.*)\\)", ok)
    if match:
        return Sym("tail", (), (token(match[1]), *arguments(match[2])))
    return Sym("return", (), arguments(ok))


def block(text):
    """Operations on a register range given by operands."""
    text = re.sub(r"\w+\(REG,", "MOVE(REG,", text)
    f = "(" + FIELD + ")"
    match = re.fullmatch(
        rf"\w+\(\w+\(REG\[{f}\]\(\w+\(REG,\1\+1,\1\+{f}\)\)\),1,{f},\1,REG\)", text)
    if match:
        return Sym("call", span=(match[1], match[2], 1, False), results=(match[1], match[3]))
    match = re.fullmatch(rf"REG\[{f}\]=\w+\(REG\[\1\]\((?:\w+)\(REG,\1\+1,\1\+{f}\)\)\)", text)
    if match:
        return Sym("pack", ("R" + match[1],), span=(match[1], match[2], 1, False))
    # The last argument is a packed list: the fixed arguments are moved in front of it.
    head = (
        rf"REG\[{f}\+{f}\]\.n=\2\+REG\[\1\+\2\]\.n-1;"
        r"\w+\(REG\[\1\+\2\],1,REG\[\1\+\2\]\.n,\2,REG\[\1\+\2\]\);"
        r"MOVE\(REG,\1\+1,\1\+\2-1,1,REG\[\1\+\2\]\);"
    )
    call = r"\w+\(REG\[\1\]\(\w+\(REG\[\1\+\2\],1,REG\[\1\+\2\]\.n\)\)\)"
    match = re.fullmatch(head + rf"\w+\({call},1,{f},\1,REG\)", text)
    if match:
        return Sym("call", span=(match[1], match[2], 1, True), results=(match[1], match[3]))
    match = re.fullmatch(head + r"REG\[\1\]=" + call, text)
    if match:
        return Sym("pack", ("R" + match[1],), span=(match[1], match[2], 1, True))
    match = re.fullmatch(rf"MOVE\(REG,{f}\+1,\1\+{f},{f}\+1,REG\[\1\]\)", text)
    if match:
        return Sym("array", span=(match[1], match[2], 1, False), detail=match[3])
    match = re.fullmatch(
        rf"MOVE\(REG,{f}\+1,\1\+{f}-1,{f}\+1,REG\[\1\]\);"
        r"\w+\(REG\[\1\+\2\],1,REG\[\1\+\2\]\.n,\3\+\2,REG\[\1\]\)", text)
    if match:
        return Sym("array", span=(match[1], match[2], 1, True), detail=match[3])
    match = re.fullmatch(rf"\w+\(\{{\.\.\.\}},1,{f},{f},REG\)", text)
    if match:
        return Sym("args", span=(match[2], match[1], 0, False))
    match = re.fullmatch(
        rf"\w+\(\{{\.\.\.\}},1,{f}-1,{f},REG\);REG\[\2\+\1-1\]=\w+\(\w+\(\1,\.\.\.\)\)", text)
    if match:
        return Sym("args", span=(match[2], match[1], 0, False), detail="...")
    return None


# A table of the registers from one operand to another, with their number under "n".
COLLECT = re.compile(
    rf"(\w+),(\w+)=(?P<base>{FIELD}),(?P<last>{FIELD});(\w+)=\{{\w+=\2-\1\+1\}};\w+\(REG,\1,\2,1,\5\);"
    rf"REG\[(?P<out>{FIELD})\]=(?:@__local_)?\5;"
)
CELL_CLOSE = re.compile(r"(\w+)=nil;")


def lift(text):
    """Return the operation of one handler part, or raise ValueError."""
    text = re.sub(r"PC\+=\d+;$|PC=PC\+\d+;$", "", text)
    if not text:
        return Sym("vm")
    if re.fullmatch(r"@__local_\w+=REG\[" + FIELD + r"\];", text):
        return Sym("vm", ("L" + text.split("=")[0],), ("R" + re.search(r"REG\[(" + FIELD + r")\]", text)[1],))
    # Restore the enclosing iteration state: this leaves a loop.
    if re.fullmatch(r"(?:\w+,){3}\w+=(\w+)\[\d+\](?:,\1\[\d+\]){3};\1=\1\[\d+\];", text):
        return Sym("leave")
    if text == "PC=PC;" or re.fullmatch(r"(?:[A-Za-z_]\w*,)*[A-Za-z_]\w*=\d{1,4}(?:,\d{1,4})*;", text):
        return Sym("vm")
    match = re.fullmatch(rf"for (\w+)=({FIELD}),({FIELD}),1 do REG\[\1\]=nil;end;", text)
    if match:
        return Sym("clear", span=(match[2], match[3], 0, False))
    match = COLLECT.fullmatch(text)
    if match:
        return Sym("collect", ("R" + match["out"],), span=(match["base"], match["last"], 0, False))
    if re.fullmatch(r"(?:\w+=(\w+)\[\d+\];)(?:\w+=\1\[\d+\];){3}\1=\1\[\d+\];", text):
        return Sym("leave")
    if CLOSE_ONE.fullmatch(text) and "[" in text:
        fields = re.findall(FIELD, text)
        if fields and text.count("]=nil;") == len(fields) == text.count("=REG["):
            return Sym("close", (), tuple("R" + f for f in fields))
    text = re.sub(r"\breturn;", "return ;", text)
    if "return " in text:
        head, _, tail = text.rpartition("return ")
        cleaned = CLOSE_ALL.sub("", head)
        if SPREAD_TAIL.fullmatch(cleaned + "return " + tail):
            match = SPREAD_TAIL.fullmatch(cleaned + "return " + tail)
            return Sym("tail", span=(match["base"], match["count"], 1, True))
        plain = canonical(cleaned + "return " + tail)
        if plain is None:
            raise ValueError("unsupported return")
        if not plain.startswith("return "):
            raise ValueError("unsupported statement before return")
        return returning(plain)
    plain = canonical(text)
    if plain is None:
        raise ValueError("unsupported control flow in handler")
    wide = block(plain)
    if wide:
        return wide
    match = re.fullmatch(f"REG\\[({FIELD})\\+1\\]=({REG});REG\\[\\1\\]=\\2\\[({ATOM})\\]", plain)
    if match:
        return Sym("method", ("R" + match[1], "R" + match[1] + "+1"), (token(match[2]), token(match[3])))
    # The same with both registers named by number, as a fused handler does.
    match = re.fullmatch(f"REG\\[@__num(\\d+)\\]=({REG});REG\\[@__num(\\d+)\\]=\\2\\[({ATOM})\\]", plain)
    if match and int(match[1]) == int(match[3]) + 1:
        base = "@__num" + match[3]
        return Sym("method", ("R" + base, "R" + base + "+1"), (token(match[2]), token(match[4])))
    match = re.fullmatch(f"REG\\[({FIELD})\\],REG\\[\\1\\+1\\]=({ATOM}),({ATOM})", plain)
    if match:
        return Sym("expr", ("R" + match[1], "R" + match[1] + "+1"), (token(match[2]), token(match[3])))
    match = re.fullmatch(f"REG\\[({FIELD})\\]=REG\\[\\1\\]\\(((?:REG\\[\\1\\+\\d\\],?)*)\\)", plain)
    if match:
        params = tuple("R" + x[4:-1] for x in match[2].split(",") if x)
        return Sym("call", ("R" + match[1],), ("R" + match[1], *params))
    if ";" in plain:
        raise ValueError("unsupported statement sequence")
    match = re.fullmatch(f"((?:{REG},)*{REG})=(.*)", plain)
    if match:
        out = tuple(token(x) for x in match[1].split(","))
        if len(out) == 1:
            return value(out, match[2])
        call = re.fullmatch(f"({REG})\\((.*)\\)", match[2])
        if call:
            return Sym("call", out, (token(call[1]), *arguments(call[2])))
        items = split(match[2], ",")
        if len(items) == len(out) and all(re.fullmatch(ATOM, x) for x in items):
            return Sym("expr", out, tuple(map(token, items)))
    match = re.fullmatch(f"({UP})=({ATOM})", plain)
    if match:
        return Sym("expr", (token(match[1]),), (token(match[2]),))
    match = re.fullmatch(f"\\w+\\[({FIELD})\\]=({ATOM})", plain)
    if match:
        return Sym("store", (), (token(match[2]),), "E" + match[1])
    match = re.fullmatch(f"({REG}|{UP}|\\w+\\[{FIELD}\\])\\[({ATOM}|\\d+)\\]=({ATOM})", plain)
    if match:
        return Sym("set", (), tuple(map(token, match.groups())))
    match = re.fullmatch(f"({REG})\\((.*)\\)", plain)
    if match:
        return Sym("call", (), (token(match[1]), *arguments(match[2])))
    raise ValueError("unsupported handler")
