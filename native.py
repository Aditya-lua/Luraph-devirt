"""Functions that the obfuscator left outside its VM.

Code marked "do not virtualize" and a few helpers stay ordinary Lua: a factory in the VM's
function table takes the captured variables and returns the function. Their body only needs
its captured variables renamed, so it is copied, never interpreted.
"""
import re
from dataclasses import dataclass

NAME = r"[A-Za-z_]\w*"
STRING = r'"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\''
FACTORY = re.compile(
    r"\[\d+\]=function\((?P<outer>[\w,]*)\)return function\((?P<inner>[\w,]*)\)"
    r"(?P<setup>(?:local \w+=\w+\[\d+\];)*)return function\((?P<params>[\w,.]*)\)"
)
# How the VM stores the values of "{f()}": method(self, table, offset, ...).
SPREAD = re.compile(
    r"(?<![\w.])(\w+)=function\((\w+),(\w+),(\w+),\.\.\.\)local (\w+)=\2\[\d+\]\(\.\.\.\);"
    r"\2\[\d+\]\(\5,1,\5\.n,\4\+1,\3\);end"
)
TOKEN = re.compile(STRING + r"|" + NAME + r"|0[xX][0-9a-fA-F_]+|\d[\d._]*(?:[eE][-+]?\d+)?\w*|\.\.\.|(?:\.\.|//|[-+*/%^])=|\.\.|[=~<>]=|//|\s+|.", re.S)
BEFORE_VALUE = re.compile(r"[=(,{\[+\-*/%^<>#]|(?:\.\.|//|[-+*/%^=~<>])=|\.\.|//|return|and|or|not|if|elseif|while|until")


def scan(code, start=0):
    """Tokens with their role: open/close/middle of a block, or None inside an expression.

    "if a then b else c" is also an expression in Luau and has no "end".
    """
    stack, previous = [], None
    for match in TOKEN.finditer(code, start):
        token, role = match[0], None
        if token.isspace():
            continue
        if token == "if" and previous and (BEFORE_VALUE.fullmatch(previous[0]) or previous[1] == "value"):
            stack.append("value")
        elif token in ("if", "do", "function", "repeat"):
            stack.append(token)
            role = "open"
        elif token in ("end", "until"):
            role = "close"
            if stack:
                stack.pop()
            else:
                role = "finish"
        elif token in ("then", "else", "elseif"):
            role = "middle"
            if stack and stack[-1] == "value":
                role = "value"
                if token == "else":
                    stack.pop()
        previous = (token, role)
        yield match.start(), token, role


@dataclass(frozen=True)
class Native:
    outer: tuple
    captures: tuple  # (local name, captured index)
    params: tuple
    body: str
    spread: tuple    # names of VM methods that append values to a table
    builtins: dict   # "[20]" -> "table.pack": plain library functions in the VM's own table
    unpacking: tuple # names of VM methods that return the values of a packed table
    listed: str      # the list of captured variables
    start: int       # the function itself in the interpreter's code: "function(...) ... end"
    stop: int        # its last "end"


def find(code):
    found, spread = [], tuple(sorted({m[1] for m in SPREAD.finditer(code)}))
    table, clash = {}, set()
    for key, value in re.findall(r"(?<=[,{])(\[\d+\])=((?:table|string|math|buffer|bit32|coroutine)\.\w+|unpack|select|type)(?=[,}])", code):
        if table.setdefault(key, value) != value:
            clash.add(key)
    table = {key: value for key, value in table.items() if key not in clash}
    unpacking = tuple(sorted(m[1] for m in re.finditer(
        r"(?<![\w.])(\w+)=function\((\w+),(\w+)\)return \2(\[\d+\])\(\3,1,\3\.n\);end", code)
        if table.get(m[4]) in ("unpack", "table.unpack")))
    for match in FACTORY.finditer(code):
        stop = next((at for at, _, role in scan(code, match.end()) if role == "finish"), None)
        if stop is None:
            continue
        listed = match["inner"].split(",")[0]
        captures = []
        for name, source, index in re.findall(r"local (\w+)=(\w+)\[(\d+)\];", match["setup"]):
            if source != listed:
                break
            captures.append((name, int(index)))
        found.append(Native(
            tuple(filter(None, (match["outer"] + "," + match["inner"]).split(","))), tuple(captures),
            tuple(filter(None, match["params"].split(","))), code[match.end():stop],
            spread, table, unpacking, listed, code.rindex("function(", 0, match.end()), stop,
        ))
    return found


WORDS = {"and", "break", "false", "in", "nil", "not", "or", "return", "true", "while"}


def free_uses(body, params=()):
    """Offsets where the body reads or writes a name that it does not declare itself: {name: [offset]}."""
    tokens = list(scan(body))
    found, scopes, brackets, waiting = {}, [set(params)], [], []
    i, loop, endings = 0, None, []

    def names(i):
        out = []
        while i < len(tokens) and re.fullmatch(NAME, tokens[i][1]):
            out.append(tokens[i][1])
            if i + 1 >= len(tokens) or tokens[i + 1][1] != ",":
                return out, i + 1
            i += 2
        return out, i

    while i < len(tokens):
        at, token, role = tokens[i]
        level = (len(scopes), len(brackets))
        if token in ("{", "(", "["):
            brackets.append(token)
        elif token in ("}", ")", "]"):
            brackets.pop()
        elif token == ";":
            while waiting and waiting[-1][0] == level:
                scopes[-1].update(waiting.pop()[1])
            while endings and endings[-1] == level:
                endings.pop()
                scopes.pop()
        elif token == "local" and tokens[i + 1][1] == "function":
            scopes[-1].add(tokens[i + 2][1])
            tokens[i + 2] = (tokens[i + 2][0], "", None)
        elif token == "local":
            listed, i = names(i + 1)
            waiting.append((level, listed))
            continue
        elif token == "for":
            loop, i = names(i + 1)
            continue
        elif token == "function" and role == "open":
            scopes.append(set())
            brackets.append("block")
            while tokens[i + 1][1] != "(":  # "function a.b:c(": writes to a
                i += 1
                if re.fullmatch(NAME, tokens[i][1]) and tokens[i - 1][1] == "function":
                    if not any(tokens[i][1] in scope for scope in scopes):
                        found.setdefault(tokens[i][1], []).append(tokens[i][0])
            listed, i = names(i + 2)
            scopes[-1].update(listed)
            while tokens[i][1] != ")":
                i += 1
        elif role == "open":
            brackets.append("block")
            scopes.append(set(loop or ()) if token == "do" else set())
            if token == "do":
                loop = None
        elif role == "middle":
            waiting = [w for w in waiting if w[0][0] < len(scopes)]
            scopes[-1] = set()
        elif role == "close":
            waiting = [w for w in waiting if w[0][0] < len(scopes)]
            if brackets.pop() != "block":
                raise ValueError("a function outside the VM has unbalanced brackets")
            if token == "until":  # its locals are still visible in the condition
                endings.append((len(scopes), len(brackets)))
            else:
                scopes.pop()
        elif re.fullmatch(NAME, token) and token not in WORDS and not any(token in scope for scope in scopes):
            before = tokens[i - 1][1] if i else ""
            after = tokens[i + 1][1] if i + 1 < len(tokens) else ""
            key = after == "=" and brackets and brackets[-1] == "{" and before in ("{", ",", ";")
            if before not in (".", ":") and not key:
                found.setdefault(token, []).append(at)
        i += 1
    if brackets or len(scopes) != 1:
        raise ValueError("a function outside the VM has unbalanced blocks")
    return found


def free(name, body, params):
    """Whether the body uses a name that it does not declare."""
    return name in free_uses(body, params)


def direct(native, body, captured):
    """Replace the plain uses of the VM's table and of the captured-variable list."""
    vm = native.outer[0] if native.outer and native.outer.count(native.outer[0]) == 1 else ""
    uses = free_uses(body, native.params)
    used = {token for _, token, _ in scan(body)}
    edits = []
    for at in uses.get(vm, ()):
        rest = body[at + len(vm):at + len(vm) + 200]
        if (m := re.match(r"(\[\d+\])(?=\()", rest)) and m[1] in native.builtins:
            edits.append((at, at + len(vm) + m.end(), native.builtins[m[1]]))
        elif (m := re.match(r":(\w+)\((\w+)\)", rest)) and m[1] in native.unpacking:
            edits.append((at, at + len(vm) + m.end(), f"table.unpack({m[2]},1,{m[2]}.n)"))
    for at in uses.get(native.listed, ()) if native.listed != vm else ():
        m = re.match(r"\[(\d+)\](?!\s*(?:=[^=]|\[))", body[at + len(native.listed):at + len(native.listed) + 40])
        text = m and captured.get("u" + m[1])
        if text and not used & set(re.findall(NAME, text)):
            edits.append((at, at + len(native.listed) + m.end(), text))
    for begin, end, text in sorted(edits, reverse=True):
        body = body[:begin] + text + body[end:]
    return body


def render(native, captured):
    """Source lines of the function body with its captured variables under their output names."""
    body, setup = direct(native, native.body, captured), []
    taken = {token for _, token, _ in scan(body)} | set(native.params)
    for name, index in native.captures:
        text = captured.get("u" + str(index))
        cell = re.compile(r"(?<![\w.])" + name + r"\[(\d+)\]\[" + name + r"\[(\d+)\]\]")
        if not text:
            if free(name, body, native.params):
                raise ValueError("a function outside the VM uses a variable that was not captured")
        elif cell.search(body):
            if taken & set(re.findall(NAME, text)):
                raise ValueError("a function outside the VM hides a captured variable")
            body = cell.sub(lambda _: text + " ", body)
            if free(name, body, native.params):
                raise ValueError("captured variable of a function outside the VM used in an unknown way")
        elif free(name, body, native.params):
            setup.append(f"local {name} = {text}")
    for method in native.spread:
        for name in set(native.outer) - {name for name, _ in native.captures}:
            for at in reversed(free_uses(body, native.params).get(name, ())):
                if body.startswith(f":{method}(", at + len(name)):
                    body = body[:at] + "appendValues(" + body[at + len(name) + len(method) + 2:]
    for name in set(native.outer) - {name for name, _ in native.captures}:
        if free(name, body, native.params):
            raise ValueError("a function outside the VM uses a VM helper: " + name)
    return setup + layout(body)


def layout(body):
    """One statement per line. Only whitespace changes."""
    lines, depth, current, brackets = [], 0, "", 0

    def flush():
        nonlocal current
        if current.strip(" ;"):
            lines.append("    " * depth + current.strip(" ;"))
        current = ""

    tokens = [(token, role) for _, token, role in scan(body)]
    closing = None
    for index, (token, role) in enumerate(tokens):
        if token in ("(", "{", "["):
            brackets += 1
        elif token in (")", "}", "]"):
            brackets -= 1
        if role == "close" or role == "middle" and token != "then":
            flush()
            depth -= 1
        if token == ";" and not brackets:
            flush()
            continue
        glue = current and re.match(r"\w|\"|'", token) and re.search(r"[\w\"')\]}]$", current)
        word = token in ("and", "or", "not", "then", "do", "in", "until", "else") or current.endswith((" and", " or", "not", " if", " then", " else"))
        operator = re.fullmatch(r"(?:\.\.|//|[-+*/%^])=|[=~<>]=|\.\.|//|[=<>+*/%^]", token) or (
            token == "-" and re.search(r"[\w)\]}\"']$", current) and not re.search(r"\b(?:return|and|or|not|in)$", current))
        current += (" " if (glue or word) and current and not current.endswith((" ", "(")) else "") + (
            " " + token + " " if operator else token)
        if token == ",":
            current += " "
        if role == "middle" and token != "elseif" or token in ("do", "repeat"):
            flush()
            depth += 1
        elif token == "function":
            closing = brackets
        elif token == ")" and closing is not None and brackets == closing:
            closing = None
            flush()
            depth += 1
        elif token == "end" and (index + 1 == len(tokens) or tokens[index + 1][0] not in (")", ",", "}", ".", ":", "(")):
            flush()
    flush()
    return [re.sub(r"  +", " ", line[len(line) - len(line.lstrip()):]).join([line[:len(line) - len(line.lstrip())], ""])
            if '"' not in line and "'" not in line else line for line in lines]
