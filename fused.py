"""State variables of a fused dispatcher, followed through one handler.

Some builds fuse several guest instructions into one handler and keep a few working values
(a call base, an argument or result count, a packed list) in locals of the dispatcher between
them. Pattern matching works on one instruction at a time, so a value set in one piece and read
in the next one could not be lifted. Here each handler is read statement by statement: an
assignment of a state variable is evaluated symbolically, and later reads see its value. What a
handler reads before it sets it is the value left by an earlier handler: it becomes the operand
"@__var_<name>", whose value the walker and the trace record like any other operand.

Only values that are safe to move are followed: numbers, operands, sums of these, and the
vararg list "{...}". Any other assignment is left where it is, and the variable counts as
unknown until it is set again.
"""
import re

KEYWORDS = set(
    "and break do else elseif end false for function if in local nil not or repeat return then true until while continue".split()
)
NAME = r"[A-Za-z_]\w*"
FIELD = r"@\w+(?::\d+)?"
BLOCK = re.compile(r"\b(?:if|for|while|repeat|function|do)\b|=if\b")


def state_variables(body):
    """Locals that the dispatcher declares in front of its loop: its working values."""
    head = re.match(r"local ((?:" + NAME + r",)*" + NAME + r");(?:if \w+==\d+ then )?while true do ", body)
    if not head:
        return ()
    return tuple(name for name in head[1].split(",") if name not in ("PC", "REG"))


def statements(text):
    from ir import statements as split
    return split(text)


def values(text):
    from ir import split_values
    return split_values(text)


def uses(name):
    return re.compile(r"(?<![\w@.:])" + name + r"(?![\w])")


def numeric(expr):
    """An expression that is a number, an operand or a sum of these."""
    term = r"(?:" + FIELD + r"|\d+|__STATE_" + NAME + r")"
    return re.fullmatch(term + r"(?:[+-]" + term + r")*", expr) is not None


def fold(expr):
    """Add up the numbers in a sum; leave operands as they are."""
    if re.fullmatch(r"\d+(?:[+-]\d+)*", expr):
        value = eval(expr, {"__builtins__": {}})  # digits and signs only
        if value >= 0:
            return str(value)
    return expr


def place(expr, match):
    """A sum needs no brackets where it is a whole argument or index on its own."""
    text, start, end = match.string, match.start(), match.end()
    if text[start - 1:start] in ("(", ",", "[") and text[end:end + 1] in (")", ",", "]"):
        expr = fold(expr)
        return "@__num" + expr if re.fullmatch(r"\d+", expr) else expr
    return atom(expr)


def atom(expr):
    """The form a value takes where it is read."""
    expr = fold(expr)
    if re.fullmatch(r"\d+", expr):
        return "@__num" + expr
    if re.fullmatch(FIELD + r"|__STATE_" + NAME + r"|\{\.\.\.\}", expr):
        return expr
    return "(" + expr + ")"


class Rewrite:
    """The handler with state variables followed, and their values when it ends."""

    def __init__(self, handler, state):
        self.state = [name for name in state if uses(name).search(handler)]
        self.text = handler
        self.final = {}
        self.inputs = set()
        if self.state and not re.search(r"\bgoto\b", handler):
            self.run(handler)
        else:
            self.text = constants(handler)

    def run(self, handler):
        env = {name: "__STATE_" + name for name in self.state}  # value at the start
        shadowed = set()
        out = []

        def read(text, skip=()):
            for name in self.state:
                if name in shadowed or name in skip:
                    continue
                value = env.get(name)
                if value is None:
                    continue
                text = uses(name).sub(lambda m: place(value, m), text)
            return text

        for item in statements(handler):
            body = item[:-1] if item.endswith(";") else item
            declared = re.match(r"local ((?:" + NAME + r",)*" + NAME + r")\b", body)
            if declared:
                head, eq, tail = body.partition("=")
                out.append(head + (eq + ",".join(read(v) for v in values(tail)) if eq else "") + ";")
                shadowed.update(n for n in declared[1].split(",") if n in self.state)
                continue
            if BLOCK.search(body) and not body.startswith(("PC=if ", "PC=")):
                # A block: values read inside are filled in, a variable set inside is unknown after it.
                written = {n for n in self.state if re.search(r"(?<![\w@.:])" + n + r"(?:,[\w,\[\]@:+]*)?=(?!=)", body)
                           or re.search(r"\blocal [\w,]*\b" + n + r"\b", body)}
                out.append(read(item, written) if not written else item)
                for n in written:
                    env[n] = None
                continue
            left, equal, right = body.partition("=")
            if not equal or right.startswith("=") or left.endswith(("~", "<", ">")):
                out.append(read(item))
                continue
            targets, sources = values(left), values(right)
            mine = [t for t in targets if t in self.state and t not in shadowed]
            if not mine:
                out.append(read(item))
                continue
            sources = [read(s) for s in sources]
            if len(targets) != len(sources):
                for t in mine:
                    env[t] = None
                out.append(",".join(read(t) if t not in mine else t for t in targets) + "=" + ",".join(sources) + ";")
                continue
            kept_t, kept_s = [], []
            for t, s in zip(targets, sources):
                if t in mine and (numeric(s) or s == "{...}"):
                    env[t] = fold(s)
                else:
                    if t in mine:
                        env[t] = None
                    kept_t.append(t if t in mine else read(t))
                    kept_s.append(s)
            if kept_t:
                out.append(",".join(kept_t) + "=" + ",".join(kept_s) + ";")
        text = "".join(out)
        # Values from an earlier handler are operands of this one.
        self.inputs = {name for name in self.state if "__STATE_" + name in text}
        for name in self.state:
            if name in shadowed and env.get(name) == "__STATE_" + name:
                continue
            value = env.get(name)
            if value != "__STATE_" + name:
                self.final[name] = value
        self.inputs |= {m for v in self.final.values() if v for m in re.findall(r"__STATE_(" + NAME + ")", v)}
        self.text = constants(re.sub(r"__STATE_(" + NAME + ")", r"@__var_\1", text))

    def walker(self, operand):
        """Walker code: keep the state variables up to date for the handlers after this one."""
        if not self.final and not self.inputs:
            return ""
        snap = sorted(self.inputs)
        code = ("local " + ",".join("__v152_" + n for n in snap) + "=" + ",".join(snap) + ";") if snap else ""
        if self.final:
            names = sorted(self.final)

            def value(expr):
                if expr is None or expr == "{...}":
                    return "nil"  # unknown, or a list the walker does not keep
                expr = re.sub(r"__STATE_(" + NAME + ")", r"__v152_\1", expr)
                return re.sub(FIELD, lambda m: operand(m[0]), expr)

            code += ",".join(names) + "=" + ",".join(value(self.final[n]) for n in names) + ";"
        return code


ARITH = r"(?:\.\.|==|~=|<=|>=|//|[+*/%^<>-])"
TARGET = r"REG\[[^\]]+\]"
OPERAND = r"(?:REG\[[^\]]+\]|" + FIELD + r")"


def constants(text):
    """Numbers that a fused handler has written into its code, in the form of operands.

    The handlers that are not fused take these from operands; written into the code they are
    the same values, so they become "@__num" operands and the usual forms apply.
    """
    out = []
    for item in statements(text):
        # r = x op 5, r = 5 op x, r = 123456789
        item = re.sub(r"^(" + TARGET + r"=" + OPERAND + ARITH + r")(\d+);$", r"\1@__num\2;", item)
        item = re.sub(r"^(" + TARGET + r"=)(\d+)(" + ARITH + OPERAND + r");$", r"\1@__num\2\3;", item)
        item = re.sub(r"^([^=;]*\]=)(\d+);$", r"\1@__num\2;", item)
        # bit(x, 406937157): a key written into the code
        item = re.sub(r"(=\w+\(" + OPERAND + r",)(\d+)\);$", r"\1@__num\2);", item)
        # f(REG, 5, 7): the arguments of a call keep the form ir.simpler expects
        item = re.sub(r"(\w+\(REG,)@__num(\d+),@__num(\d+)\)", r"\1\2,\3)", item)
        item = re.sub(r"(\w+\(REG,)@__num(\d+),", r"\1\2,", item)
        # move(list, 1, 3, base, REG): a count written into the code
        item = re.sub(r"(\w+\((?:\{\.\.\.\}|\w+|\w+\(.*\)),1,)(\d+)(,(?:" + FIELD + r"|\d+),REG\))", r"\1@__num\2\3", item)
        item = re.sub(r"(\w+\((?:\{\.\.\.\}|\w+|\w+\(.*\)),1,(?:" + FIELD + r"),)(\d+)(,REG\))", r"\1@__num\2\3", item)
        out.append(item)
    return "".join(out)
