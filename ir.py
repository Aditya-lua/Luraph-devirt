"""Lift the selected dispatch handlers. Register snapshots are evidence, never source text."""

import functools
import math
import re
from collections import defaultdict
from dataclasses import dataclass, field, replace

from lift import lift

FIELD = r"@\w+(?::\d+)?"
REG = r"REG\[" + FIELD + r"\]"
ATOM = "(?:" + REG + "|" + FIELD + ")"
OP = r"(?:\.\.|==|~=|<=|>=|//|[+*/%^<>-])"
TERM = "(?:" + ATOM + r"|[A-Za-z_]\w*|\d+(?:\.\d+)?)"
# Continue in another dispatch loop. It may hand the loop's cached locals back to the outer ones.
SWITCH = re.compile(
    r"(?:\w+,PC=" + FIELD + "," + FIELD + r"(?:\+\d+)?;)?(?:\w+=" + FIELD + r";)?(?:PC(?:,(?!REG\b)\w+)*=" + FIELD + r"(?:\+\d+)?(?:,(?!REG\b)\w+)*;)?break;")
EXPR = re.compile(f"(#|not |-|)?({TERM})(?:({OP})({TERM}))?")
UINT32 = re.compile(
    r"local (\w+),(\w+),(\w+)=("
    + FIELD
    + "),("
    + REG
    + r");repeat local (\w+)=\2%4294967296;if \6~=\6 then \3=0;break;end;\3=\6-\6%1;until true;REG\[\1\]=\3;"
)
INDEX = re.compile("(" + REG + "|" + FIELD + r")\[(?:(" + ATOM + r")|(\d+))\]")
INDEX2 = re.compile("(" + REG + r")\[(" + ATOM + r")\]\[(" + ATOM + r")\]")
ESCAPE = re.compile(r"\\x([0-9a-f]{2})")
IDENT = re.compile(r"[A-Za-z_]\w*", re.ASCII)
KEYWORDS = set(
    "and break do else elseif end false for function if in local nil not or repeat return then true until while continue".split()
)


def literal(value):
    if value.startswith("key:"):
        return "r" + str(int(value[4:]))  # a private variable of the VM, kept like a register
    if value in ("nil", "b:true", "b:false"):
        return value.split(":")[-1]
    if value.startswith("s:"):
        text = value[2:].replace('"', '\\"')
        if re.search(r'\\(?!x[0-9a-f]{2}|")', text) or not text.isprintable():
            raise ValueError("invalid string encoding")
        return '"' + ESCAPE.sub(lambda m: "\\%03d" % int(m[1], 16), text) + '"'
    if value.startswith("n:"):
        n = value[2:]
        if re.fullmatch(r"-?\d{1,19}", n):
            return n if n != "-0" else "-0.0"
        number = float(n)
        if math.isfinite(number):
            return repr(number)
        return "(0 / 0)" if math.isnan(number) else "math.huge" if number > 0 else "(-math.huge)"
    if value.startswith("e:") and re.fullmatch(r"[A-Za-z_]\w*\.[A-Za-z_]\w*", value[2:], re.ASCII):
        return "Enum." + value[2:]
    if value.startswith("v:"):
        _, name, components = value.split(":", 2)
        arities = dict(
            UDim=2,
            UDim2=4,
            Color3=3,
            Vector2=2,
            Vector3=3,
            CFrame=12,
            Rect=4,
            NumberRange=2,
        )
        numbers = components.split(",")
        if (
            name in arities
            and len(numbers) == arities[name]
            and all(
                re.fullmatch(r"-?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?", n) and math.isfinite(float(n))
                for n in numbers
            )
        ):
            return name + ".new(" + ", ".join(literal("n:" + n) for n in numbers) + ")"
    raise ValueError("unsupported literal " + value[:40])


def closure_target(handler):
    """Operand with the register that receives a new function: named directly or read first."""
    if "/2 or 0;" in handler:
        return re.findall(r"REG\[(" + FIELD + r")\]=(?:@__local_)?\w+;", handler)[-1]
    direct = re.search(r"REG\[(" + FIELD + r")\]=" + FIELD + r"\(", handler)
    return direct[1] if direct else re.search(FIELD, handler)[0]


def registers(base, count):
    if not (0 <= count <= 256 and 0 <= base <= 4096):
        raise ValueError("invalid register range")
    return tuple("r" + str(base + k) for k in range(count))


@dataclass(frozen=True)
class Op:
    kind: str
    out: tuple = ()
    args: tuple = ()
    detail: str = ""

    def __str__(self):
        lhs = ",".join(self.out) + " = " if self.out else ""
        return (lhs + self.kind + " " + self.detail + " " + ", ".join(map(str, self.args))).strip()


class Reads(dict):
    """Operand values of an instruction. "@__num5" is a register number written in the handler."""

    def __missing__(self, name):
        if name.startswith("@__num"):
            return "n:" + name[len("@__num"):]
        raise KeyError(name)


def decrypts(handler):
    """A handler that touches no guest register and works with key constants: it unpacks code."""
    return "REG[" not in handler and bool(
        re.search(r"536870911|16843009|262143|<2097152 and |,127\)|,\d{8,10}\)", handler))


def statements(text):
    """Split at every statement end outside blocks and brackets."""
    found, depth, start, value = [], 0, 0, False
    for m in re.finditer(r"=if\b|\b(?:if|do|function|repeat|end|until)\b|[;(){}\[\]]", text):
        word = m[0]
        if word == ";":
            if not depth:
                found.append(text[start:m.end()])
                start = m.end()
        elif word in ("end", "until", ")", "}", "]"):
            depth -= 1
        elif word != "=if":
            depth += 1
    if text[start:]:
        found.append(text[start:])
    return found


def carried(before, after):
    """Whether a scratch variable set in one piece is still read in a later one."""
    names = set()
    for m in re.finditer(r"(?:^|;|\bthen |\bdo |\belse )(?:local )?([A-Za-z_][\w,]*)=(?!=)", before):
        names.update(m[1].split(","))
    for name in names - {"PC", "REG"}:
        use = re.search(r"(?<![\w@.:])" + name + r"\b", after)
        if not use:
            continue
        # Set again first, in a statement that does not read the old value either.
        begin = after.rfind(";", 0, use.start()) + 1
        left, _, right = after[begin:].partition(";")[0].partition("=")
        if not re.fullmatch(r"(?:local )?[A-Za-z_]\w*(?:,[A-Za-z_]\w*)*", left):
            return True
        if not right or re.search(r"(?<![\w@.:])" + name + r"\b", right):
            return True
    return False


def split_values(text):
    """Top-level comma-separated items."""
    out, depth, start = [], 0, 0
    for i, c in enumerate(text):
        depth += (c in "({[") - (c in ")}]")
        if c == "," and not depth:
            out.append(text[start:i])
            start = i + 1
    return out + [text[start:]]


SCRATCH = r"[A-Za-z_]\w*"


def simpler(part):
    """The same handler with one assignment per statement and small scratch numbers filled in."""
    part = re.sub(r"\blocal (\w+)=([^;,]+);if \1 then", r"if \2 then", part)
    items = []
    for item in statements(part):
        left, equal, right = item[:-1].partition("=")
        targets, values = split_values(left), split_values(right)
        if (not equal or item[-1] != ";" or right.startswith("=") or len(targets) < 2 or len(targets) != len(values)
                or not all(re.fullmatch(SCRATCH + r"|REG\[(?:" + FIELD + r"|" + SCRATCH + r"(?:\+1)?)\]", t) for t in targets)):
            items.append(item)
            continue
        # All values are read before anything is written. Find an order that keeps that true.
        pending, order = list(zip(targets, values)), []
        def reads(value, target):
            if target.startswith("REG["):
                return any(slot != target and not (NUMBERED.fullmatch(slot) and NUMBERED.fullmatch(target))
                           or slot == target for slot in re.findall(r"REG\[[^\]]*\]", value)) or "(" in value
            names = re.findall(r"(?<![\w@.:])" + target + r"\b", value)
            return bool(names)
        while pending:
            for pair in pending:
                others = [p for p in pending if p is not pair]
                if not any(reads(v, pair[0]) or reads(t, pair[0]) for t, v in others) and not (
                        "(" in pair[1] and others):
                    order.append(pair)
                    pending.remove(pair)
                    break
            else:
                break
        items += [item] if pending else [t + "=" + v + ";" for t, v in order]
    # A small number written into the code is an operand like any other, only a fixed one.
    known, out = {}, []
    for item in items:
        left, equal, right = item.partition("=")
        plain = re.fullmatch(SCRATCH, left) and left not in ("PC", "REG")
        head, body = (left + equal, right) if plain else ("", item)
        for name, value in known.items():
            body = re.sub(r"REG\[" + name + r"\]", f"REG[@__num{value}]", body)
            body = re.sub(r"REG\[" + name + r"\+(\d+)\]", lambda m: f"REG[@__num{int(value) + int(m[1])}]", body)
            body = re.sub(r"(?<![\w@.:\[])" + name + r"\b(?!=)", f"@__num{value}", body)
        body = re.sub(r"^(\d{1,4});$", r"@__num\1;", body) if plain else re.sub(r"\]=(\d{1,4});$", r"]=@__num\1;", body)
        # f(REG[4](g(REG,5,6))): the arguments 5 to 6 are the two after register 4.
        body = re.sub(
            r"REG\[@__num(\d+)\]\((\w+)\(REG,(\d+),(\d+|[^()]*?\+[^()]*)\)\)",
            lambda m: m[0] if int(m[3]) != int(m[1]) + 1 else
            f"REG[@__num{m[1]}]({m[2]}(REG,@__num{m[1]}+1,"
            + (f"@__num{m[1]}+@__num{int(m[4]) - int(m[1])}" if m[4].isdigit() else m[4]) + "))", body)
        item = head + body
        for name in re.findall(r"(?<![\w@.:\[])(?:local )?(" + SCRATCH + r")(?=(?:,[\w,]+)?=(?!=))", item):
            known.pop(name, None)
        if plain and (number := re.fullmatch(r"@__num(\d+);", body)):
            known[left] = number[1]
        elif re.search(r"\b(?:for|do|repeat|then|function)\b", item):
            known = {}
        out.append(item)
    # Scratch numbers that nothing in the handler reads any more. What is loaded from a register
    # stays: the state of a loop is kept that way until the next instruction.
    for i in range(len(out) - 1, -1, -1):
        name = re.match("(" + SCRATCH + r")=(?:@\w+(?::\d+)?|\w+[+-][@\w:+-]+);$", out[i])
        if name and name[1] not in ("PC", "REG") and not carried(out[i], "".join(out[i + 1:])):
            del out[i]
    return "".join(out)


NUMBERED = re.compile(r"REG\[@__num\d+\]")


@functools.lru_cache(maxsize=65536)
def refine(part):
    """Split a combined handler into pieces that are each understood, if there is such a split."""
    from recovery import is_closure

    def known(piece):
        try:
            if one_closure(piece) and is_closure(piece) or Step(0, 1, 1, 0, {}, piece, reads={}).control(piece) is not None:
                return True
        except (KeyError, ValueError, IndexError, TypeError, AttributeError):
            if re.match(r"PC=|if .*then PC=", piece):
                return True
        try:
            lift(piece)
            return True
        except (KeyError, ValueError, IndexError, TypeError, AttributeError):
            return False

    if known(part):
        return (part,)
    return pieces(statements(part), known) or pieces(statements(simpler(part)), known) or (part,)


def one_closure(piece):
    """Creates a function and does nothing else that shows."""
    return len(re.findall(r"REG\[[^\]]*\]=(?!=)", piece)) == 1 and "PC" not in piece and "return" not in piece


def pieces(items, known):
    if not 1 <= len(items) <= 64:
        return None
    best = {len(items): ()}
    for i in range(len(items) - 1, -1, -1):
        for j in range(min(len(items), i + 16), i, -1):  # the longest known piece first
            piece = "".join(items[i:j])
            if j in best and not carried(piece, "".join(items[j:])) and known(piece):
                best[i] = (piece,) + best[j]
                break
    return best.get(0)


@dataclass(slots=True)
class Step:
    frame: int
    loop: int
    pc: int
    opcode: int
    regs: dict
    handler: str
    reads: dict = field(default_factory=Reads)
    captures: dict = field(default_factory=dict)
    ops: list = field(default_factory=list)
    after: dict = field(default_factory=dict)
    taken: bool | None = None
    definition: int = 0
    occurrences: int = 0
    unknown: int = 0
    needs_regs: bool = False
    error_slots: tuple = ()
    loose: int = 0

    def arg(self, token):
        if token.startswith("REG["):
            return "r" + str(self.index(token[4:-1]))
        if re.fullmatch(r"\d+", token):
            return token
        if re.fullmatch(r"\d+\.\d+", token):
            return token
        if IDENT.fullmatch(token):
            if token == "true" or token == "false" or token == "nil":
                return token
            return token
        return literal(self.reads[token])

    def index(self, token):
        value = self.reads[token]
        if not (value.startswith("n:") and 0 <= int(value[2:]) <= 4096):
            raise ValueError("invalid register or operand")
        return int(value[2:])

    def expression(self, text):
        m = EXPR.fullmatch(text)
        if m:
            if m[3]:
                return ((self.arg(m[2]), self.arg(m[4])), m[3])
            return ((self.arg(m[2]),), (m[1] or "").strip())
        raise ValueError("unrecognized expression")

    def statement(self, h):
        match = re.fullmatch(f"({REG})(?:\\[({ATOM})\\])?=(.+)", h)
        out = ()
        if match:
            dst, key, h = self.arg(match[1]), match[2], match[3]
            out = (dst,)
            if key:
                return Op("set", (), (dst, self.arg(key), self.arg(h)))
            if h == "{}":
                return Op("table", out)
            if EXPR.fullmatch(h):
                return Op("expr", out, *self.expression(h))
            get = INDEX.fullmatch(h)
            if get:
                receiver = get[1]
                key = get[2] or get[3]
                return Op("get", out, (self.arg(receiver), self.arg(key)))
            env = re.fullmatch(f"(\\w+)(?:\\[({FIELD})\\](?:\\[({ATOM})\\])?)?", h)
            if env:
                if not env[2]:
                    if env[1] in ("true", "false", "nil"):
                        return Op("expr", out, (env[1],))
                    return Op("global", out, (), env[1])
                first = self.reads[env[2]]
                if first.startswith("n:"):
                    obj = "u" + str(self.index(env[2]))
                    if env[3]:
                        return Op("get", out, (obj, self.arg(env[3])))
                    return Op("expr", out, (obj,))
                if first.startswith("s:"):
                    key = first[2:]
                    if IDENT.fullmatch(key) and key not in KEYWORDS:
                        return Op("global", out, (self.arg(env[3]),) if env[3] else (), key)
            bit = re.fullmatch(f"(\\w+)\\(({ATOM}),({ATOM})\\)", h)
            if bit:
                return Op("bit", out, (self.arg(bit[2]), self.arg(bit[3])), bit[1])
        call = re.fullmatch(f"(?:(\\w+)\\((?:\\w+,)?)?({REG})\\((.*)\\)", h)
        if call:
            args = call[3]
            if call[1]:
                if not args.endswith(")"):
                    raise ValueError("incomplete pack")
                args = args[:-1]
            spread = re.search(f"\\w+\\(({REG}),1,\\1\\.n\\)$", args)
            if spread:
                args = args[: spread.start()].rstrip(",")
            params = [self.arg(call[2])]
            if args:
                params.extend(map(self.arg, args.split(",")))
            if spread:
                params.append("*" + self.arg(spread[1]))
            return Op("pack" if call[1] else "call", out, tuple(params))
        raise ValueError("unrecognized statement")

    def returning(self, h):
        before, sep, tail = h.rpartition("return ")
        fields = re.findall(ATOM, before.split("end;")[-1])
        if not sep:
            raise ValueError("missing return")
        if tail.startswith("false,false;"):
            return Op("return")
        if tail.startswith("false,false,"):
            return Op("return", (), registers(*map(self.index, fields[-2:])))
        if tail.startswith("true,true,"):
            return Op("tail", (), ("r" + str(self.index(fields[0])), *map(self.arg, fields[1:])))
        if tail.startswith("false,true,REG["):
            return Op("return", (), ("*r" + str(self.index(fields[-1])),))
        if tail.startswith("false,true,"):
            args = list(map(self.arg, fields))
            if ".n" in tail and len(args) >= 2 and args[-2] == args[-1]:
                args[-2:] = ["*" + args[-1]]
            return Op("return", (), tuple(args))
        raise ValueError("unsupported return")

    def resolve(self, item):
        """Turn a symbolic operand from lift.py into a register, upvalue or literal."""
        if item.startswith("*"):
            return "*" + self.resolve(item[1:])
        kind, rest = item[0], item[1:]
        if kind == "=":
            return rest
        name, _, shift = rest.partition("+")
        if kind == "L":
            return literal(self.reads[name])
        if kind == "R":
            return "r" + str(self.index(name) + int(shift or 0))
        if kind == "U":
            return "u" + str(self.index(name))
        value = self.reads[name]
        if value.startswith("n:"):
            return "u" + str(self.index(name))
        if value.startswith("s:") and IDENT.fullmatch(value[2:]) and value[2:] not in KEYWORDS:
            return value[2:]
        raise ValueError("invalid environment name")

    def span(self, base, count, extra, packed=False):
        values = list(registers(self.index(base), self.index(count) + extra))
        if packed:
            values[-1] = "*" + values[-1]
        return tuple(values)

    def lifted(self, sym):
        kind, detail = sym.kind, sym.detail
        if kind == "close" and any(arg[1:] not in self.reads for arg in sym.args):
            return Op("close")  # nothing was captured, so the running VM did not look at its operands
        if kind == "vm" and sym.out:
            return Op("expr", tuple(map(self.resolve, sym.out)), tuple(map(self.resolve, sym.args)))
        if kind in ("vm", "leave"):
            return Op(kind)
        out = tuple(map(self.resolve, sym.out))
        args = tuple(map(self.resolve, sym.args))
        if kind == "store":
            name = self.resolve(detail)
            if name.startswith("u") and self.reads[detail[1:]].startswith("n:"):
                raise ValueError("assignment to a captured value")
            return Op("store", (), args, name)
        if kind in ("clear", "collect"):
            first, last = map(self.index, sym.span[:2])
            covered = registers(first, max(0, last - first + 1))
            return Op("expr", covered, ("nil",) * len(covered)) if kind == "clear" else Op("collect", out, covered)
        if sym.span:
            args = args + self.span(*sym.span)
        if sym.results:
            out = registers(*map(self.index, sym.results))
        if kind == "args":
            return Op("args", args, (), detail)
        if kind == "array":
            return Op("array", (), args, str(self.index(detail)))
        if kind == "global" and (len(detail) < 3 and detail not in ("os", "_G")):
            raise ValueError("unresolved VM variable " + detail)
        if kind == "not":
            return Op("expr", out, args, "!" + detail)
        first = sym.args[0] if sym.args else ""
        if first.startswith("E") and self.reads[first[1:]].startswith("s:"):
            if kind == "expr":
                return Op("global", out, (), args[0])
            if kind == "get":
                return Op("global", out, args[1:], args[0])
        return Op(kind, out, args, detail)

    def control(self, h):
        """Handlers that move the program counter; None when h is not one of them."""
        if re.fullmatch(r"PC=" + ATOM + r";", h) or SWITCH.fullmatch(h):
            return Op("jump")
        test = re.fullmatch(
            r"(?:if (?P<a>.+?)\s*then PC=(?P<b>" + FIELD + r")(?:-\d+)?;end;"
            r"|PC=if (?P<c>.+?)\s*then (?P<d>" + FIELD + r")\s*else (?P<e>" + FIELD + r");)", h
        )
        if test:
            condition = (test["a"] or test["c"]).strip()
            taken = (test["b"] or test["d"]) in self.reads
            if condition.startswith("not(") and condition.endswith(")"):
                condition, taken = condition[4:-1], not taken
            result = Op("test", (), *self.expression(condition))
            self.taken = taken
            return result
        return None

    def decode_part(self, h, arity):
        result = self.control(h)
        if result is not None:
            return result
        try:
            symbol = lift(h)
        except ValueError:
            symbol = None
        if symbol is not None:
            return self.lifted(symbol)
        result = self.decode_loose(h, arity)
        if result.kind not in ("closure", "for", "generic", "next"):
            self.loose += 1
        return result

    def decode_loose(self, h, arity):
        """Older pattern search for layouts that lift.py does not know.

        It inspects fragments instead of the whole handler, so results other than closures
        and loop control are counted in `loose` and never reported as verified.
        """
        fields = re.findall(FIELD, h)
        mul32 = re.fullmatch(
            r"(?=.*4294967295)(?=.*65535)(?=.*repeat)(?s:local (\w+),\w+,\w+=("
            + FIELD
            + r"),REG\[("
            + FIELD
            + r")\],("
            + ATOM
            + r");.*REG\[\1\]=\w+;)",
            h,
        )
        if mul32:
            _, dest, left, right = mul32.groups()
            return Op(
                "u32mul",
                (self.arg("REG[" + dest + "]"),),
                (self.arg("REG[" + left + "]"), self.arg(right)),
            )
        conversion = UINT32.fullmatch(h)
        if conversion:
            return Op(
                "uint32",
                (self.arg("REG[" + conversion[4] + "]"),),
                (self.arg(conversion[5]),),
            )
        if "{...}" in h:
            variadic = "...))" in h
            if variadic:
                count, base = map(self.index, fields[:2])
                count -= 1
            else:
                base = self.index(fields[0])
                count = self.index(fields[1]) if len(fields) > 1 else arity
            return Op("args", registers(base, count + int(variadic)), (), "..." if variadic else "")
        closure_layout = ("/3;" in h and "*3;" in h) or ("/2 or 0;" in h and "*2;" in h) or (
            re.search(r"#\w+/3", h)
            and re.search(r"for \w+=1,\w+,1", h)
            and re.search(r"\[-[12]\]", h)
            and re.search(r"REG\[", h)
        )
        if closure_layout:
            return Op("closure", registers(self.index(closure_target(h)), 1))
        if "return " in h:
            return self.returning(h)
        if "+2]+0;" in h and "+1]+0;" in h:
            return Op("for", (), registers(self.index(fields[0]), 3))
        if "{[" in h and "+2]" in h and "PC" in h and "REG[" in h:
            return Op("generic", (), registers(self.index(fields[0]), 3))
        if "else PC=" in h and "then REG[" in h:
            branch = re.search(r"PC(?:,\w+)?=(" + FIELD + ")", h)
            self.taken = branch[1] in self.reads
            count = h.count("]=")
            base = self.index(fields[0]) if fields[0] in self.reads else None
            return Op("next", registers(base, count) if base is not None else ())
        folded = re.fullmatch(
            r"PC=if \w+==(\d+) then (?:REG\[("
            + FIELD
            + r")\]|("
            + FIELD
            + r")) else if REG\[("
            + FIELD
            + r")\] then ("
            + FIELD
            + ") else ("
            + FIELD
            + ");",
            h,
        )
        if folded:
            constant, first_reg, first_pc, condition, yes, no = folded.groups()
            if self.opcode == int(constant):
                target = first_reg or first_pc
                if first_reg:
                    return Op("jump", (), (self.arg("REG[" + target + "]"),))
                self.taken = target in self.reads
                return Op("jump")
            self.taken = yes in self.reads
            return Op("test", (), (self.arg("REG[" + condition + "]"),))
        folded = re.fullmatch(
            r"PC=if \w+==(\d+) then if REG\[("
            + FIELD
            + r")\] then ("
            + FIELD
            + ") else ("
            + FIELD
            + ") else ("
            + FIELD
            + ");",
            h,
        )
        if folded:
            constant, condition, yes, no, first = folded.groups()
            if self.opcode != int(constant):
                self.taken = first in self.reads
                return Op("jump")
            self.taken = yes in self.reads
            return Op("test", (), (self.arg("REG[" + condition + "]"),))
        test = re.match(r"(?:PC=)?if (.+?)\s*then (?:PC=)?(" + FIELD + ")", h)
        if test:
            self.taken = test[2] in self.reads
            cond = test[1].strip()
            if cond.startswith("not(") and cond.endswith(")"):
                cond = cond[4:-1]
                self.taken = not self.taken
            return Op("test", (), *self.expression(cond))
        if h.startswith("PC=") or ("break;" in h and "REG" not in h):
            return Op("jump")
        nested = re.fullmatch(
            r"REG\[(" + FIELD + r")\]=REG\[(" + FIELD + r")\]\[(" + ATOM + r")\];",
            h,
        )
        if nested:
            return Op(
                "get",
                (self.arg("REG[" + nested[1] + "]"),),
                (self.arg("REG[" + nested[2] + "]"), self.arg(nested[3])),
            )
        if re.search(r"REG\[\w+\]\(", h) and ("REG," in h or ".n" in h):
            base, count, outputs = map(self.index, fields[:3])
            params = list(registers(base, count + 1))
            if ".n" in h:
                params[-1] = "*" + params[-1]
            if re.search(r"REG\[\w+\]=", h) and "for " not in h:
                return Op("pack", registers(base, 1), tuple(params))
            return Op("call", registers(base, outputs), tuple(params))
        dynamic = re.fullmatch(f"({REG})\\((.*)\\)", h)
        if dynamic:
            args = [dynamic[2]] if dynamic[2] else []
            params = [self.arg(dynamic[1])]
            params.extend(self.arg(arg) for arg in args[0].split(",") if arg)
            return Op("call", (), tuple(params))
        if re.search(r"REG\[\w+\]=\w+\([\w,]*\)", h) and "REG[" in h:
            base = self.index(fields[0])
            args = registers(base, len(re.findall(r"REG\[\w+\+\d+\]", h)) + 1)
            return Op("call", args[:1], args)
        if "REG[" in h and ("(REG," in h or "for " in h) and len(fields) == 3 and "+1" in h:
            base, count, start = map(self.index, fields)
            params = list(registers(base, count + 1))
            if ".n" in h:
                params[-1] = "*" + params[-1]
            return Op("array", (), tuple(params), str(start))
        pair = re.search(f"\\b(\\w+)=({FIELD});REG\\[\\1\\],REG\\[\\1\\+1\\]=({ATOM}),({ATOM});", h)
        if pair:
            return Op("expr", registers(self.index(pair[2]), 2), (self.arg(pair[3]), self.arg(pair[4])))
        if "+1]=" in h and len(fields) == 3 and "REG[" in h:
            return Op(
                "method",
                registers(self.index(fields[0]), 2),
                ("r" + str(self.index(fields[1])), self.arg(fields[2])),
            )
        put = re.match(f"(?:local )?(\\w+)=({FIELD});(\\w+)=REG\\[\\1\\];", h)
        if put:
            return Op("store", (), ("r" + str(self.index(put[2])),), put[3])
        if h.startswith("REG[") and re.fullmatch(r"[^;]*;(?:PC\+=\d+;)?", h):
            return self.statement(h.split(";")[0])
        put = re.fullmatch(f"({FIELD})\\[({ATOM})\\]=({ATOM});(?:PC\\+=\\d+;)?", h)
        if put:
            return Op("set", (), tuple(map(self.arg, put.groups())))
        raise ValueError("unsupported handler")

    @staticmethod
    def parts(h):
        """Split a fused handler where a statement starts to use the next instruction."""
        breaks, depth = [], 0
        for m in re.finditer(r"=if [^;]*;|\b(?:if|do|function|repeat|end|until)\b|;", h):
            word = m[0]
            if word.startswith("=if") or word == ";":
                if not depth:
                    breaks.append(m.end())
            else:
                depth += -1 if word in ("end", "until") else 1
        parts, start, offset = [], 0, 0
        for m in re.finditer(r"@\w+:(\d+)", h):
            if int(m[1]) <= offset:
                continue
            split = max((x for x in breaks if start < x <= m.start()), default=start)
            if split > start:
                parts.append(h[start:split])
                start = split
            offset = int(m[1])
        parts.append(h[start:])
        # A working value set in one piece and read in a later one keeps the two together.
        merged = []
        for part in parts:
            if merged and carried(merged[-1], part):
                merged[-1] += part
            else:
                merged.append(part)
        return [piece for part in merged for piece in refine(part)]

    def decode(self, arity):
        h = self.handler
        self.loose = 0
        if not h or decrypts(h) or "REG[" not in h and "PC,PC,PC;" in h:
            return [Op("vm")]
        result = []
        for part in self.parts(h):
            try:
                result.append(self.decode_part(part, arity))
            except (KeyError, ValueError, IndexError, TypeError, AttributeError):
                result.append(Op("unknown", detail=part[:250]))
        return result


class Trace:
    def __init__(self, vm, lines):
        self.frames, self.args, self.functions = {}, {}, {}
        self.count = self.unknown = 0
        self.evidence, self.definitions, self.messages = [], [], set()
        self.overrides = []
        self.private = {"@__local_" + n: "key:" + str(i) for n, i in vm.private_registers().items()}
        registers, variants = {}, {}
        last_frame = None
        for line in lines:
            if line.startswith("D\t"):
                _, frame, ident, *delta = line.split("\t")
                frame, ident = int(frame), int(ident)
                steps = self.frames[frame]
                if not (1 <= ident <= len(self.definitions)):
                    raise ValueError("invalid trace definition reference")
                step = self.definitions[ident - 1]
                if "{...}" in step.handler:
                    arity = len(self.args[frame])
                    if (ident, arity) not in variants:
                        variant = replace(step, occurrences=0)
                        self.decode(variant, arity)
                        variants[(ident, arity)] = variant
                    step = variants[(ident, arity)]
                if frame not in registers:
                    registers[frame] = {}
                regs = registers[frame]
                for item in delta:
                    slot, value = item.split("=", 1)
                    if value == "nil":
                        regs.pop(int(slot), None)
                    else:
                        regs[int(slot)] = value
                        if value.startswith("s:LPH:"):
                            self.messages.add(value)
                if steps and steps[-1].frame:
                    steps[-1].after = regs.copy()
                step.occurrences += 1
                if step.needs_regs or (
                    step.error_slots and any(regs.get(i) == "global:error" for i in step.error_slots)
                ):
                    step = replace(step, frame=frame, regs=regs.copy(), captures={}, after={}, occurrences=0)
                    self.evidence.append(step)
                steps.append(step)
                last_frame = frame
                self.count += 1
                continue
            tag, *fields = line.split("\t")
            if tag == "ENTER":
                key, count = map(int, fields[:2])
                if key != len(self.frames) + 1 or len(fields) != count + 2:
                    raise ValueError("invalid frame")
                self.frames[key] = []
                self.args[key] = fields[2:]
            elif tag == "FUNCTION":
                self.functions[int(fields[0])] = fields[1]
            elif tag == "DEF":
                ident, loop, pc, opcode = map(int, fields[:4])
                if ident != len(self.definitions) + 1:
                    raise ValueError("out-of-order trace definition")
                step = Step(0, loop, pc, opcode, {}, vm.handler(loop, opcode), definition=ident)
                for item in fields[4:]:
                    name, value = item.split("=", 1)
                    step.reads.setdefault("@" + name, value)
                self.decode(step, 0)
                self.definitions.append(step)
            elif tag == "CAPTURE":
                index, mode, slot = fields
                step = self.materialize(last_frame, registers)
                step.captures[int(index)] = (mode, int(slot))
            elif tag == "STEP":
                frame, loop, pc, opcode = map(int, fields[:4])
                if frame in registers:
                    raise ValueError("unexpected full snapshot after delta")
                regs = {int(k): v for k, v in (x.split("=", 1) for x in fields[4:])}
                self.messages.update(v for v in regs.values() if v.startswith("s:LPH:"))
                step = Step(frame, loop, pc, opcode, regs, vm.handler(loop, opcode))
                frame_steps = self.frames[frame]
                if frame_steps:
                    frame_steps[-1].after = regs
                frame_steps.append(step)
                self.evidence.append(step)
                self.count += 1
                last_frame = frame
            elif tag == "READ":
                name, value = fields[-2:]
                frame = int(fields[0]) if len(fields) == 3 else last_frame
                step = self.materialize(frame, registers)
                if step.definition and "@" + name not in step.reads:
                    if not step.occurrences:
                        step.reads = step.reads.copy()
                        step.occurrences = 1
                        self.overrides.append((step, len(self.frames[frame])))
                    step.reads["@" + name] = value
                    self.decode(step, len(self.args[frame]))
                step.reads.setdefault("@" + name, value)
        if not self.count or not self.frames.get(1):
            raise ValueError("no guest instructions recorded")
        for step in self.evidence:
            if step.definition:
                continue
            self.decode(step, len(self.args[step.frame]))
        self.variants = variants
        self.unknown = sum(step.unknown for steps in self.frames.values() for step in steps)
        self.bit_candidates, self.error_calls = defaultdict(set), []
        self.closures = defaultdict(list)
        for frame, steps in self.frames.items():
            for step in steps:
                if any(op.kind == "closure" for op in step.ops):
                    self.closures[frame].append(step)
                for op in step.ops:
                    if (
                        op.kind == "call"
                        and len(op.args) == 2
                        and op.args[0].startswith("r")
                        and step.regs.get(int(op.args[0][1:])) == "global:error"
                    ):
                        self.error_calls.append((frame, step.pc, op.args[1]))

    def decode(self, step, arity):
        step.taken = None
        for name in re.findall(r"@__local_\w+", step.handler):
            if name in self.private:
                step.reads[name] = self.private[name]
        step.ops = step.decode(arity)
        step.needs_regs = any(op.kind in ("bit", "closure") for op in step.ops)
        step.error_slots = tuple(
            int(op.args[0][1:])
            for op in step.ops
            if op.kind == "call" and len(op.args) == 2 and op.args[0].startswith("r")
        )
        step.unknown = sum(op.kind == "unknown" for op in step.ops)

    def materialize(self, frame, registers):
        step = self.frames[frame][-1]
        if not step.frame:
            step = replace(step, frame=frame, regs=registers[frame].copy(), captures={}, after={}, occurrences=0)
            self.frames[frame][-1] = step
            self.evidence.append(step)
        return step

    def listing(self):
        yield "# Frame | loop:PC | opcode | inferred operations | reads | changed registers\n"

        def row(label, step):
            reads = " ".join(k + "=" + v for k, v in step.reads.items())
            regs = " ".join(f"r{i}={v}" for i, v in step.after.items() if step.regs.get(i) != v)
            ops = " / ".join(map(str, step.ops))
            return f"{label}\t{step.loop}:{step.pc}\t{step.opcode}\t{ops}\t{reads}\t{regs}\n"

        for step in self.evidence:
            if step.definition:
                continue
            yield row(step.frame, step)
        if self.definitions:
            yield "# D rows in trace.log use these definitions. Late reads override a single frame step.\n"
            for step in self.definitions:
                if not step.occurrences:
                    continue
                yield row(f"DEF {step.definition} x{step.occurrences}", step)
            for (ident, arity), step in self.variants.items():
                yield row(f"DEF {ident} args={arity} x{step.occurrences}", step)
            for step, pos in self.overrides:
                yield row(f"READ {step.frame}:{pos} DEF {step.definition}", step)
