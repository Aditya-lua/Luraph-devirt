# ts a file that came from discord.gg/tbjBPTRnp
"""Emit Lua 5.1 / Luau source from structured guest operations."""
import re
from collections import Counter

from ir import IDENT, KEYWORDS
from flow import variables
from native import render

OPENS_BLOCK = re.compile(r"(?:\b(?:then|else|do|repeat)|\bfunction(?: \w+)?\([\w, .]*\))$")
LOCAL_LIMIT = 150


def access(obj, key):
    if obj.startswith('"'):
        obj = "(" + obj + ")"
    if key.startswith('"') and key.endswith('"') and IDENT.fullmatch(key[1:-1]) and key[1:-1] not in KEYWORDS:
        return obj + "." + key[1:-1]
    return obj + "[" + key + "]"


def expression(args, operator):
    if not operator:
        return ", ".join(args)
    if operator.startswith("!"):
        return "not (" + expression(args, operator[1:]) + ")"
    if operator == "^" and args[0].startswith("-"):
        args = ["(" + args[0] + ")", args[1]]
    if len(args) == 1:
        return operator + (" " if operator == "not" or args[0].startswith("-") else "") + args[0]
    return f"{args[0]} {operator} {args[1]}"


def call_target(text):
    """Make an expression safe as Lua's callable prefix."""
    if text.startswith("(") or re.fullmatch(
        r"[A-Za-z_]\w*(?:(?:\.[A-Za-z_]\w*)|(?:\[[^\]]+\]))*", text
    ):
        return text
    return "(" + text + ")"


class LostValue(ValueError):
    """A value was moved to its place of use, but that place never read it."""


class Emitter:
    def __init__(self, target):
        self.bit = "bit32" if target == "Roblox" else "bit"
        self.helpers = set()

    def recover(self, program):
        """Emit the program; a function that cannot be written is stubbed on its own."""
        rejected = []
        for _ in range(2 * len(program.functions) + 1):
            self.helpers, self.current = set(), None
            try:
                return self.source(program), dict(rejected_while_writing=rejected)
            except ValueError as exc:
                fn = self.current
                if fn is None or fn.failed:
                    raise
                if isinstance(exc, LostValue) and not fn.plain:
                    fn.plain = True  # write every value to a variable instead
                    continue
                rejected.append(dict(function=fn.number, error=str(exc)[:200]))
                fn.failed = "could not be written: " + str(exc)
        raise ValueError("no function could be written")

    def long_text(self, text):
        """A long string that is used in several places is written once, at the top."""
        return f"longText[{self.texts.setdefault(text, len(self.texts) + 1)}]"

    def source(self, program):
        self.texts = {}
        given = {"u" + str(index): f"given{index}" for index in program.given}
        main = Body(self, program.functions[0], given)
        lines = main.render(0)
        text = "\n".join(lines) if given else ""
        lines = [f"local given{index} = {value}" for index, value in program.given.items()
                 if re.search(rf"\bgiven{index}\b", text)] + lines
        if self.texts:
            texts = {f"longText[{number}]": text for text, number in self.texts.items()}
            pattern = re.compile(r"longText\[\d+\]")
            uses = Counter(name for line in lines for name in pattern.findall(line))
            once = {name for name in texts if uses[name] == 1}
            lines = [
                pattern.sub(lambda m: texts[m[0]] if m[0] in once else m[0], line) if "longText[" in line else line
                for line in lines
            ]
            shared = [f"{name} = {text}" for name, text in texts.items() if name not in once]
            if shared:
                lines = ["local longText = {}", *shared, ""] + lines
        helpers = []
        if "pack" in self.helpers:
            helpers += [
                "local function packValues(...)",
                "    return {n = select(\"#\", ...), ...}",
                "end",
            ]
        if "unpack" in self.helpers:
            helpers += ["local unpackValues = table.unpack or unpack"]
        if "iterate" in self.helpers:
            helpers += [
                "local function iterate(iterator, state, control)",
                "    return coroutine.wrap(function()",
                "        for a, b, c, d, e, f in iterator, state, control do",
                "            coroutine.yield(true, a, b, c, d, e, f)",
                "        end",
                "        while true do coroutine.yield(false) end",
                "    end)",
                "end",
            ]
        if "append" in self.helpers:
            helpers += [
                "local function appendValues(t, offset, ...)",
                "    for i = 1, select(\"#\", ...) do",
                "        t[offset + i] = select(i, ...)",
                "    end",
                "end",
            ]
        if "uint32" in self.helpers:
            helpers += [
                "local function toUint32(value)",
                "    local reduced = value % 4294967296",
                "    if reduced ~= reduced then return 0 end",
                "    return reduced - reduced % 1",
                "end",
            ]
        if "multiply" in self.helpers:
            helpers += [
                "local function multiplyUint32(a, b)",
                "    a, b = toUint32(a % 4294967296), toUint32(b % 4294967296)",
                "    local low = b % 65536",
                "    return (a * low + (a * ((b - low) / 65536)) % 65536 * 65536) % 4294967296",
                "end",
            ]
        if helpers:
            lines = helpers + [""] + lines
        return ("\n".join(lines) + "\n").encode("utf-8")


class Body:
    def __init__(self, emitter, fn, upvalues):
        self.emitter = emitter
        self.fn = fn
        self.names = dict(upvalues)
        self.locals, self.spilled, self.cells = [], 0, 0
        # Locals and the values and results of one call share 255 registers.
        widest = max((len(node.op.args) + len(node.op.out) for node in fn.nodes.values()), default=0)
        self.limit = max(10, min(LOCAL_LIMIT, 225 - widest))
        self.setup = []
        self.method = None
        self.params = []
        for i, reg in enumerate(fn.params, 1):
            text = reg if fn.native else f"param{fn.number}_{i}" if reg in fn.pinned else f"arg{i}"
            self.params.append(text)
            if reg in fn.boxed:
                self.setup.append(f"local cell{fn.number}_{reg[1:]} = {{{text}}}")
                text = f"cell{fn.number}_{reg[1:]}[1]"
            self.names[reg] = text
        self.lines = []
        self.inline = {}
        self.packed = set()
        self.defs = Counter(x for node in fn.nodes.values() for x in node.op.out)
        self.closures = {
            node.op.out[0]: fn.children[key[:3]].number
            for key, node in fn.nodes.items() if node.op.kind == "closure"
        }

    def declare(self, name):
        """Luau allows 200 locals per function; further ones live in a table."""
        if len(self.locals) + self.cells < self.limit:
            self.locals.append(name)
            return name
        return self.spill()

    def spill(self):
        if not self.spilled:
            self.setup.insert(0, "local spill" + str(self.fn.number) + " = {}")
        self.spilled += 1
        return f"spill{self.fn.number}[{self.spilled}]"

    def name(self, reg):
        if reg not in self.names:
            if reg.startswith("u"):
                raise ValueError("unresolved upvalue " + reg)
            if reg in self.fn.boxed:
                if len(self.locals) + self.cells < self.limit:
                    self.cells += 1
                    cell = f"cell{self.fn.number}_{reg[1:]}"
                    self.setup.append(f"local {cell} = {{}}")
                else:
                    cell = self.spill()
                    self.setup.append(f"{cell} = {{}}")
                self.names[reg] = cell + "[1]"
                return self.names[reg]
            if reg in self.closures and self.defs[reg] == 1:
                name = "fn" + str(self.closures[reg])
            elif reg in self.fn.pinned:
                name = f"shared{self.fn.number}_{reg[1:]}"
            else:
                name = "v" + str(len(self.locals) + 1)
            self.names[reg] = self.declare(name)
        return self.names[reg]

    def read(self, arg):
        if arg.startswith("*"):
            reg = arg[1:]
            if reg in self.packed:
                self.packed.remove(reg)
                return self.inline.pop(reg)
            self.emitter.helpers.add("unpack")
            name = self.read(reg)
            return f"unpackValues({name}, 1, {name}.n)"
        if len(arg) > 2000 and arg.startswith('"'):
            return self.emitter.long_text(arg)
        if not re.fullmatch(r"[ru]\d+", arg):
            return arg
        if arg in self.inline:
            return self.inline.pop(arg)
        return self.name(arg)

    def line(self, depth, text):
        self.flush()
        if text.startswith("("):
            # Luau has no empty statement, so ";" may only end an earlier one in this block.
            previous = next((x for x in reversed(self.lines) if not x.lstrip().startswith("--")), "")
            if previous and not OPENS_BLOCK.search(previous):
                text = ";" + text
        self.lines.append("    " * depth + text)

    def flush(self):
        """Write a delayed "object:method" lookup that no call consumed."""
        if self.method:
            depth, registers, obj, key = self.method
            self.method = None
            function, owner = map(self.name, registers)
            if re.fullmatch(r"[A-Za-z_]\w*", obj):
                self.line(depth, function + ", " + owner + " = " + access(obj, key) + ", " + obj)
            else:
                # Evaluate the object once: it may be a call or a property read.
                self.line(depth, owner + " = " + obj)
                self.line(depth, function + " = " + access(owner, key))

    def render(self, depth):
        pad = "    " * depth
        self.emitter.current = self.fn
        if self.fn.failed:
            return [pad + "-- [unrecovered function] " + one_line(self.fn.failed),
                    pad + f'error("unrecovered function {self.fn.number}")']
        if self.fn.native:
            values = {name: text for name, text in self.names.items() if name.startswith("u")}
            lines = render(self.fn.native, values)
            if any("appendValues(" in line for line in lines):
                self.emitter.helpers.add("append")
            return [pad + "-- [outside the VM] copied, captured variables renamed"] + [pad + line for line in lines]
        if self.fn.layout == "state-machine":
            self.machine(depth)
        else:
            seq = list(self.fn.tree)
            if seq and seq[-1][0] == "op":
                last = self.fn.nodes[seq[-1][1]].op
                if last.kind == "return" and not last.args:
                    seq.pop()
            self.sequence(seq, depth)
        self.flush()
        if self.inline:
            raise LostValue("unused inline value " + ", ".join(self.inline))
        if self.fn.start is not None and self.fn.vararg in self.fn.live[self.fn.start]:
            self.emitter.helpers.add("pack")
            name = self.name(self.fn.vararg)
            self.setup.append(name + " = packValues(...)")
        if self.setup and self.lines and self.lines[0].lstrip().startswith("("):
            self.setup[-1] += ";"
        prefix = [pad + "local " + ", ".join(self.locals)] if self.locals else []
        if self.fn.layout == "state-machine":
            prefix.insert(0, pad + "-- [state machine] " + one_line(self.fn.reason or ""))
        return prefix + [pad + text for text in self.setup] + self.lines

    def machine(self, depth):
        """Write every basic block of a graph that has no structured form."""
        nodes, incoming = self.fn.nodes, Counter()
        for node in nodes.values():
            incoming.update(set(node.edges.values()))
        blocks, work = {}, [self.fn.start]
        while work:
            key = work.pop()
            if key is None or key in blocks:
                continue
            chain = [key]
            while True:
                edges = list(nodes[chain[-1]].edges.values())
                if len(edges) != 1 or edges[0] is None or incoming[edges[0]] != 1 or edges[0] == self.fn.start:
                    break
                if edges[0] in chain or nodes[chain[-1]].op.kind == "idle":
                    break
                chain.append(edges[0])
            blocks[key] = chain
            work.extend(reversed(edges))
        number = {key: i for i, key in enumerate(blocks, 1)}
        state = "state" + str(self.fn.number)
        self.setup.append(f"local {state} = {number[self.fn.start]}" if blocks else f"local {state} = 0")
        iterators = {}

        def goto(level, target):
            self.line(level, "return" if target is None else f"{state} = {number[target]}")

        def block(level, chain):
            items = [("op", key) for key in chain]
            for pos, key in enumerate(chain):
                node = nodes[key]
                op = node.op
                if op.kind in ("for", "generic"):
                    args = [self.read(x) for x in op.args]
                    numeric = op.kind == "for"
                    names = iterators.get(key)
                    if names is None:
                        base = f"iter{self.fn.number}_{len(iterators) + 1}"
                        names = iterators[key] = [self.declare(base + x) for x in (("i", "n", "s") if numeric else ("",))]
                    if numeric:
                        self.line(level, ", ".join(names) + " = " + ", ".join(args))
                        self.line(level, f"{names[0]} = {names[0]} - {names[2]}")
                    else:
                        self.emitter.helpers.add("iterate")
                        self.line(level, names[0] + " = iterate(" + ", ".join(args) + ")")
                elif op.kind == "next":
                    owner = op.args[0]
                    names = iterators.get(owner)
                    if names is None:
                        numeric = nodes[owner].op.kind == "for"
                        base = f"iter{self.fn.number}_{len(iterators) + 1}"
                        names = iterators[owner] = [self.declare(base + x) for x in (("i", "n", "s") if numeric else ("",))]
                    outs = [self.name(x) for x in op.out]
                    if len(names) == 3:
                        i, n, s = names
                        self.line(level, f"{i} = {i} + {s}")
                        test = f"({s} <= 0 and {i} >= {n}) or ({s} > 0 and {i} <= {n})"
                        self.line(level, "if " + test + " then")
                        self.line(level + 1, f"{outs[0]} = {i}")
                    else:
                        fresh = [f"item{k}" for k in range(1, len(outs) + 1)]
                        self.line(level, "local more, " + ", ".join(fresh) + f" = {names[0]}()")
                        self.line(level, "if more then")
                        self.line(level + 1, ", ".join(outs) + " = " + ", ".join(fresh))
                    goto(level + 1, node.edges[True])
                    self.line(level, "else")
                    goto(level + 1, node.edges[False])
                    self.line(level, "end")
                    return
                elif op.kind == "test":
                    test = expression([self.read(x) for x in op.args], op.detail)
                    self.line(level, "if " + test + " then")
                    goto(level + 1, node.edges[True])
                    self.line(level, "else")
                    goto(level + 1, node.edges[False])
                    self.line(level, "end")
                    return
                else:
                    self.operation(level, key, items[pos + 1 : pos + 25])
            self.flush()
            last = nodes[chain[-1]]
            target = next(iter(last.edges.values()))
            if last.op.kind == "idle" or last.op.kind in ("return", "tail"):
                return
            goto(level, target)

        def tree(level, items):
            if len(items) == 1:
                block(level, items[0][1])
                return
            middle = len(items) // 2
            self.line(level, f"if {state} < {number[items[middle][0]]} then")
            tree(level + 1, items[:middle])
            self.line(level, "else")
            tree(level + 1, items[middle:])
            self.line(level, "end")

        self.line(depth, "while true do")
        if blocks:
            tree(depth + 1, list(blocks.items()))
        else:
            self.line(depth + 1, "return")
        self.line(depth, "end")

    def uses(self, reg, op, rest):
        if self.fn.plain or reg in self.fn.pinned or reg.startswith("u"):
            return False
        deps = variables(op.args)
        for i, item in enumerate(rest):
            kind, key = item[:2]
            if key is None:
                return False
            nxt = self.fn.nodes[key]
            if nxt.op.kind in ("for", "generic", "next") and kind == "op":
                return False
            if kind == "loop" or nxt.op.kind == "closure":
                return False
            if reg in variables(nxt.op.args):
                if sum(a.lstrip("*") == reg for a in nxt.op.args) != 1:
                    return False
                if op.kind != "pack" and "*" + reg in nxt.op.args:
                    return False
                if reg not in nxt.op.out and any(reg in self.fn.live[x] for x in nxt.edges.values()):
                    return False
                if op.kind == "pack":
                    return i == 0 and nxt.op.args[-1] == "*" + reg
                if op.kind == "call":
                    return i == 0 and nxt.op.kind in ("call", "return", "expr", "set", "test", "method")
                return True
            if kind != "op" or dep_conflict(nxt.op, deps | {reg}):
                return False
            if op.kind in ("call", "pack", "get", "bit") or (op.kind == "expr" and op.detail):
                return False
        return False

    def assign(self, depth, op, values):
        lhs = ", ".join(self.name(x) for x in op.out)
        if lhs != values:
            self.line(depth, (lhs + " = " if lhs else "") + values)

    def operation(self, depth, key, rest):
        node = self.fn.nodes[key]
        op = node.op
        k = op.kind
        if k == "close":
            for reg in op.args:
                cell = self.name(reg)[:-3]
                self.line(depth, f"{cell} = {{{cell}[1]}}")
            return
        if k == "lost":
            self.line(depth, "-- [unrecovered] " + one_line(op.detail))
            self.line(depth, f'error("unrecovered instruction {key[0]}:{key[1]}")')
            return
        if k == "idle":
            self.line(depth, "while true do end")
            return
        if self.method and k in ("call", "pack", "tail") and not op.detail and op.args[:2] == self.method[1]:
            following = set().union(*(self.fn.live[x] for x in node.edges.values()))
            spare = {x for x in self.method[1] if x in following and x not in op.out}
            if not spare and not set(self.method[1]) & set(op.args[2:]):
                _, _, obj, name = self.method
                self.method = None
                args = [self.read(x) for x in op.args[2:]]
                target = "(" + obj + ")" if obj.startswith('"') else obj
                self.finish_call(depth, op, target + ":" + name[1:-1] + "(" + ", ".join(args) + ")", rest)
                return
        args = [self.read(x) for x in op.args]
        inline = op.out and all(self.uses(x, op, rest) for x in op.out)
        if k == "closure":
            child = self.fn.children[key[:3]]
            captured, aliases = {}, []
            # Every value of this function may take a local, and so may every copy made here.
            crowded = len(self.defs) + len(self.params) + len(child.captures) > 120
            box = f"captured{child.number}"
            for (index, (how, slot)), text in zip(child.captures.items(), args, strict=True):
                if how == "value":
                    alias = f"{box}[{index}]" if crowded else f"{box}_{index}"
                    aliases.append(f"{alias} = {text}" if crowded else f"local {alias} = {text}")
                    text = alias
                elif how == "ref" and "r" + str(slot) in self.fn.boxed:
                    alias = f"{box}[{index}]" if crowded else f"{box}_{index}"
                    aliases.append(f"{alias} = {text[:-3]}" if crowded else f"local {alias} = {text[:-3]}")
                    text = alias + "[1]"
                captured["u" + str(index)] = text
            if crowded and aliases:
                aliases.insert(0, f"local {box} = {{}}")
            body = Body(self.emitter, child, captured)
            params = list(body.params)
            if child.vararg or child.failed:
                params.append("...")
            name = self.name(op.out[0])
            if aliases:
                self.line(depth, "do")
                depth += 1
                for text in aliases:
                    self.line(depth, text)
            self.line(depth, name + " = function(" + ", ".join(params) + ")")
            self.lines.extend(body.render(depth + 1))
            self.emitter.current = self.fn
            self.line(depth, "end")
            if aliases:
                self.line(depth - 1, "end")
            return
        if k == "table":
            self.assign(depth, op, "{}")
            return
        if k == "collect":
            self.assign(depth, op, "{" + ", ".join([f"n = {len(args)}", *args]) + "}")
            return
        if k == "array":
            if op.args[-1].startswith("*"):
                self.emitter.helpers.add("append")
                self.line(depth, "appendValues(" + ", ".join([args[0], op.detail] + args[1:]) + ")")
            else:
                for index, value in enumerate(args[1:], int(op.detail) + 1):
                    self.line(depth, f"{args[0]}[{index}] = {value}")
            return
        if k == "set":
            self.line(depth, access(*args[:2]) + " = " + args[2])
            return
        if k in ("global", "store"):
            if not IDENT.fullmatch(op.detail) or op.detail in KEYWORDS:
                raise ValueError("invalid global identifier")
            if k == "store":
                self.line(depth, op.detail + " = " + args[0])
                return
            rhs = access(op.detail, args[0]) if args else op.detail
        elif k == "expr":
            if inline and not op.detail:
                self.inline.update(zip(op.out, args, strict=True))
                return
            rhs = expression(args, op.detail)
            if inline:
                rhs = "(" + rhs + ")"
        elif k == "get":
            rhs = access(*args)
        elif k == "method":
            text = args[1][1:-1]
            if args[1].startswith('"') and IDENT.fullmatch(text) and text not in KEYWORDS and not self.pending(op):
                self.flush()
                self.method = (depth, op.out, args[0], args[1])
                return
            if re.fullmatch(r"[A-Za-z_]\w*", args[0]):
                self.assign(depth, op, access(*args) + ", " + args[0])
            else:
                owner = self.name(op.out[1])
                self.line(depth, owner + " = " + args[0])
                self.line(depth, self.name(op.out[0]) + " = " + access(owner, args[1]))
            return
        elif k == "bit":
            if not op.detail:
                raise ValueError("unresolved bit operation")
            rhs = self.emitter.bit + "." + op.detail + "(" + ", ".join(args) + ")"
        elif k == "uint32":
            self.emitter.helpers.add("uint32")
            rhs = "toUint32(" + args[0] + ")"
        elif k == "u32mul":
            self.emitter.helpers.add("uint32")
            self.emitter.helpers.add("multiply")
            rhs = "multiplyUint32(" + args[0] + ", " + args[1] + ")"
        elif k in ("call", "pack", "tail"):
            if op.detail:
                args = [args[0], op.detail + " .. " + args[1], "0"]
            self.finish_call(depth, op, call_target(args[0]) + "(" + ", ".join(args[1:]) + ")", rest)
            return
        elif k == "slice":
            self.emitter.helpers |= {"unpack", "pack"}
            rhs = f"packValues(unpackValues({args[0]}, {args[1]}, {args[0]}.n))"
        elif k == "return":
            self.line(depth, ("return " + ", ".join(args)).rstrip())
            return
        else:
            raise ValueError("unsupported operation " + k)
        if inline and len(op.out) == 1:
            self.inline[op.out[0]] = rhs
            return
        self.assign(depth, op, rhs)

    def pending(self, op):
        """True when an unwritten inline value reads a register this operation replaces."""
        return any(re.search(r"\b" + re.escape(self.names.get(x, "?")) + r"\b", text)
                   for x in op.out for text in self.inline.values())

    def finish_call(self, depth, op, rhs, rest):
        k = op.kind
        inline = op.out and all(self.uses(x, op, rest) for x in op.out)
        if k == "tail":
            self.line(depth, "return " + rhs)
            return
        if k == "pack" and not inline:
            self.emitter.helpers.add("pack")
            rhs = "packValues(" + rhs + ")"
        elif k == "pack":
            self.packed.add(op.out[0])
        elif inline:
            rhs = "(" + rhs + ")"
        if inline and len(op.out) == 1:
            self.inline[op.out[0]] = rhs
            return
        self.assign(depth, op, rhs)

    def sequence(self, seq, depth):
        for pos, item in enumerate(seq):
            kind, key, *blocks = item
            if kind == "jump":
                if blocks[0] == "continue" and self.emitter.bit != "bit32":
                    raise ValueError("continue needs Luau")
                self.line(depth, blocks[0])
                return
            node = self.fn.nodes[key]
            op = node.op
            if kind == "op":
                self.operation(depth, key, seq[pos + 1 : pos + 25])
                continue
            if kind == "loop":
                body = blocks[0]
                if body and body[-1][0] == "break" and sum(i[0] == "break" for i in body) == 1 and not jumps(body):
                    self.line(depth, "repeat")
                    self.sequence(body[:-1], depth + 1)
                    cond = self.fn.nodes[body[-1][1]].op
                    test = expression([self.read(a) for a in cond.args], cond.detail)
                    self.line(depth, "until " + (test if body[-1][2] else "not (" + test + ")"))
                elif body and body[0][0] == "break" and self.fn.nodes[key].op.kind == "test":
                    cond = self.fn.nodes[key].op
                    test = expression([self.read(a) for a in cond.args], cond.detail)
                    self.line(depth, "while " + ("not (" + test + ")" if body[0][2] else test) + " do")
                    self.sequence(body[1:], depth + 1)
                    self.line(depth, "end")
                else:
                    self.line(depth, "while true do")
                    self.sequence(body, depth + 1)
                    self.line(depth, "end")
                continue
            args = [self.read(x) for x in op.args]
            if kind == "for":
                numeric = op.kind == "for"
                if numeric and args[-1] == "1":
                    args.pop()
                outputs = [self.name(x) for x in op.out]
                if not outputs:
                    outputs = ["_"]  # decoding stopped before the loop's next pass; a gap marks where
                indices = [
                    f"index{depth + 1}" if numeric else f"item{depth + 1}_{k + 1}"
                    for k in range(len(outputs))
                ]
                self.line(
                    depth,
                    "for " + ", ".join(indices) + (" = " if numeric else " in ") + ", ".join(args) + " do",
                )
                self.line(depth + 1, ", ".join(outputs) + " = " + ", ".join(indices))
                self.sequence(blocks[0], depth + 1)
                self.line(depth, "end")
                continue
            test = expression(args, op.detail)
            if kind == "break":
                if not blocks[0]:
                    test = "not (" + test + ")"
                self.line(depth, "if " + test + " then break end")
            elif kind == "if":
                yes, no = blocks
                if not yes:
                    yes, no = no, yes
                    test = "not (" + test + ")"
                self.line(depth, "if " + test + " then")
                self.sequence(yes, depth + 1)
                if no:
                    self.line(depth, "else")
                    self.sequence(no, depth + 1)
                self.line(depth, "end")
        self.flush()


def one_line(text):
    return re.sub(r"[^ -~]+", " ", str(text))[:200].replace("]]", "] ]")


def jumps(body):
    """True when a break or continue inside nested branches belongs to this loop."""
    return any(
        item[0] == "jump" or (item[0] == "if" and any(jumps(x) or any(i[0] == "break" for i in x) for x in item[2:]))
        for item in body
    )


def dep_conflict(op, deps):
    return op.kind not in ("expr", "global", "table") or bool(set(op.out) & deps)
