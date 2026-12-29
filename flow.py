# ts a file that came from discord.gg/tbjBPTRnp
"""Group observed activations by creation site and recover their control-flow graphs."""
import re
from collections import defaultdict, deque
from dataclasses import dataclass, field, replace

from ir import Op, literal


@dataclass
class Node:
    op: Op
    edges: dict = field(default_factory=dict)

    def link(self, outcome, target):
        if self.edges.setdefault(outcome, target) != target:
            raise ValueError(f"ambiguous successor for {self.op} at {target}")


NO_EXIT = ("no-exit",)


SHARED_LOOP = "ambiguous recovered loop owner"


def merge_contexts(proto):
    """Join contexts of one instruction that do the same and go on the same way forever.

    The search keeps contexts apart while their keys might matter later. Where they turn out not
    to, one copy of the code is enough. This never joins contexts that differ in any effect.
    """
    def silent(raw):
        return raw not in proto.broken and len(proto.edges[raw]) == 1 and all(
            op.kind in ("vm", "jump") or op.kind == "test" and raw in proto.constants
            for op in proto.steps[raw].ops
        )

    onward = {}

    def land(raw):
        """The next place that does something."""
        path = {}
        while raw in proto.steps and raw not in onward and silent(raw) and raw not in path:
            path[raw] = True
            raw = next(iter(proto.edges[raw].values()))
        end = onward.get(raw, raw)
        for passed in path:
            onward[passed] = end
        return end

    edges = {
        raw: {outcome: land(target) for outcome, target in proto.edges[raw].items()} for raw in proto.steps
    }
    names, group = {}, {}
    for raw, step in proto.steps.items():
        same = raw[:3], repr(step.ops), proto.constants.get(raw), proto.broken.get(raw)
        group[raw] = names.setdefault(same, len(names))
    while True:
        names, finer = {}, {}
        for raw in proto.steps:
            after = tuple(sorted(
                (str(outcome), group.get(target, -1 if target is None else target))
                for outcome, target in edges[raw].items()
            )) if raw not in proto.broken else ()
            finer[raw] = names.setdefault((group[raw], after), len(names))
        settled = len(names) == len(set(group.values()))
        group = finer
        if settled:
            break
    first = {}
    for raw in ([proto.entry] if proto.entry in group else []) + list(proto.steps):
        first.setdefault(group[raw], raw)
    kept = set(first.values())
    result = replace(proto, steps={}, edges={}, constants={}, broken={}, keys=proto.keys)
    for raw in proto.steps:
        if raw in kept:
            result.steps[raw] = proto.steps[raw]
            result.edges[raw] = {
                outcome: first[group[target]] if target in group else target
                for outcome, target in edges[raw].items()
            }
            for name in ("constants", "broken"):
                if raw in getattr(proto, name):
                    getattr(result, name)[raw] = getattr(proto, name)[raw]
    return result


def separate_loops(proto):
    """Give every loop its own copy of code that several loop headers jump into.

    An opaque branch often leads to two headers in front of one shared loop body. The copies
    only differ in which header they belong to.
    """
    back = defaultdict(set)
    for raw, edges in proto.edges.items():
        for target in edges.values():
            back[target].add(raw)
    iterates, work = set(), [raw for raw, step in proto.steps.items() if any(op.kind == "next" for op in step.ops)]
    while work:
        raw = work.pop()
        if raw not in iterates:
            iterates.add(raw)
            work.extend(back[raw])

    copies, order = {}, defaultdict(int)

    def copy(raw, stack):
        if raw is None or raw not in proto.steps:
            return raw
        stack = stack if raw in iterates else ()
        for part, op in enumerate(proto.steps[raw].ops):
            # Entering a loop again from inside means it was left without a trace.
            if op.kind in ("for", "generic") and (raw, part) in stack:
                stack = stack[:stack.index((raw, part))]
        if (raw, stack) not in copies:
            if len(copies) > 100000 or len(stack) > 64:
                raise ValueError("function too large to separate its loops")
            order[raw] += 1
            copies[raw, stack] = raw[:3] + ((raw[3], order[raw]),)
            pending.append((raw, stack))
        return copies[raw, stack]

    pending = []
    result = replace(proto, steps={}, edges={}, constants={}, broken={}, keys=proto.keys)
    result.entry = copy(proto.entry, ())
    while pending:
        raw, stack = pending.pop()
        key = copies[raw, stack]
        for part, op in enumerate(proto.steps[raw].ops):
            if op.kind in ("for", "generic"):
                stack += ((raw, part),)
            elif op.kind == "leave":
                stack = stack[:-1]
            elif op.kind == "next" and not stack:
                # Only a path that was never a real one gets here.
                result.broken[key] = "loop iteration reached without its loop"
        result.steps[key] = proto.steps[raw]
        if key in result.broken:
            result.edges[key] = {}
            continue
        result.edges[key] = {outcome: copy(target, stack) for outcome, target in proto.edges[raw].items()}
        for name in ("constants", "broken"):
            if raw in getattr(proto, name):
                getattr(result, name)[key] = getattr(proto, name)[raw]
    return result


def variables(args):
    return {a.lstrip("*") for a in args if isinstance(a, str) and re.fullmatch(r"\*?[ru]\d+", a)}


def error_prefixes(trace):
    messages = defaultdict(set)
    for value in trace.messages:
        m = re.match(r'(s:LPH:\d+: (?:\[string "Luraph"\]:\d+: )?)(.*)', value)
        if not m:
            continue
        messages[literal("s:" + m[2])].add(literal(m[1]))
    prefixes = {}
    for frame, pc, arg in trace.error_calls:
        matches = messages.get(arg)
        if matches and len(matches) == 1:
            prefixes[frame, pc] = next(iter(matches))
    return prefixes


class Function:
    native = None
    plain = False

    def __init__(self, number, captures):
        self.number = number
        self.captures = captures
        self.children = {}
        self.frames = []
        self.failed = None
        self.layout = self.tree = self.reason = None
        self.reset()

    def compact(self):
        def resolve(key):
            visited = set()
            while key is not None and self.nodes[key].op.kind == "skip":
                if key in visited:
                    idle = key[:2] + ("idle",)
                    self.nodes[idle] = Node(Op("idle"), {None: idle})
                    return idle
                visited.add(key)
                key = next(iter(self.nodes[key].edges.values()))
            return key

        self.start = resolve(self.start)
        for node in list(self.nodes.values()):
            node.edges = {k: resolve(v) for k, v in node.edges.items()}
        self.nodes = {k: n for k, n in self.nodes.items() if n.op.kind != "skip"}

    def reset(self):
        self.nodes, self.start, self.params, self.vararg = {}, None, (), None
        self.pinned, self.boxed, self.gaps = set(), set(), []

    def recover(self, proto, bits, prefixes):
        """Build the most readable form that keeps every edge.

        Structured source is tried first. A graph that has no clean loop or branch shape is
        written as an explicit state machine, so odd control flow costs readability, not code.
        """
        if self.failed or proto.invalid or proto.entry is None:
            self.failed = self.failed or proto.invalid or "function body was not decoded"
            return
        proto = merge_contexts(proto)
        attempts, reasons = [(proto, False), (proto, True)], []
        for source, contextual in attempts:
            self.recipe = (source, bits, prefixes, contextual)
            try:
                self.build(*self.recipe, False)
                self.tree = self.regions()
                self.layout = "structured"
                return
            except ValueError as exc:
                reasons.append(str(exc))
            if contextual and source is proto and SHARED_LOOP in reasons[-1]:
                try:
                    attempts.append((separate_loops(proto), True))
                except ValueError as exc:
                    reasons.append(str(exc))
        first = reasons[-1]
        for source, contextual in attempts:
            self.recipe = (source, bits, prefixes, contextual)
            try:
                self.build(*self.recipe, True)
                self.layout, self.tree, self.reason = "state-machine", None, first
                return
            except ValueError as exc:
                reasons.append(str(exc))
        self.failed = reasons[0] if len(set(reasons)) == 1 else "; ".join(dict.fromkeys(reasons))[:400]

    def build(self, proto, bits, prefixes, contextual, split):
        self.reset()

        def site(raw, part):
            return raw[:2] + (part, raw[2]) + ((raw[3],) if contextual else ())

        owners, visited = {}, set()
        work = [(proto.entry, ())]
        while work:
            raw, stack = work.pop()
            if raw is None or (raw, stack) in visited or raw not in proto.steps:
                continue
            visited.add((raw, stack))
            if len(visited) > 200000 or len(stack) > 64:
                raise ValueError("recovered loop layout exceeds limits")
            for part, op in enumerate(proto.steps[raw].ops):
                if op.kind in ("for", "generic"):
                    key = site(raw, part)
                    if key in stack and isinstance(raw[3], tuple):
                        stack = stack[:stack.index(key)]  # see separate_loops
                    elif key in stack:
                        raise ValueError(SHARED_LOOP + ": setup reentered before the loop ended")
                    stack += (key,)
                elif op.kind == "leave":
                    stack = stack[:-1]
                elif op.kind == "next":
                    if raw in proto.broken:
                        continue
                    if not stack:
                        raise ValueError(SHARED_LOOP + ": reached without a header")
                    if owners.setdefault(raw, stack[-1]) != stack[-1]:
                        raise ValueError(SHARED_LOOP)
            for target in proto.edges[raw].values():
                work.append((target, stack))
        reached = {raw for raw, _ in visited}
        captured = set()
        for raw in reached:
            for part, op in enumerate(proto.steps[raw].ops):
                if op.kind == "closure":
                    child = self.children.get(raw[:2] + (part,))
                    if child is None:
                        continue
                    captured |= {"r" + str(slot) for mode, slot in child.captures.values() if mode == "ref"}
        self.pinned |= captured
        points, stops = {}, set()

        def gap(key, reason, ends):
            self.gaps.append(dict(loop=key[0], pc=key[1], reason=reason[:300]))
            self.nodes[key] = Node(Op("lost", detail=reason[:300]))
            if ends:
                stops.add(key)
            return key

        for raw in reached:
            step, items = proto.steps[raw], []
            broken = proto.broken.get(raw)
            for part, op in enumerate(step.ops):
                key = site(raw, part)
                if op.kind in ("vm", "jump", "leave") or broken and op.kind in ("return", "tail"):
                    continue
                if op.kind == "unknown":
                    if key not in self.nodes:
                        gap(key, "unlifted VM instruction " + op.detail, False)
                    items.append(key)
                    continue
                if op.kind == "close":
                    op = replace(op, args=tuple(x for x in op.args if x in captured))
                    if not op.args:
                        continue
                if op.kind == "args":
                    params = op.out
                    if op.detail:
                        params, self.vararg = params[:-1], params[-1]
                    if self.params and self.params != params:
                        raise ValueError("inconsistent recovered formal parameters")
                    self.params = params
                    continue
                if op.kind == "test" and (broken or raw in proto.constants):
                    if not broken and set(proto.edges[raw]) != {proto.constants[raw]}:
                        raise ValueError("constant condition has conflicting edges")
                    continue
                if op.kind == "next":
                    if broken:
                        continue
                    if split:
                        op = replace(op, args=(owners[raw],))
                    else:
                        items.append(owners[raw])
                        continue
                if op.kind == "closure" and raw[:2] + (part,) not in self.children:
                    if key not in self.nodes:
                        gap(key, "creates a function that is not run by the interpreter this engine reads", False)
                    items.append(key)
                    continue
                if op.kind == "closure":
                    child = self.children[raw[:2] + (part,)]
                    op = replace(op, args=tuple(
                        ("u" if mode == "outer" else "r") + str(slot) for mode, slot in child.captures.values()
                    ))
                elif op.kind == "bit":
                    op = replace(op, detail=bits.get(op.detail, ""))
                    if not op.detail:
                        broken = broken or "unresolved bit operation"
                        break
                elif op.kind == "call" and step.pc in prefixes:
                    op = replace(op, detail=prefixes[step.pc])
                strange = {x for x in variables(op.args + op.out) if x[0] == "u" and int(x[1:]) not in self.captures}
                if strange:
                    broken = broken or "reads a captured variable that this function does not have"
                    break
                node = self.nodes.setdefault(key, Node(op))
                if node.op != op:
                    raise ValueError(f"conflicting recovered operations at {key[0]}:{key[1]}")
                items.append(key)
            if broken:
                key = raw[:2] + ("lost",) + raw[2:]
                items.append(key if key in self.nodes else gap(key, broken, True))
            points[raw] = items
        if not split:
            for raw, owner in owners.items():
                if raw not in points or raw in proto.broken:
                    continue
                op = next(op for op in proto.steps[raw].ops if op.kind == "next")
                header = self.nodes[owner]
                if header.op.out and header.op.out != op.out:
                    raise ValueError("inconsistent recovered iteration variables")
                header.op = replace(header.op, out=op.out)
        idle = []

        def resolve(raw):
            seen = set()
            while raw is not None:
                if raw not in points:
                    key = raw[:2] + ("lost",) + raw[2:]
                    return key if key in self.nodes else gap(key, "instruction was not decoded", True)
                if points[raw]:
                    return points[raw][0]
                if raw in seen:
                    # An empty endless loop is real guest behaviour: while true do end.
                    key = raw[:2] + ("idle",)
                    if key not in self.nodes:
                        self.nodes[key] = Node(Op("idle"), {None: key})
                        idle.append(key)
                    return key
                seen.add(raw)
                edges = proto.edges[raw]
                if len(edges) != 1:
                    raise ValueError("branch without recovered guest condition")
                raw = next(iter(edges.values()))
            return None

        self.start = resolve(proto.entry)
        if proto.keys:
            # Values the VM's private variables have before the first instruction.
            first = (0, 0, 0)
            self.nodes[first] = Node(Op("expr", tuple(proto.keys), tuple(map(literal, proto.keys.values()))))
            self.nodes[first].link(None, self.start)
            self.start = first
        for raw, items in points.items():
            if not items:
                continue
            for src, dest in zip(items, items[1:]):
                self.nodes[src].link(None, dest)
            last = items[-1]
            if last in stops:
                self.nodes[last].link(None, None)
                continue
            step = proto.steps[raw]
            if any(op.kind in ("for", "generic") for op in step.ops) and not split:
                continue
            for outcome, target in proto.edges[raw].items():
                if raw in proto.constants:
                    outcome = None
                self.nodes[last].link(outcome, resolve(target))
        for key, node in list(self.nodes.items()):
            branching = ("test", "next") if split else ("test", "for", "generic")
            if node.op.kind in branching and set(node.edges) != {True, False}:
                for outcome in {True, False} - set(node.edges):
                    side = key[:2] + (f"lost-{outcome}",) + key[3:]
                    if side not in self.nodes:
                        self.nodes[gap(side, "this side of the branch was not decoded", True)].link(None, None)
                    node.link(outcome, side)
            elif not node.edges:
                raise ValueError(f"missing recovered edges at {key[0]}:{key[1]}")
        if len(self.nodes) > 20000:
            raise ValueError("function too large for flow analysis")
        self.find_boxes()
        self.compact()
        self.eliminate()

    def find_boxes(self):
        """A captured register that is closed and captured again needs a fresh cell each time."""
        for key, node in self.nodes.items():
            if node.op.kind != "close":
                continue
            seen, work = set(), list(node.edges.values())
            while work:
                item = work.pop()
                if item is None or item in seen:
                    continue
                seen.add(item)
                op = self.nodes[item].op
                if op.kind == "closure":
                    self.boxed |= set(op.args) & set(node.op.args)
                work.extend(self.nodes[item].edges.values())
        for node in self.nodes.values():
            if node.op.kind == "close":
                kept = tuple(x for x in node.op.args if x in self.boxed)
                node.op = replace(node.op, args=kept) if kept else Op("skip")

    def eliminate(self):
        live = defaultdict(set)
        parents = defaultdict(set)
        for key, node in self.nodes.items():
            for dest in node.edges.values():
                parents[dest].add(key)

        def transfer(node):
            op = node.op
            after = set().union(*(live[end] for end in node.edges.values()))
            used = after | self.pinned
            if op.kind in ("expr", "table", "global", "bit", "uint32", "u32mul", "slice") and not any(
                out in used or out.startswith("u") for out in op.out
            ):
                return after, Op("skip")
            if op.kind in ("call", "pack"):
                count = max((i + 1 for i, x in enumerate(op.out) if x in used), default=0)
                op = replace(op, out=op.out[:count], kind=op.kind if count else "call")
            if op.kind == "expr" and len(op.out) > 1:
                keep = [(x, y) for x, y in zip(op.out, op.args) if x in used]
                op = replace(op, out=tuple(x for x, _ in keep), args=tuple(y for _, y in keep))
            return (after - set(op.out)) | variables(op.args), op

        queue = deque(reversed(self.nodes))
        pending = set(queue)
        while queue:
            key = queue.popleft()
            pending.discard(key)
            before, _ = transfer(self.nodes[key])
            if live[key] != before:
                live[key] = before
                for parent in parents[key] - pending:
                    queue.append(parent)
                    pending.add(parent)
        self.live = live
        for node in self.nodes.values():
            _, node.op = transfer(node)
        self.compact()

    def regions(self):
        """Recover loops and branches, or raise when the graph has no structured form.

        Items: ("op", key), ("if", key, yes, no), ("break", key, when) for a conditional break,
        ("jump", None, "break"/"continue"), ("loop", key, body), ("for", key, body).
        """
        parents, loops = defaultdict(set), defaultdict(set)
        active, visited = set(), set()
        stack = [(self.start, False)]
        while stack:
            key, done = stack.pop()
            if done:
                active.remove(key)
            elif key is not None and key not in visited:
                visited.add(key)
                active.add(key)
                stack.append((key, True))
                for dest in self.nodes[key].edges.values():
                    parents[dest].add(key)
                    if dest in active:
                        loops[dest].add(key)
                    else:
                        stack.append((dest, False))

        def reach(start, boundaries):
            distance = {start: 0}
            work = deque([start])
            while work:
                key = work.popleft()
                if key is None or key in boundaries:
                    continue
                for dest in self.nodes[key].edges.values():
                    if dest not in distance:
                        distance[dest] = distance[key] + 1
                        work.append(dest)
            return distance

        order = [key for key in self.nodes if key in visited]
        bit = {key: 1 << i for i, key in enumerate(order)}
        universe = (1 << len(order)) - 1

        def joins(dropped):
            """Nodes that every path passes, not counting paths that return or leave the loop."""
            post = dict.fromkeys(order, universe)
            pending = deque(reversed(order))
            queued = set(pending)
            while pending:
                key = pending.popleft()
                queued.discard(key)
                common = universe
                for dest in self.nodes[key].edges.values():
                    if dest is not None and dest not in dropped:
                        common &= post[dest]
                value = common | bit[key]
                if value != post[key]:
                    post[key] = value
                    for parent in parents[key]:
                        if parent not in queued:
                            pending.append(parent)
                            queued.add(parent)
            return post

        exits, tables = {}, {}
        plain = joins(())
        for head, members in loops.items():
            pending = [key for key in members if key != head]
            members.add(head)
            while pending:
                for src in parents[pending.pop()] - members:
                    members.add(src)
                    pending.append(src)
            if self.start in members and self.start != head:
                raise ValueError(f"non-structured loop at {head[0]}:{head[1]}")
            outside = {dest for key in members for dest in self.nodes[key].edges.values() if dest not in members}
            node = self.nodes[head]
            if node.op.kind in ("for", "generic"):
                exits[head] = node.edges[False]
            elif not outside:
                exits[head] = NO_EXIT
            elif len(outside) == 1:
                exits[head] = next(iter(outside))
            else:
                sizes = {dest: reach(dest, ()) if dest is not None else {} for dest in outside}
                common = universe
                for dest in outside - {None}:
                    common &= plain[dest]
                shared = [key for key in set.intersection(*map(set, sizes.values())) if key is not None and common & bit[key]]
                if shared:
                    exits[head] = min(shared, key=lambda key: (max(s[key] for s in sizes.values()), str(key)))
                else:
                    exits[head] = max(outside, key=lambda key: (len(sizes[key]), str(key)))

        emitted, walking = set(), set()
        emitted_count = 0

        def walk(key, stop=None, head=None, first=False):
            local = set()
            try:
                return walk_region(key, stop, head, first, local)
            finally:
                walking.difference_update(local)

        def walk_region(key, stop, head, first, local):
            nonlocal emitted_count
            sequence = []
            while key is not None and (key != stop or first):
                if head is not None and not first and key in (head, exits[head]):
                    sequence.append(("jump", None, "continue" if key == head else "break"))
                    return sequence
                if key in walking:
                    raise ValueError(f"cannot structure branch at {key[0]}:{key[1]}")
                if key in loops and not first:
                    leave = exits[key]
                    op = self.nodes[key].op
                    if op.kind in ("generic", "for"):
                        emitted.add(key)
                        sequence.append(("for", key, walk(self.nodes[key].edges[True], key, key)))
                    else:
                        sequence.append(("loop", key, walk(key, key, key, True)))
                    if leave == NO_EXIT:
                        return sequence
                    key = leave
                    continue
                first = False
                emitted.add(key)
                walking.add(key)
                local.add(key)
                emitted_count += 1
                if emitted_count > 3 * len(self.nodes) + 200:
                    raise ValueError("structured source would repeat too many blocks")
                node = self.nodes[key]
                if node.op.kind == "idle":
                    sequence.append(("op", key))
                    return sequence
                if node.op.kind in ("for", "generic"):
                    # Never iterates again: only possible when the body always leaves.
                    sequence.append(("for", key, walk(node.edges[True], key, None)))
                    key = node.edges[False]
                elif node.op.kind == "test":
                    yes, no = node.edges[True], node.edges[False]
                    leave = exits[head] if head is not None else NO_EXIT
                    if head is not None and leave in (yes, no) and leave != stop:
                        sequence.append(("break", key, yes == leave))
                        key = no if yes == leave else yes
                        continue
                    if head not in tables:
                        tables[head] = joins((head, leave)) if head is not None else plain
                    post = tables[head]
                    boundaries = {stop, head, leave}
                    a, b = reach(yes, boundaries), reach(no, boundaries)
                    if stop is not None and stop in a and stop in b:
                        common = (post.get(yes, 0) & post.get(no, 0)) if None not in (yes, no) else 0
                        shared = {k for k in a.keys() & b.keys() if k in bit and common & bit[k]} - {head, leave}
                        shared.add(stop)
                    elif None in (yes, no):
                        shared = set()
                    else:
                        common = post[yes] & post[no]
                        shared = {k for k in a.keys() & b.keys() if k in bit and common & bit[k]} - {head, leave}
                    if shared:
                        join = min(shared, key=lambda k: (max(a[k], b[k]), a[k] + b[k], str(k)))
                        sequence.append(("if", key, walk(yes, join, head), walk(no, join, head)))
                        key = join
                        continue
                    # No common continuation: one side leaves (return, break, continue).
                    ends_yes, ends_no = stop is None or stop not in a, stop is None or stop not in b
                    side = yes if ends_yes and (not ends_no or (len(a), str(yes)) <= (len(b), str(no))) else no
                    if side == yes:
                        sequence.append(("if", key, walk(yes, None, head), []))
                        key = no
                    else:
                        sequence.append(("if", key, [], walk(no, None, head)))
                        key = yes
                elif len(node.edges) == 1:
                    sequence.append(("op", key))
                    key = next(iter(node.edges.values()))
                else:
                    raise ValueError("unsupported control flow")
            return sequence

        try:
            result = walk(self.start)
        except RecursionError:
            raise ValueError("structured source is nested too deeply") from None
        if emitted != visited:
            raise ValueError("structured source would lose guest blocks")
        return result

    def structure(self):
        """Refresh the layout after an edit; never lose a function that no longer nests."""
        if self.failed or self.layout != "structured":
            return
        try:
            self.tree = self.regions()
        except ValueError as exc:
            captures = self.captures
            self.build(*self.recipe, True)
            self.layout, self.tree, self.reason = "state-machine", None, str(exc)
            self.captures = captures
            self.trim_captures()

    def simplify_private_calls(self):
        """Discard unused arguments and trailing results of non-escaping local functions."""
        if not self.children or self.failed or self.layout != "structured" or self.boxed:
            return
        aliases, escapes, calls = {}, set(), defaultdict(list)
        key = self.start
        seen = set()
        while key is not None:
            node = self.nodes[key]
            if len(node.edges) != 1 or key in seen:
                return
            seen.add(key)
            op = node.op
            refs = [aliases.get(arg.lstrip("*")) for arg in op.args]
            for out in op.out:
                aliases.pop(out, None)
            if op.kind == "closure":
                aliases[op.out[0]] = self.children[key[:3]]
            if op.kind == "expr" and not op.detail:
                for out, ref in zip(op.out, refs):
                    if ref:
                        aliases[out] = ref
                        if out in self.pinned or out.startswith("u"):
                            escapes.add(ref)
            else:
                if op.kind == "call" and refs[0] and not any(arg.startswith("*") for arg in op.args):
                    calls[refs[0]].append(node)
                    refs = refs[1:]
                escapes.update(refs)
            key = next(iter(node.edges.values()))
        for child, sites in calls.items():
            if child in escapes or child.failed or child.gaps or child.layout != "structured" or child.vararg or any(len(n.op.args) != len(child.params) + 1 for n in sites):
                continue
            width = max(len(n.op.out) for n in sites)
            for node in child.nodes.values():
                if node.op.kind == "return" and not any(x.startswith("*") for x in node.op.args):
                    node.op = replace(node.op, args=node.op.args[:width])
            child.eliminate()
            keep = [i for i, param in enumerate(child.params) if param in child.live[child.start] or param in child.pinned]
            child.params = tuple(child.params[i] for i in keep)
            for site in sites:
                site.op = replace(site.op, args=(site.op.args[0], *(site.op.args[i + 1] for i in keep)))
        self.eliminate()

    def trim_captures(self):
        if self.failed:
            return
        keep = set()
        nodes = defaultdict(list)
        for key, node in self.nodes.items():
            if node.op.kind == "closure":
                nodes[key[:3]].append(node)
        for site, child in self.children.items():
            if not child.failed and not child.native:
                used = set().union(*(variables(n.op.args + n.op.out) for n in child.nodes.values()))
                child.captures = {i: c for i, c in child.captures.items() if "u" + str(i) in used}
            args = tuple(("u" if mode == "outer" else "r") + str(slot) for mode, slot in child.captures.values())
            if nodes[site]:
                keep |= {"r" + str(slot) for mode, slot in child.captures.values() if mode == "ref"}
            for node in nodes[site]:
                node.op = replace(node.op, args=args)
        self.pinned, self.boxed = keep, self.boxed & keep
        for node in self.nodes.values():
            if node.op.kind == "close":
                args = tuple(x for x in node.op.args if x in self.boxed)
                node.op = replace(node.op, args=args) if args else Op("skip")
        self.eliminate()
        self.structure()


class NativeFunction(Function):
    """A function that never was VM code: its text is copied, not lifted."""

    def __init__(self, number, captures, native):
        super().__init__(number, captures)
        self.native, self.layout = native, "native"
        self.params = tuple(name for name in native.params if name != "...")
        self.vararg = "..." if "..." in native.params else None


class Program:
    def __init__(self, trace, recovery):
        self.recovery = recovery
        root = recovery.frames.get(1)
        if root is None:
            raise ValueError("missing root prototype")
        self.functions, self.missing = [], []

        def create(proto_id, captures, ancestors):
            if isinstance(proto_id, tuple):
                fn = NativeFunction(len(self.functions) + 1, dict(sorted(captures.items())),
                                    recovery.vm.natives[proto_id[1]])
                fn.prototype = "outside VM " + str(proto_id[1])
                self.functions.append(fn)
                return fn
            proto = recovery.prototypes[proto_id]
            fn = Function(len(self.functions) + 1, dict(sorted(captures.items())))
            fn.prototype = proto_id
            fn.frames = proto.frames
            self.functions.append(fn)
            if proto_id in ancestors or len(self.functions) > 4096:
                fn.failed = "cyclic or excessive prototype graph"
                return fn
            for raw, step in proto.steps.items():
                for part, op in enumerate(step.ops):
                    if op.kind != "closure":
                        continue
                    site = (step.loop, step.pc, part)
                    child = proto.children.get(raw)
                    if child is None:
                        self.missing.append(dict(function=fn.number, pc=step.pc))
                        continue
                    elif site not in fn.children:
                        fn.children[site] = create(child, proto.captures[raw], ancestors | {proto_id})
                    elif (fn.children[site].prototype, fn.children[site].captures) != (
                        "outside VM " + str(child[1]) if isinstance(child, tuple) else child, dict(sorted(proto.captures[raw].items()))
                    ):
                        fn.failed = "inconsistent contextual closure prototype"
            return fn

        self.given = {index: literal(value) for index, value in recovery.cells.items()}
        create(root, {index: ("given", index) for index in self.given}, frozenset())

    def build(self, trace):
        bits = dict(self.recovery.bits)
        observed_prefixes = error_prefixes(trace)
        for fn in self.functions:
            if fn.native:
                continue
            prefixes = {}
            for (frame, pc), text in observed_prefixes.items():
                if frame in fn.frames and prefixes.setdefault(pc, text) != text:
                    fn.failed = "inconsistent error decoration"
            fn.recover(self.recovery.prototypes[fn.prototype], bits, prefixes)
        for fn in reversed(self.functions):
            if fn.native:
                continue
            fn.trim_captures()
            fn.simplify_private_calls()
        for fn in self.functions:
            if not fn.native:
                fn.structure()

    def reachable(self):
        """Functions that still have a creation site in the output."""
        found, work = [], [self.functions[0]]
        while work:
            fn = work.pop()
            found.append(fn)
            if fn.failed:
                continue
            sites = {key[:3] for key, node in fn.nodes.items() if node.op.kind == "closure"}
            work.extend(child for site, child in fn.children.items() if site in sites)
        return found

    def metrics(self):
        used = self.reachable()
        return dict(
            functions=len(used),
            structured=sum(f.layout == "structured" for f in used if not f.failed),
            outside_vm=sum(f.layout == "native" for f in used if not f.failed),
            state_machines=sum(f.layout == "state-machine" for f in used if not f.failed),
            unrecovered=sum(bool(f.failed) for f in used),
            functions_with_gaps=sum(bool(f.gaps) for f in used if not f.failed),
            gaps=sum(len(f.gaps) for f in used if not f.failed),
            problems=[
                dict(function=f.number, prototype=f.prototype, unrecovered=f.failed) if f.failed
                else dict(function=f.number, prototype=f.prototype, gaps=f.gaps[:8])
                for f in used if f.failed or f.gaps
            ][:60],
        )
