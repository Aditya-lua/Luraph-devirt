"""Regression tests. Run from the engine folder: python3 -B -m unittest discover -s tests

Each test guards a fault that real samples showed. LURAPH152_SAMPLES may name a folder with
protected files; every one listed in VERIFIED must then still verify.
"""
import os
import subprocess
import sys
import tempfile
import unittest
from collections import defaultdict
from pathlib import Path
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import deobf
import flow
import fused
import ir
import native
import runtime
from emit import Emitter
from ir import Op
from lift import lift
from recovery import Prototype
from vm import specialize

VERIFIED = ("0f12", "3eb6", "4258", "5569", "575b", "6e5a", "8d04", "af47", "af80", "bde0", "c15c", "d815", "ec57",
            "ee55", "f237", "fac8")


class FakeStep:
    def __init__(self, key, *ops):
        self.loop, self.pc, self.opcode = key[:3]
        self.ops = list(ops)


def program(steps, entry, captures=(), broken=None):
    """steps: {pc: (ops, {outcome: pc})}. Returns a finished function."""
    key = lambda pc: None if pc is None else (1, pc, 0, 1)
    proto = Prototype(
        steps={key(pc): FakeStep(key(pc), *ops) for pc, (ops, _) in steps.items()},
        edges=defaultdict(dict, {key(pc): {k: key(v) for k, v in edges.items()} for pc, (_, edges) in steps.items()}),
        entry=key(entry), broken={key(pc): why for pc, why in (broken or {}).items()},
    )
    fn = flow.Function(1, dict(captures))
    fn.prototype = 1
    fn.recover(proto, {}, {})
    if not fn.failed:
        fn.trim_captures()
    return fn


def written(fn):
    return Emitter("Roblox").recover(SimpleNamespace(functions=[fn], given={}))[0].decode()


def execute(source):
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "test.luau"
        path.write_text(source)
        done = subprocess.run([str(runtime.native_runner()), str(path)], capture_output=True, text=True, timeout=30)
    return done.returncode, done.stdout + done.stderr


class Lifting(unittest.TestCase):
    def test_unknown_write_is_never_dropped(self):
        with self.assertRaises(ValueError):
            lift("REG[@a]=mystery(REG[@b],7,x);y[3]=2;")

    def test_move_is_lifted(self):
        self.assertEqual(lift("REG[@a]=REG[@b];").kind, "expr")


class Writing(unittest.TestCase):
    def test_more_than_200_locals(self):
        steps = {i: ([Op("get", (f"r{i}",), ("_G", str(i)))], {None: i + 1}) for i in range(1, 251)}
        group = lambda low, high: tuple(f"r{i}" for i in range(low, high))
        steps[251] = ([Op("call", (), ("print", *group(1, 126)))], {None: 252})
        steps[252] = ([Op("return", (), group(126, 251))], {None: None})
        source = written(program(steps, 1))
        self.assertEqual(execute("local function f()\n" + source + "\nend\nprint(select('#', f()))"), (0, "\t".join(["nil"] * 125) + "\n125\n"))

    def test_gap_stops_instead_of_guessing(self):
        fn = program({1: ([Op("unknown", detail="REG[@a]=?")], {None: 2}), 2: ([Op("return")], {None: None})}, 1)
        self.assertEqual(len(fn.gaps), 1)
        self.assertIn('error("unrecovered instruction', written(fn))

    def test_missing_captured_variable_is_a_gap(self):
        fn = program({1: ([Op("expr", ("r1",), ("u75",))], {None: 2}),
                      2: ([Op("return", (), ("r1",))], {None: None})}, 1)
        self.assertFalse(fn.failed)
        self.assertEqual(len(fn.gaps), 1)

    def test_two_headers_with_one_loop_body(self):
        """An opaque branch chooses between two loop headers that share their body."""
        steps = {
            1: ([Op("expr", ("r1", "r2", "r3"), ("1", "4", "1"))], {None: 2}),
            2: ([Op("test", (), ("_G",))], {True: 3, False: 4}),
            3: ([Op("for", (), ("r1", "r2", "r3"))], {None: 6}),
            4: ([Op("for", (), ("r1", "r2", "r3"))], {None: 6}),
            5: ([Op("call", (), ("print", "r1"))], {None: 6}),
            6: ([Op("next", ("r1",))], {True: 5, False: 7}),
            7: ([Op("leave")], {None: 8}),
            8: ([Op("return")], {None: None}),
        }
        fn = program(steps, 1)
        self.assertFalse(fn.failed)
        self.assertEqual(execute(written(fn)), (0, "1\n2\n3\n4\n"))

    def test_statement_that_starts_with_a_bracket(self):
        steps = {
            1: ([Op("test", (), ("_G",))], {True: 2, False: 3}),
            2: ([Op("set", (), ('"x"', "1", "2"))], {None: 3}),
            3: ([Op("return")], {None: None}),
        }
        code, text = execute(written(program(steps, 1)))
        self.assertNotIn("parsing", text)


class OutsideTheVm(unittest.TestCase):
    CODE = ('[3]=function(M,U)return function(U,j)local a=U[1];local b=U[2];return function(x)'
            'local c=if x>1 then a[5][a[4]]else 0;if c>0 then a[5][a[4]]=c+b;end;return c;end;end;end,[4]=print')

    def test_copied_with_captured_variables(self):
        found = native.find(self.CODE)
        self.assertEqual(len(found), 1)
        body = "\n".join(native.render(found[0], {"u1": "up", "u2": "5"}))
        source = "local up = 3\nlocal function f(x)\n" + body + "\nend\nprint(f(2), up, f(0))"
        self.assertEqual(execute(source), (0, "3\t8\t0\n"))

    def test_vm_helper_is_refused(self):
        found = native.find("[3]=function(M)return function(U)return function()return M:x();end;end;end,")
        with self.assertRaises(ValueError):
            native.render(found[0], {})


class Checking(unittest.TestCase):
    RUN = dict(status="finished", returns=[], calls=["a"], effects=["x.y = 1"])

    def test_every_channel_counts(self):
        self.assertEqual(deobf.differences(self.RUN, dict(self.RUN)), [])
        for channel, value in dict(status="error", returns=[1], calls=["b"], effects=[]).items():
            self.assertEqual(len(deobf.differences(self.RUN, {**self.RUN, channel: value})), 1, channel)

    def test_line_numbers_in_errors_do_not_count(self):
        a = dict(self.RUN, status='script error: LPH:4156: Script:3: bad thing')
        b = dict(self.RUN, status='script error: Script:17621: bad thing')
        self.assertEqual(deobf.differences(a, b), [])
        self.assertEqual(len(deobf.differences(a, dict(b, status='script error: Script:1: other')) ), 1)

    def test_slow_original_is_compared_as_far_as_it_got(self):
        slow = dict(self.RUN, status=deobf.OUT_OF_TIME, returns=None, effects=["a", "b", "cut"])
        self.assertEqual(deobf.differences(slow, dict(self.RUN, effects=["a", "b", "c", "d"])), [])
        self.assertEqual(len(deobf.differences(slow, dict(self.RUN, effects=["a"]))), 1)

    def test_endless_scripts_are_compared_up_to_the_cut(self):
        a = dict(self.RUN, status="aborted: wait limit", effects=["wait"] * 100)
        self.assertEqual(deobf.differences(a, dict(a, effects=["wait"] * 95)), [])
        self.assertEqual(len(deobf.differences(a, dict(a, effects=["wait"] * 50))), 1)
        self.assertEqual(len(deobf.differences(a, dict(a, effects=["wait"] * 99 + ["x"]))), 1)

    def test_gaps_are_never_verified(self):
        report = dict(evidence=dict(level="moderate"))
        self.assertEqual(deobf.verdict(False, [], report)[0], "partial")
        self.assertEqual(deobf.verdict(True, ["x"], report)[0], "mismatch")
        self.assertEqual(deobf.verdict(True, ["x"], dict(report, comparison="part"))[0], "unverified")
        self.assertEqual(deobf.verdict(True, [], report)[0], "verified")
        self.assertEqual(deobf.verdict(True, [], dict(evidence=dict(level="none: x")))[0], "unverified")


class CombinedInstructions(unittest.TestCase):
    def test_pieces_are_split_when_each_is_known(self):
        text = "REG[@a]=REG[@b][@c];REG[@__num4]=REG[@d]+@e;PC=if REG[@f] then @g else @h;"
        self.assertEqual(len(ir.refine(text)), 3)

    def test_loop_state_is_never_dropped(self):
        text = "U={[7]=X,[9]=L,[8]=R,[5]=U,[6]=G};W=@v;L=REG[W+2]+0;G=REG[W+1]+0;X=REG[W]-L;PC=@x;"
        self.assertEqual(ir.refine(text), (text,))

    def test_scratch_value_read_later_is_not_cut_off(self):
        self.assertTrue(ir.carried("M=A[@b];", "REG[@a]=M[6][M[5]];"))
        self.assertTrue(ir.carried("M=@b;", "M=M+1;"))
        self.assertFalse(ir.carried("M=A[@b];", "M=A[@c];REG[@a]=M[6][M[5]];"))

    def test_values_from_elsewhere_stay_unknown(self):
        text = "r=u(REG[M](c(REG,5,6)));U(r,1,T,M,REG);"
        self.assertEqual(ir.refine(text), (text,))

    def test_extra_name_in_a_peeled_save(self):
        body = "local a,b,c=x,y;if I<5 then c=F;if I<2 then f(1);else f(2);end;F=c;else f(3);end;x,y=a,b;"
        self.assertIn("f(1);", specialize(body, "I", 1))
        self.assertNotIn("f(3)", specialize(body, "I", 1))


class OutsideTheVM(unittest.TestCase):
    def test_free_names_follow_scopes(self):
        uses = native.free_uses("if C then C();end;local C=C;for O in C do O();end;x={C=1,a=p.C,[O]=2};")
        self.assertEqual({name: len(at) for name, at in uses.items()}, {"C": 3, "O": 1, "x": 1, "p": 1})

    def test_until_still_sees_the_locals_of_its_block(self):
        self.assertNotIn("a", native.free_uses("repeat local a=f();until a;"))


class FusedHandlers(unittest.TestCase):
    STATE = ("M", "s", "T", "r")

    def test_working_value_from_an_earlier_piece_is_followed(self):
        # The call base and argument count are set in one piece and read in the next one.
        handler = "M,s=@a:1,@b:1;REG[@c]=REG[@d];r=u(REG[M](c(REG,M+1,M+s)));U(r,1,T,M,REG);"
        rewrite = fused.Rewrite(handler, self.STATE)
        self.assertEqual(rewrite.inputs, {"T"})
        self.assertEqual(rewrite.final, {"M": "@a:1", "s": "@b:1", "r": None})
        call = lift("r=u(REG[@a:1](c(REG,@a:1+1,@a:1+@b:1)));U(r,1,@__var_T,@a:1,REG);")
        self.assertEqual(call.kind, "call")
        self.assertIn("r=u(REG[@a:1](c(REG,@a:1+1,@a:1+@b:1)));U(r,1,@__var_T,@a:1,REG);", rewrite.text)

    def test_numbers_written_into_the_code_become_operands(self):
        rewrite = fused.Rewrite("M=4;REG[@__num5]=REG[@__num5]%5;REG[@a]=94826396;", self.STATE)
        self.assertEqual(rewrite.text, "REG[@__num5]=REG[@__num5]%@__num5;REG[@a]=@__num94826396;")
        self.assertEqual(rewrite.final, {"M": "4"})

    def test_a_local_hides_the_working_value(self):
        rewrite = fused.Rewrite("local s,T=c,y;REG[@a]=T;", self.STATE)
        self.assertEqual(rewrite.text, "local s,T=c,y;REG[@a]=T;")
        self.assertEqual(rewrite.inputs, set())

    def test_value_set_inside_a_block_is_unknown_after_it(self):
        rewrite = fused.Rewrite("M=1;if REG[@a] then M=f();end;REG[@b]=REG[M];", self.STATE)
        self.assertIn("REG[@b]=REG[M];", rewrite.text)
        self.assertIsNone(rewrite.final["M"])


class Samples(unittest.TestCase):
    def test_samples_still_verify(self):
        folder = os.environ.get("LURAPH152_SAMPLES")
        if not folder:
            self.skipTest("LURAPH152_SAMPLES is not set")
        files = [path for path in sorted(Path(folder).glob("*.lua")) if path.name[:4] in VERIFIED]
        self.assertEqual(len(files), len(VERIFIED))
        with tempfile.TemporaryDirectory() as output:
            script = Path(deobf.__file__).resolve()
            subprocess.run([sys.executable, "-B", str(script), "-o", output, *map(str, files)], capture_output=True)
            for path in files:
                with self.subTest(path.name):
                    self.assertTrue((Path(output) / path.name / "source.verified.lua").is_file())


if __name__ == "__main__":
    unittest.main()
