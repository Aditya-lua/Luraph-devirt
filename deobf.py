# ts a file that came from discord.gg/tbjBPTRnp
"""Command line for local LuaJIT / Roblox Luau reconstruction."""
import argparse
import json
import re
import sys
from pathlib import Path

from emit import Emitter
from fingerprint import identify
from flow import Program
from ir import Trace
from recovery import Recovery
from runtime import ExecutionError, SUPPORTED, observations, redact_error, run, worker
from unpack import digest, read_file, unpack
from vm import Interpreter

EXTENSIONS = {".lua", ".luau", ".txt"}


def make_directory(path):
    for i in range(10000):
        dest = path if not i else path.with_name(path.name + "-" + str(i))
        try:
            dest.mkdir(parents=True)
            return dest
        except FileExistsError:
            continue
    raise ValueError("too many existing results")


def input_issues(report):
    """Check version and runtime separately so one error cannot hide the other."""
    issues = {}
    version = report["version_marker"]
    target = report.get("target")
    if report.get("version_source") == "conflict":
        issues["conflicting-profile"] = report["detection_summary"] + "."
    elif version is None:
        # Many published scripts have their header removed. The container and every lifted
        # instruction are checked anyway, so this is worth a note and no refusal.
        report["version_note"] = 'The header has no "Luraph Obfuscator v15.2" marker, so the version is inferred.'
    elif version != "15.2":
        issues["unsupported-version"] = f"The header declares Luraph v{version}. This build expects v15.2."
    if target and target not in SUPPORTED:
        issues["unsupported-target"] = (
            f"Unsupported target: {target}. Supported runtimes: {', '.join(SUPPORTED)}."
        )
    return issues


def save_report(folder, report):
    (folder / "report.json").write_text(
        json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
    )
    return report, folder


def reject_input(folder, report, issues, stage):
    status = "skipped" if set(issues) == {"unsupported-target"} else "incomplete"
    report.update(
        status=status, failed_stage=stage, input_issues=issues, error=" ".join(issues.values())
    )
    return save_report(folder, report)


def diagnostics(folder, image, vm, trace, lines):
    if image:
        (folder / "data.bin").write_bytes(image.data)
        if image.loader:
            (folder / "loader.lua.txt").write_bytes(image.loader)
    if vm:
        try:
            (folder / "dispatch.txt").write_text(vm.listing(), encoding="utf-8")
        except ValueError as exc:
            (folder / "dispatch.txt").write_text(str(exc), encoding="utf-8")
    if lines:
        (folder / "trace.log").write_bytes(lines.data)
    if trace:
        with (folder / "operations.tsv").open("w", encoding="utf-8") as stream:
            stream.writelines(trace.listing())


# Error messages name the line that failed. Lines of the protected file have no counterpart.
POSITION = re.compile(r'(?:(?:LPH|Script|\[string \\?"Luraph\\?"\]):\d+: ?)+')


OUT_OF_TIME = "aborted: time budget exhausted"


def unplaced(value):
    if isinstance(value, str):
        return POSITION.sub("", value)
    if isinstance(value, (list, tuple)):
        return [unplaced(item) for item in value]
    return value


def differences(expected, actual):
    """First difference in every observed channel. An empty list means they agree."""
    found = []
    expected, actual = ({name: unplaced(value) for name, value in side.items()} for side in (expected, actual))
    if expected["status"] == OUT_OF_TIME:
        # The protected script is far slower, so the same time covers less of it. Compare what it did.
        expected, actual = dict(expected), dict(actual)
        actual.update(status=OUT_OF_TIME, returns=expected["returns"])
        for channel in ("calls", "effects"):
            seen = [x for x in expected[channel] if "[envlog] stopped" not in str(x)]
            if channel == "effects":
                seen = seen[:-1]  # the last one may be cut in the middle
            pair = seen, actual[channel][:len(seen)]
            if channel == "effects":
                # A result only gets a name in the record once it is used, perhaps after the cut.
                pair = [[re.sub(r"^local [\w#]+ = ", "", str(x)) for x in side] for side in pair]
            expected[channel], actual[channel] = pair
    elif expected["status"] == actual["status"] and actual["status"].startswith("aborted"):
        # Both were cut off in an endless loop, not at the same step: compare what both did.
        expected, actual = dict(expected), dict(actual)
        for channel in ("calls", "effects"):
            pair = [[x for x in side[channel] if "[envlog] stopped" not in str(x)] for side in (expected, actual)]
            size = min(map(len, pair))
            if size * 10 >= max(map(len, pair)) * 9:
                pair = [side[:size] for side in pair]
            expected[channel], actual[channel] = pair
    if expected["status"] != actual["status"]:
        found.append(dict(channel="status", expected=expected["status"][:300], actual=actual["status"][:300]))
    if expected["returns"] != actual["returns"]:
        found.append(dict(channel="returns", expected=str(expected["returns"])[:300], actual=str(actual["returns"])[:300]))
    for channel in ("calls", "effects"):
        a, b = expected[channel], actual[channel]
        if a != b:
            at = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
            found.append(dict(
                channel="prints" if channel == "calls" else channel, position=at + 1,
                expected_count=len(a), actual_count=len(b),
                expected=str(a[at] if at < len(a) else None)[:300],
                actual=str(b[at] if at < len(b) else None)[:300],
            ))
    return found


def evidence(original, recovery):
    """How much the comparison can say: what was observed and how much code ran."""
    total, ran = recovery["guest_instructions"], recovery["guest_instructions_executed"]
    observed = len(original["calls"]) + len(original["effects"]) + len(original["returns"] or ())
    coverage = ran / total if total else 1.0
    if coverage == 1.0:
        level = "every recovered instruction ran"
    elif not observed:
        level = "none: nothing observable happened"
    elif coverage < 0.25 or observed < 3:
        level = "weak"
    else:
        level = "moderate"
    return dict(
        prints=len(original["calls"]), returned_values=len(original["returns"] or ()),
        effects=len(original["effects"]), instructions=total, instructions_executed=ran,
        executed_share=round(coverage, 4), level=level,
    )


def verdict(complete, found, report):
    note = "The original source is unknown, so this describes behaviour in the supplied host model, not the author's code."
    if not complete:
        same = {None: "The output did not run to a comparable end.", True: "What ran still matched the original."}
        return "partial", (
            "Some functions or branches could not be recovered; they are marked in the output and in this report. "
            + same.get(None if found is None else not found, "What ran differs from the original.") + " " + note
        )
    if found and "comparison" in report:
        return "unverified", (
            "Every instruction was lifted, but the original ran out of time and the two records differ, which the "
            "cut alone can cause. Read the differences before relying on it. " + note
        )
    if found is None or found:
        return "mismatch", "Every instruction was lifted, but the output behaves differently. Do not rely on it. " + note
    if report["evidence"]["level"].startswith("none"):
        return "unverified", "Every instruction was lifted, but the run showed nothing to compare. " + note
    return "verified", (
        "Every reachable instruction was lifted, and prints, return values, host calls, property writes and the "
        "final status match the original" + (", " + report["comparison"] if "comparison" in report else "")
        + ". Code that did not run was lifted but not exercised. " + note
    )


def process(path, destination, static=False, details=False, auth=None, *, detect=False):
    if path.suffix.lower() not in EXTENSIONS:
        raise ValueError("expected .lua, .luau or .txt")
    raw = read_file(path)
    folder = make_directory(destination)
    report = dict(file=path.name, sha256=digest(raw), input_bytes=len(raw), cfg_complete=False)
    image = vm = trace = lines = code = None
    stage = "header"
    try:
        report.update(identify(raw))
        if detect:
            method = report["version_source"]
            report["status"] = {"unknown": "unrecognized", "conflict": "conflict"}.get(method, "detected")
            return save_report(folder, report)
        issues = input_issues(report)
        if issues:
            return reject_input(folder, report, issues, stage)
        stage = "unpack"
        image = unpack(raw)
        if image.target not in SUPPORTED:
            report.update(target=image.target, target_source=image.info.get("target_source", "inferred"))
            return reject_input(folder, report, input_issues(report), stage)
        report.update(image.info)
        stage = "inspect"
        vm = Interpreter(image.loader or image.source)
        report["dispatch_loops"] = len(vm.loops)
        if static:
            report["status"] = "static"
        else:
            stage = "trace-runtime"
            lines = run(image, "trace", auth=auth)
            traced = observations(lines)
            report.update(
                trace_bytes=len(lines.data), print_calls=len(traced["calls"]),
                return_count=None if traced["returns"] is None else len(traced["returns"]),
                run_status=traced["status"],
            )
            stage = "trace-read"
            trace = Trace(vm, lines)
            report.update(
                steps=trace.count, frames=len(trace.frames), unknown=trace.unknown,
                trace_definitions=len(trace.definitions),
            )
            stage = "original-runtime"
            original = observations(run(image, "original", auth=auth))
            report["trace_matches"] = not differences(original, traced)
            stage = "recovery"
            recovered = Recovery(vm, lines, trace)
            report["recovery"] = recovered.metrics()
            program = Program(trace, recovered)
            stage = "control-flow"
            program.build(trace)
            stage = "emit"
            code, emitted = Emitter(image.target).recover(program)
            report["output"] = dict(program.metrics(), **emitted)
            report["source_sha256"] = digest(code)
            complete = not (
                recovered.failures or recovered.unknown or recovered.loose or program.missing
                or report["output"]["unrecovered"] or report["output"]["gaps"]
            )
            report["cfg_complete"] = report["recovery"]["complete"] = complete
            stage = "validation-runtime"
            generated = found = None
            try:
                generated = observations(run(image, "plain", code, auth=auth))
                found = differences(original, generated)
            except ValueError as exc:
                report["generated_error"] = redact_error(str(exc), auth)[:800]
            report["source_matches"] = found == []
            if original["status"] == OUT_OF_TIME:
                report["comparison"] = "up to the point where the original ran out of time"
            report["evidence"] = evidence(original, report["recovery"])
            if found:
                report["differences"] = found
            report["status"], report["scope"] = verdict(complete, found, report)
            (folder / f"source.{report['status']}.lua").write_bytes(code)
    except Exception as exc:
        message = redact_error(str(exc) or type(exc).__name__, auth)[:800]
        report.update(status="incomplete", error=message, failed_stage=stage)
        if isinstance(exc, ExecutionError):
            report["execution_error"] = exc.diagnostics()
        if code:
            (folder / "candidate.lua.txt").write_bytes(code)
    if static or details or report["status"] == "incomplete":
        diagnostics(folder, image, vm, trace, lines)
    return save_report(folder, report)


def inputs(paths, output):
    seen = set()
    for root in paths:
        root = root.resolve()
        base = output or (root if root.is_dir() else root.parent) / "deobfuscated"
        if root.is_dir():
            files = sorted(
                f for f in root.rglob("*")
                if f.is_file() and f.suffix.lower() in EXTENSIONS
                and base not in f.parents and "deobfuscated" not in f.relative_to(root).parts
            )
        else:
            files = [root]
        for path in files:
            if path not in seen:
                seen.add(path)
                yield path, base / (path.relative_to(root) if root.is_dir() else path.name)


def main(argv):
    parser = argparse.ArgumentParser(description="Luraph 15.2 | LuaJIT / Roblox Luau. Default mode runs trusted local scripts.")
    parser.add_argument("files", nargs="+", type=Path, help="Lua files or folders")
    parser.add_argument("-o", "--output", type=Path, help="output directory (default: deobfuscated)")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--static", action="store_true", help="extract and inspect the VM without running Lua")
    mode.add_argument("--detect", action="store_true", help="identify marker and wrapper fingerprint only; never run Lua")
    parser.add_argument("--details", action="store_true", help="keep VM listing, operands, trace and decoded data")
    parser.add_argument("--auth", type=Path, help="JSON credentials file for an authorized protected script")
    args = parser.parse_args(argv)
    if args.detect and (args.auth or args.details):
        parser.error("--detect cannot be combined with --auth or --details")
    auth = json.loads(args.auth.read_text("utf-8-sig")) if args.auth else None
    if auth is not None and not (isinstance(auth, dict) and isinstance(auth.get("key"), str)):
        parser.error("--auth must contain a JSON object with a string key")
    results = dict.fromkeys(("verified", "unverified", "mismatch", "partial"), 0)
    skipped = failed = extracted = detected = 0
    for path, destination in inputs(args.files, args.output and args.output.resolve()):
        try:
            info, folder = process(path, destination, args.static, args.details, auth=auth, detect=args.detect)
            status = info["status"]
            if args.detect and status in ("detected", "unrecognized", "conflict"):
                detected += status == "detected"
                skipped += status == "unrecognized"
                failed += status == "conflict"
                print(
                    f"[{status}] {path.name} | {info['detection_summary']} | "
                    f"{info.get('target', 'unknown')} -> {folder / 'report.json'}"
                )
                continue
            if status == "skipped":
                skipped += 1
                print(f"[skip] {path.name} | {info['error']} -> {folder / 'report.json'}")
                continue
            if status in results:
                results[status] += 1
                output, proof = info["output"], info["evidence"]
                print(
                    f"[{status}] {path.name} | {output['functions']} functions, {output['unrecovered']} unrecovered, "
                    f"{output['gaps']} gaps | run "
                    f"{'matches' if info['source_matches'] else 'differs'} | ran {proof['instructions_executed']}/{proof['instructions']} instructions | "
                    f"evidence: {proof['level']} -> {folder / f'source.{status}.lua'}"
                )
            elif status == "static":
                extracted += 1
                print(f"[static] {path.name} -> {folder}")
            else:
                failed += 1
                print(f"[incomplete] {path.name} | {info['failed_stage']}: {info['error']} -> {folder / 'report.json'}")
        except (OSError, ValueError) as exc:
            failed += 1
            print(f"[error] {path.name} | {redact_error(str(exc), auth)}", file=sys.stderr)
    if args.detect:
        print(f"Detected: {detected} | Unrecognized: {skipped} | Failed: {failed}")
        return 1 if failed else (0 if detected else 2)
    print(
        " | ".join(f"{name.capitalize()}: {count}" for name, count in results.items())
        + f" | Static: {extracted} | Skipped: {skipped} | Failed: {failed}"
    )
    if failed or results["mismatch"]:
        return 1
    return 0 if sum(results.values()) + extracted else 2


if __name__ == "__main__":
    if sys.argv[1:2] == ["--worker"]:
        raise SystemExit(worker())
    if len(sys.argv) == 1 and getattr(sys, "frozen", False):
        print("Luraph 15.2 | LuaJIT / Roblox Luau")
        file = input("Trusted script or folder (drag here and press Enter): ").strip().strip('"')
        status = main([file]) if file else 2
        input("Press Enter to close.")
        raise SystemExit(status)
    raise SystemExit(main(sys.argv[1:]))
