# ts a file that came from discord.gg/tbjBPTRnp
"""Local, bounded observation of trusted examples. Static mode never imports lupa."""
from contextlib import contextmanager
import io
import json
import os
import re
import secrets
import shutil
import sys
import tempfile
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

from execution import ExecutionError, LineFramer, ProcessSession, run_bounded
from unpack import read_file, unpack
from vm import Interpreter

HERE = Path(__file__).resolve().parent
ASSETS = HERE / "assets"
STEP_LIMIT = 5000000
MAX_LOG = 201326592
TRACE_SECONDS = 60
# The walk over every path follows the traced run; large scripts and phones need longer.
# WALK_STEPS bounds one function; the largest scripts can use more of both.
try:
    WALK_STEPS = max(10000, int(os.environ.get("LURAPH152_WALK_STEPS", "3000000")))
    WALK_SECONDS = max(30, int(os.environ.get("LURAPH152_WALK_SECONDS", "600")))
except ValueError:
    raise SystemExit("LURAPH152_WALK_SECONDS and LURAPH152_WALK_STEPS must be whole numbers")
OBSERVE_SECONDS = 9
JNKIE_USER_IDENTIFIER = "3b16595a94c2eb2b2f7937375c0b779aa2357cc2273d5533d83721296f3279e876cbc87ca4b50be9a5fb1c483b85e88ebca3f446ccc5c569e07502f85d2601f6"

MAX_LUAU_OUTPUT = MAX_LOG + 33554432
EVENTS = (
    b"CALL\t", b"RESULT\t", b"ENTER\t", b"STEP\t", b"READ\t", b"FUNCTION\t",
    b"CAPTURE\t", b"DEF\t", b"D\t", b"RFRAME\t", b"RCELL\t", b"RCHILD\t", b"RNATIVE\t", b"RCAPTURE\t", b"RKEY\t", b"RUSED\t",
    b"RENTRY\t", b"REDGE\t", b"RSTEP\t", b"RREAD\t", b"RREADPART\t", b"RBIT\t",
    b"STATUS\t", b"RFAIL\t", b"RDONE\t", b"RCOMPLETE\t", b"RCONST\t",
)
RECORD = (
    (HERE / "record.lua").read_text("utf-8")
    .replace("__STEP_LIMIT__", str(STEP_LIMIT))
    .replace("__BYTE_LIMIT__", str(MAX_LOG))
    + "\n" + (HERE / "recover.lua").read_text("utf-8").replace("__WALK_LIMIT__", str(WALK_STEPS))
)
SUPPORTED = ("Roblox", "LuaJIT")


def native_runner():
    """Pick the Luau host for this machine. LURAPH152_RUNNER overrides the choice."""
    chosen = os.environ.get("LURAPH152_RUNNER")
    if chosen:
        return Path(chosen).resolve()
    if os.name == "nt":
        return ASSETS / "luau-envlog.exe"
    import platform
    machine = platform.machine().lower()
    machine = {"amd64": "x86_64", "arm64": "aarch64"}.get(machine, machine)
    system = {"android": "linux"}.get(sys.platform, sys.platform)  # the Linux build is static
    path = ASSETS / f"luau-envlog-{system}-{machine}"
    if not path.is_file():
        raise ValueError(f"no Luau host for {system} {machine}: run runner/build.sh once to build {path.name}")
    if not os.access(path, os.X_OK):
        path.chmod(0o755)
    return path


def redact_error(message, auth):
    """Remove supplied credentials from error text before truncating or saving."""
    if isinstance(auth, dict):
        variants = set()
        for name in ("key", "hwid"):
            secret = auth.get(name)
            if not isinstance(secret, str) or not secret:
                continue
            variants.update((
                secret,
                urllib.parse.quote(secret, safe=""),
                urllib.parse.quote_plus(secret, safe=""),
            ))
        for secret in sorted(variants, key=len, reverse=True):
            message = message.replace(secret, "<redacted>")
    return message


@contextmanager
def scratch():
    root = os.environ.get("LURAPH152_WORKDIR")
    if not root:
        with tempfile.TemporaryDirectory(prefix="l152-") as folder:
            yield Path(folder)
        return
    folder = Path(root) / ("l152-" + secrets.token_hex(12))
    folder.mkdir()
    try:
        yield folder
    finally:
        shutil.rmtree(folder)


def long_string(text):
    for n in range(2, 64):
        sep = "=" * n
        if "]" + sep + "]" not in text:
            return "[" + sep + "[\n" + text + "]" + sep + "]"
    raise ValueError("long string delimiter collision")


def luau_script(source, modified=None, tracing=True, auth=None, serve=False, start=1, calls=1, quiet=0):
    template = (ASSETS / "model.luau").read_text("utf-8")
    template = template.replace("__GUEST152__", str(calls))
    template = template.replace("__TIME152__", str(TRACE_SECONDS if tracing else OBSERVE_SECONDS))
    plugin = (
        "local host=... local env=host.E local out=host.R.print local scalarExtra=host.R.constant152\n"
        "env.assert=host.R.assert local bridge=host.R.hostBridge\n"
        "local guestStart=host.R.guestStart152 env.__start152=guestStart\n"
        + RECORD.replace("__START_AT__", str(start)).replace("__QUIET__", str(quiet))
        + '\nhost.R.finishTrace152 = finishTrace\nhost.R.return152 = function(...) values("RESULT", ...) end\n'
    )
    if auth is not None and auth.get("key"):
        plugin += (
            "\nlocal __auth_key = " + long_string(str(auth["key"]))
            + '\nhost.R.rawset(host.E.getgenv(), "SCRIPT_KEY", __auth_key)\n'
        )
    text = source.decode("utf-8")
    if modified:
        original, changed = modified
        matches = list(re.finditer(r',([a-zA-Z_]+),"Luraph",nil\)', text))
        if len(matches) == 1:
            match = matches[0]
            text = text[:match.start()] + "," + long_string(changed.decode("utf-8")) + ',"Luraph",nil)' + text[match.end():]
        else:  # another way to call it: exchange the interpreter's code where it is loaded
            plugin += "host.CFG.loader152={" + long_string(original.decode("utf-8")) + "," + long_string(changed.decode("utf-8")) + "}\n"
    mark = secrets.token_hex(8)
    template = template.replace("__MARK152__", mark).replace('"__PLUGIN152__"', long_string(plugin))
    if serve:
        template = template.replace(
            "{time_budget = __TIME152__, max_events = 20000, max_block = 250000,",
            "{serve = true, junkie_http = true, time_budget = __TIME152__, max_events = 20000, max_block = 250000,",
        )
    if auth is not None:
        template = template.replace(
            'player_identity = {userId = 1, userName = "LocalPlayer", displayName = "LocalPlayer"}',
            'player_identity = {userId = 10825050617, userName = "Lunaret42", displayName = "Lunaret42"}, executor = "Rosemary", junkie_http = true, serve = true',
        )
    script = template.replace("[[\n__SOURCE152__]]", long_string(text))
    if script == template:
        raise ValueError("invalid Luau model")
    return script, mark


def _http_response(opener, request, url, body, auth):
    headers = dict(request.get("headers") or {})
    if url.startswith("https://api.jnkie.com/"):
        headers["User-Agent"] = "Potassium"
        headers["Potassium-Fingerprint"] = auth.get("hwid") or JNKIE_USER_IDENTIFIER
        headers["Potassium-User-Identifier"] = auth.get("hwid") or JNKIE_USER_IDENTIFIER
        headers["roblox-username"] = "Lunaret42"
        headers["roblox-user-id"] = "10825050617"
        if body and not any(name.lower() == "content-type" for name in headers):
            headers["Content-Type"] = "text/plain"
    status_message = ""
    try:
        req = urllib.request.Request(
            url, data=body or None, headers=headers,
            method=request.get("method", "GET").upper(),
        )
        with opener.open(req, timeout=8) as response:
            data = response.read(4194305)
            status = response.status
            status_message = str(response.reason or "")
            response_headers = dict(response.headers.items())
    except urllib.error.HTTPError as exc:
        data = exc.read(4194305)
        status = exc.code
        status_message = str(exc.reason or "")
        response_headers = dict(exc.headers.items()) if exc.headers else {}
    if len(data) > 4194304:
        raise ValueError("Junkie HTTP response exceeds 4 MiB")
    return {
        "id": request["id"],
        "status": int(status),
        "statusMessage": status_message,
        "headers": {str(k): str(v) for k, v in response_headers.items()},
        "bodyHex": data.hex(),
    }


def _lua_value(value):
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, (int, float)):
        return str(value)
    if value is None:
        return "nil"
    if isinstance(value, str):
        encoded = value.encode("utf-8", "surrogatepass")
        return '"' + "".join(
            "\\%03d" % byte if byte < 32 or byte >= 127 or byte in (34, 92) else chr(byte)
            for byte in encoded
        ) + '"'
    if isinstance(value, dict):
        return "{" + ",".join("[" + _lua_value(str(k)) + "]=" + _lua_value(v) for k, v in value.items()) + "}"
    raise ValueError("unsupported HTTP response value")


def _serve_luau(script, mark, folder, auth, budget):
    observe = folder / "observe.luau"
    observe.write_bytes(script.encode("utf-8"))
    bootstrap = folder / "serve-bootstrap.luau"
    bootstrap.write_text('__S = require("./observe")\n', encoding="utf-8")
    command = [str(native_runner()), str(bootstrap), "-i"]
    lines = []
    marker = b"\x00" + mark.encode()
    opener = urllib.request.build_opener()
    request_count = 0
    provider_denial = None
    framer = LineFramer(12582912)
    complete = False
    with ProcessSession(
        command, cwd=folder, timeout=min(budget + 20, 90),
        stdout_limit=MAX_LUAU_OUTPUT, interactive=True,
    ) as session:
        session.send(b'__S("", "", "start")\n')
        while (data := session.read()) is not None:
            for line in framer.feed(data):
                lines.append(line + b"\n")
                prefix = marker + b"JUNKIE-HTTP "
                if line.startswith(prefix):
                    request_count += 1
                    if request_count > 16:
                        raise ValueError("Junkie HTTP request limit reached")
                    frame = json.loads(bytes.fromhex(line[len(prefix):].strip().decode("ascii")))
                    if not isinstance(frame, dict) or type(frame.get("id")) is not int or not (0 < frame["id"] <= 2147483647):
                        raise ValueError("invalid HTTP frame id")
                    try:
                        body = bytes.fromhex(frame.get("bodyHex", ""))
                        response = session.call(_http_response, opener, frame, frame["url"], body, auth)
                        response_body = bytes.fromhex(response.get("bodyHex", ""))
                        denial = re.match(
                            rb"^\s*(?:PC-DENIED|LDR-DENIED)(?::([A-Z0-9_]+))?(?=\s|$)",
                            response_body[:4096], re.IGNORECASE,
                        )
                        if response.get("status") in (401, 403) and denial:
                            message = response_body[:4096].decode("utf-8", "replace").strip()
                            provider_denial = f"JNKIE precheck denied HTTP {response['status']}: {message}"
                    except ExecutionError:
                        raise
                    except Exception as exc:
                        response = {"id": frame["id"], "error": str(exc)[:1024]}
                    response_path = folder / ("http-response-" + str(frame["id"]) + ".luau")
                    response_path.write_text("return " + _lua_value(response) + "\n", encoding="latin1")
                    session.send(('__S(require("./' + response_path.stem + '"), "", "junkie-response")\n').encode())
                if line == marker + b"ENVLOG-END":
                    complete = True
                    break
            if complete:
                break
        if not complete:
            detail = session.stderr.decode("utf-8", "replace")[-900:]
            raise session.error("incomplete-output", "Luau report did not finish" + (": " + detail if detail else ""))
    if provider_denial:
        raise ValueError(provider_denial)
    return lines


def clean(text):
    return text.encode("ascii", "backslashreplace").replace(b"\t", b"\\t")[:60000]


def effects(body):
    """Host calls, property writes and connections made by the program, with stable names."""
    marker = b"-- guest start 152"
    start = next((i for i, line in enumerate(body) if line.strip() == marker), None)
    if start is None:
        return
    lines = [line.decode("utf-8", "replace") for line in body[start + 1:]]
    lines = [line for line in lines if line.strip() and not re.match(r"\s*--@", line)]
    # A service handle is named after its service; whether it was fetched before differs.
    service = re.compile(r'\s*(?:local (\w+) = )?game:GetService\("\w+"\)$')
    names, count = {}, {}
    for line in lines:
        found = re.match(r"\s*local (\w+) = ", line)
        fresh = [found[1]] if found and not service.match(line) else []
        for parameters in re.findall(r"\bfunction\(([\w, ]*)\)", line):
            fresh += [name for name in parameters.split(", ") if name]
        for name in fresh:
            if name not in names:
                base = name.rstrip("0123456789")
                count[base] = count.get(base, 0) + 1
                names[name] = f"{base}#{count[base]}"
    string = r'"(?:\\.|[^"\\])*"'
    for line in lines:
        if service.match(line):
            continue
        yield re.sub(string + r"|(?<![.:\w])[A-Za-z_]\w*", lambda m: names.get(m[0], m[0]), line)


def first_guest(source, modified):
    """Luraph's loader may run guest functions of its own first.

    Returns which function started by the loader is the script itself, which guest call that is, and,
    where the script is part of the loader's first function, the last call that went very deep.
    """
    script, _ = luau_script(source, modified, start=0)
    with scratch() as folder:
        path = folder / "probe.luau"
        path.write_bytes(script.encode("utf-8"))
        with (folder / "stdout").open("w+b") as stream:
            run_bounded([native_runner(), path], cwd=folder, output=stream, stdout_limit=MAX_LUAU_OUTPUT, timeout=TRACE_SECONDS + 5)
            stream.seek(0)
            found = [int(line.split(b"\t")[1]) for line in stream if line.startswith(b"START\t")]
            stream.seek(0)
            deep = [int(line.split(b"\t")[1]) for line in stream if line.startswith(b"DEEP\t")]
            if len(found) > 1:
                return len(found), found[-1], 0
            return 1, 1, deep[-1] if deep else 0


def luau(source, modified, tracing, auth=None, probe=None):
    start, calls, quiet = first_guest(*probe) if probe and auth is None else (1, 1, 0)
    script, mark = luau_script(source, modified, tracing, auth=auth, serve=auth is not None,
                               start=start, calls=1 if tracing else calls, quiet=quiet)
    marker = b"\x00" + mark.encode()
    budget = TRACE_SECONDS if tracing else OBSERVE_SECONDS
    with scratch() as folder:
        path = folder / "observe.luau"
        path.write_bytes(script.encode("utf-8"))
        if auth is not None:
            lines = _serve_luau(script, mark, folder, auth, budget)
        else:
            lines = None
        command = [native_runner(), path]
        with (folder / "stdout").open("w+b") as stream:
            if lines is not None:
                for line in lines:
                    stream.write(line)
            else:
                proc = run_bounded(
                    command, cwd=folder, output=stream,
                    stdout_limit=MAX_LUAU_OUTPUT, timeout=budget + (WALK_SECONDS if tracing else 5),
                )
                if proc.returncode:
                    raise ValueError("Luau: " + proc.stderr[:360].decode("utf-8", "replace"))
            stream.flush()
            if stream.tell() > MAX_LUAU_OUTPUT:
                raise ValueError(f"Luau output over {MAX_LUAU_OUTPUT >> 20} MiB")
            # Only what came after the script itself started counts.
            stream.seek(0)
            begin = 0
            for line in stream:
                if line.rstrip(b"\r\n") == b"RESET":
                    begin = stream.tell()
            stream.seek(begin)
            for line in stream:
                if line.rstrip(b"\r\n") == marker + b"ENVLOG-BEGIN":
                    break
                if line.startswith(EVENTS):
                    yield line.rstrip(b"\r\n")
            status = next((line.rstrip(b"\r\n") for line in stream if line.startswith(b"-- run status: ")), None)
            text = (status or b"missing run status").decode("utf-8", "replace").removeprefix("-- run status: ")
            if status is None or "anti-tamper" in text or "failed to compile" in text:
                raise ValueError("Luau incomplete: " + text[:360])
            body, ended = [], False
            for line in stream:
                line = line.rstrip(b"\r\n")
                if line == marker + b"ENVLOG-END":
                    ended = True
                    break
                body.append(line)
            if not ended:
                raise ValueError("truncated Luau report")
            # A program may end in an error or wait forever. That is an observation to
            # compare, not a reason to throw the trace away.
            yield b"STATUS\t" + clean(re.sub(r"\b\w+:\d+: ", "", text))
            for line in effects(body):
                yield b"EFFECT\t" + clean(line)


def execute(image, vm=None, plain=None, auth=None, tracing=True):
    if image.target not in SUPPORTED:
        raise ValueError("unsupported platform: " + image.target)
    source = image.source if plain is None else plain
    loader = image.loader if plain is None else None
    modified = probe = None
    if vm:
        code = vm.instrument() if tracing else vm.mark_start()
        if not (len(vm.parts) == 1 and vm.parts[0].wrapped):
            seen = code if tracing else vm.instrument()
            probe = (source, (loader, seen)) if loader else (seen, None)
        if loader:
            modified = (loader, code)
        else:
            source = code
    if image.target == "Roblox":
        if plain is not None:
            source = b"__start152();" + source
        yield from luau(source, modified, vm is not None and tracing, auth=auth, probe=probe)
        return
    from lupa.luajit21 import LuaRuntime
    memory = 134217728 + (MAX_LOG if vm else 0)
    runtime = LuaRuntime(encoding=None, register_eval=False, register_builtins=False, max_memory=memory)
    host = (HERE / "host.lua").read_text("utf-8").replace("-- OBSERVE", RECORD.replace("__START_AT__", "1").replace("__QUIET__", "0"))
    log = runtime.execute(host.encode(), source, loader, modified and modified[1])
    expected = f"LOADER\t{len(loader)}".encode() if loader else None
    for i in range(1, len(log) + 1):
        block = log[i]
        if block == expected:
            expected = None
        yield from block.splitlines()
    if expected is not None:
        raise ValueError("runtime and decoded loaders differ")


class EventLog:
    """Keep one bounded byte buffer instead of millions of Python strings."""

    def __init__(self, path):
        with path.open("rb") as stream:
            self.data = stream.read(MAX_LOG + 1)
        if not (0 < len(self.data) <= MAX_LOG):
            raise ValueError(f"empty event log or log over {MAX_LOG >> 20} MiB")
        if not self.data.endswith(b"\n"):
            raise ValueError("truncated event log: missing final newline")
        if not self.data.isascii():
            raise ValueError("event log contains non-ASCII data")

    def __iter__(self):
        for line in io.BytesIO(self.data):
            yield line.rstrip(b"\r\n").decode("ascii")


def observations(lines):
    calls, returns, effect, status = [], [], [], None
    for line in lines:
        if line.startswith("STATUS\t"):
            status = line[7:]
            continue
        if line.startswith("EFFECT\t"):
            effect.append(line[7:])
            continue
        if not line.startswith(("CALL\t", "RESULT\t")):
            continue
        parts = line.split("\t")
        if len(parts) < 2 or not parts[1].isascii() or not parts[1].isdigit():
            raise ValueError("malformed scalar observation count")
        tag, count, *args = parts
        if str(len(args)) != count:
            raise ValueError("incomplete scalar observation")
        # Object numbers depend on what the VM touched first, not on the program.
        args = [re.sub(r"^(\w+)#\d+$", r"\1", x) for x in args]
        (calls if tag == "CALL" else returns).append(args)
    if len(returns) > 1 or (not returns and status in (None, "finished")):
        raise ValueError("no completed execution")
    return dict(calls=calls, returns=returns[0] if returns else None, effects=effect, status=status or "finished")


def worker():
    auth = None
    try:
        image = unpack(read_file(Path("input.bin")))
        mode = sys.argv[-1]
        auth_path = Path("auth.json")
        if auth_path.exists():
            auth = json.loads(auth_path.read_text("utf-8"))
        if mode == "trace":
            lines = execute(image, vm=Interpreter(image.loader or image.source), auth=auth)
        elif mode == "plain":
            lines = execute(image, plain=read_file(Path("plain.bin")), auth=auth)
        elif mode == "original":
            lines = execute(image, vm=Interpreter(image.loader or image.source), auth=auth, tracing=False)
        else:
            raise ValueError("unknown mode")
        with Path("events.log").open("wb") as stream:
            size = 0
            for line in lines:
                size += len(line) + 1
                if size > MAX_LOG:
                    raise ValueError(f"event log over {MAX_LOG >> 20} MiB")
                stream.write(line + b"\n")
    except Exception as exc:
        message = redact_error(str(exc), auth)
        error = dict(message=message[:600])
        if isinstance(exc, ExecutionError):
            error["execution"] = exc.diagnostics()
        print(json.dumps(error), file=sys.stderr)
        return 1
    return 0


def run(image, mode, plain=None, auth=None):
    if mode not in ("trace", "plain", "original"):
        raise ValueError("unknown execution mode: " + str(mode))
    if mode == "plain" and plain is None:
        raise ValueError("plain execution requires source bytes")
    cmd = [sys.executable]
    if not getattr(sys, "frozen", False):
        cmd += ["-B", "-X", "utf8", str(HERE / "deobf.py")]
    cmd += ["--worker", mode]
    with scratch() as folder:
        (folder / "input.bin").write_bytes(image.source)
        if plain is not None:
            (folder / "plain.bin").write_bytes(plain)
        if auth is not None:
            (folder / "auth.json").write_text(json.dumps(auth), encoding="utf-8")
        timeout = (TRACE_SECONDS + 75 if auth is not None else TRACE_SECONDS + WALK_SECONDS + 10) if mode == "trace" else 2 * TRACE_SECONDS
        proc = run_bounded(cmd, cwd=folder, timeout=timeout, stdout_limit=1048576)
        if proc.returncode:
            msg = proc.stderr.decode("utf-8", "replace").strip()
            try:
                error = json.loads(msg.splitlines()[-1]) if msg else None
            except (ValueError, TypeError):
                error = None
            if isinstance(error, dict):
                msg = str(error.get("message", msg))
                info = error.get("execution")
                if isinstance(info, dict):
                    try:
                        failure = ExecutionError.from_diagnostics(
                            f"{mode} failed: {redact_error(msg, auth)[:600]}", info
                        )
                    except ValueError:
                        failure = None
                    if failure is not None:
                        raise failure
            raise ValueError(f"{mode} failed ({proc.returncode}): {redact_error(msg, auth)[-700:]}")
        return EventLog(folder / "events.log")
