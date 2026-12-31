# Luraph 15.2 devirtualizer

By **Aditya (adi.codz)**

Reads a script protected with Luraph Obfuscator v15.2 (Roblox Luau or LuaJIT), records one run in a
fake Roblox environment, walks every path of every VM function, writes Lua source and runs that source
in the same environment to compare the two.

## Run

Python 3.9 or newer, nothing to install. Linux on x86-64 and arm64 and Windows are included.

    python3 deobf.py -o out script.lua            # one file
    python3 deobf.py -o out folder/               # every .lua in a folder

Termux, inside proot Ubuntu:

    proot-distro login ubuntu
    apt update && apt install -y python3 unzip
    unzip luraph-15.2-fixed-3.zip
    python3 luraph-15.2-fixed-3/deobf.py -o out script.lua

The script really runs inside the bundled Luau program, which has no file or network functions. Only
use it on scripts you are willing to run.

| Setting (environment) | Default | Use |
|---|---|---|
| `LURAPH152_WALK_SECONDS` | 600 | time for the path search; raise it on a slow phone |
| `LURAPH152_WALK_STEPS` | 3000000 | steps per function; raise it for very large scripts (needs 2 GB memory and more) |
| `LURAPH152_RUNNER` | bundled | another Luau host, see `runner/build.sh` |

## Output

`out/<script>/source.<state>.lua` and `report.json`.

| State | Meaning |
|---|---|
| verified | every reachable instruction was lifted; prints, returns, calls, property writes and final status match the original |
| unverified | everything was lifted, but the run showed nothing to compare, or the original ran out of time |
| partial | some code could not be recovered; each spot is an `error("unrecovered ...")` and is listed in the report |
| mismatch | everything was lifted, but the result behaves differently: do not rely on it |
| incomplete | stopped earlier; the report says where |

Line numbers inside error messages are ignored in the comparison. A script that never ends is compared
up to the point where the environment stops it.

A match is evidence about the code that ran in this environment, not proof of the author's source. The
report gives how much ran, and `inferred_values` counts keys taken from the recorded run or from calls
elsewhere in the script. Names and comments of the original are gone; the names here are made up.

Markers in the source: `[unrecovered]` a gap, `[state machine]` control flow without a clean loop or
branch shape, `[outside the VM]` a function that Luraph had left as ordinary Lua.

## Limits

- Keys computed from data that only exists online or in a real game stay gaps.
- Branches that lead into code decrypted with a wrong key (tamper traps) stay gaps.
- Files with several interpreters are traced together, whether or not they catch errors. An interpreter
  that cannot be read is left out; what only runs there is then missing and shows up as gaps.
- In a few files the script is compiled into the same function as Luraph's own start-up checks. Of these
  mostly the start-up part comes out: the output ends at a gap before the script itself begins.
- A setting that fuses many instructions into one keeps working values (a call base, a count, the
  list of extra arguments) in the interpreter between them. These are followed through each handler
  and from one handler to the next. A value set inside a branch, or made from anything but numbers and
  operands, still stays a gap, and so does a fused function made inside the interpreter itself.
- A file that only contains the unpacked interpreter holds no program to recover.

## Tests

    python3 -B -m unittest discover -s tests
    LURAPH152_SAMPLES=folder python3 -B -m unittest discover -s tests   # also reruns the public samples

`runner/build.sh` rebuilds the Luau host from source. Licences are in `assets/`.
