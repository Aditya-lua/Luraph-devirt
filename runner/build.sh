#!/bin/bash
# Builds the Lua runner this engine traces with: Luau (MIT) at one commit plus luau-739-envlog.patch.
#   build.sh                      for this machine, with its own compiler
#   build.sh aarch64|x86_64       static Linux binary, cross-built with zig (python3 -m pip install ziglang)
# LUAU_SOURCE may name an already patched checkout.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
commit=a62362a
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
if [ -n "${LUAU_SOURCE:-}" ]; then
    source=$LUAU_SOURCE
else
    source=$work/luau
    git clone --quiet https://github.com/luau-lang/luau "$source"
    git -C "$source" checkout --quiet "$commit"
    git -C "$source" apply "$here/luau-739-envlog.patch"
fi
arch=${1:-}
options=(-DCMAKE_BUILD_TYPE=Release -DLUAU_BUILD_TESTS=OFF)
if [ -n "$arch" ]; then
    printf '#!/bin/sh\nexec python3 -m ziglang cc -target %s-linux-musl "$@"\n' "$arch" > "$work/cc"
    printf '#!/bin/sh\nexec python3 -m ziglang c++ -target %s-linux-musl "$@"\n' "$arch" > "$work/c++"
    printf '#!/bin/sh\nexec python3 -m ziglang ar "$@"\n' > "$work/ar"
    printf '#!/bin/sh\nexec python3 -m ziglang ranlib "$@"\n' > "$work/ranlib"
    chmod +x "$work"/{cc,c++,ar,ranlib}
    options+=(-DCMAKE_SYSTEM_NAME=Linux "-DCMAKE_SYSTEM_PROCESSOR=$arch" "-DCMAKE_C_COMPILER=$work/cc"
              "-DCMAKE_CXX_COMPILER=$work/c++" "-DCMAKE_AR=$work/ar" "-DCMAKE_RANLIB=$work/ranlib"
              "-DCMAKE_EXE_LINKER_FLAGS=-static -s")
else
    arch=$(uname -m)
    case $arch in arm64) arch=aarch64 ;; amd64) arch=x86_64 ;; esac
fi
cmake -S "$source" -B "$work/build" "${options[@]}" > "$work/log" || { cat "$work/log"; exit 1; }
cmake --build "$work/build" --target Luau.Repl.CLI -j "$(nproc)" >> "$work/log" 2>&1 || { tail -40 "$work/log"; exit 1; }
target=$here/../assets/luau-envlog-linux-$arch
cp "$work/build/luau" "$target.new"
strip "$target.new" 2>/dev/null || true
chmod +x "$target.new"
mv "$target.new" "$target"  # a running copy keeps its own file
echo "$target"
