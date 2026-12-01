#!/usr/bin/env bash
# D4 profiling experiment: AlVin-fix (x0 fix) + static_cast in quadraticinteger.cpp
# (patches/alvin_static_cast.py), built into tools/src/AlVin-fast. Run build_alvin_fix.sh first.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
SRC="$HERE/src"
rm -rf "$SRC/AlVin-fast"
rsync -a --exclude build --exclude .git "$SRC/AlVin-fix/" "$SRC/AlVin-fast/"
python3 "$HERE/patches/alvin_static_cast.py" "$SRC/AlVin-fast"
CMAKE_ARGS=(-DCMAKE_BUILD_TYPE=Release -DCMAKE_DISABLE_FIND_PACKAGE_OpenMP=TRUE)
if [ "$(uname)" = Darwin ]; then
  LLVM=/opt/homebrew/opt/llvm/bin
  export CXX=$LLVM/clang++ CC=$LLVM/clang
  CMAKE_ARGS+=(-DCMAKE_CXX_FLAGS=-I/opt/homebrew/include -DCMAKE_EXE_LINKER_FLAGS=-L/opt/homebrew/lib)
fi
mkdir -p "$SRC/AlVin-fast/build/output"
(cd "$SRC/AlVin-fast/build" && cmake "${CMAKE_ARGS[@]}" .. >/dev/null && make -j2 >/dev/null)
echo "AlVin-fast @ $(cat "$HERE/AlVin.commit") + fix_alvin_x0 + alvin_static_cast"
