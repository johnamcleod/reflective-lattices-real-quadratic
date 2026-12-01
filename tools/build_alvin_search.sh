#!/usr/bin/env bash
# D4 experiment 2: AlVin-fast (x0 fix + static_cast) + search bounds in findVector
# (patches/alvin_search.py), built into tools/src/AlVin-search. Run build_alvin_fast.sh first.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
SRC="$HERE/src"
rm -rf "$SRC/AlVin-search"
rsync -a --exclude build --exclude .git "$SRC/AlVin-fast/" "$SRC/AlVin-search/"
python3 "$HERE/patches/alvin_search.py" "$SRC/AlVin-search"
CMAKE_ARGS=(-DCMAKE_BUILD_TYPE=Release -DCMAKE_DISABLE_FIND_PACKAGE_OpenMP=TRUE)
if [ "$(uname)" = Darwin ]; then
  LLVM=/opt/homebrew/opt/llvm/bin
  export CXX=$LLVM/clang++ CC=$LLVM/clang
  CMAKE_ARGS+=(-DCMAKE_CXX_FLAGS=-I/opt/homebrew/include -DCMAKE_EXE_LINKER_FLAGS=-L/opt/homebrew/lib)
fi
mkdir -p "$SRC/AlVin-search/build/output"
(cd "$SRC/AlVin-search/build" && cmake "${CMAKE_ARGS[@]}" .. >/dev/null && make -j2 >/dev/null)
echo "AlVin-search @ $(cat "$HERE/AlVin.commit") + fix_alvin_x0 + alvin_static_cast + alvin_search"
