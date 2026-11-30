#!/usr/bin/env bash
# D4: build AlVin with the x0 lower-bound fix (patches/fix_alvin_x0.py) into tools/src/AlVin-fix,
# next to the pinned build (tools/src/AlVin, used for all recorded AlVin data). Run build_alvin.sh first.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
SRC="$HERE/src"
rm -rf "$SRC/AlVin-fix"
rsync -a --exclude build --exclude .git "$SRC/AlVin/" "$SRC/AlVin-fix/"
git -C "$SRC/AlVin" diff --quiet -- quadraticinteger_alvinfractions.cpp  # port does not touch it
python3 "$HERE/patches/fix_alvin_x0.py" "$SRC/AlVin-fix"
CMAKE_ARGS=(-DCMAKE_BUILD_TYPE=Release -DCMAKE_DISABLE_FIND_PACKAGE_OpenMP=TRUE)
if [ "$(uname)" = Darwin ]; then
  LLVM=/opt/homebrew/opt/llvm/bin
  export CXX=$LLVM/clang++ CC=$LLVM/clang
  CMAKE_ARGS+=(-DCMAKE_CXX_FLAGS=-I/opt/homebrew/include -DCMAKE_EXE_LINKER_FLAGS=-L/opt/homebrew/lib)
fi
mkdir -p "$SRC/AlVin-fix/build/output"
(cd "$SRC/AlVin-fix/build" && cmake "${CMAKE_ARGS[@]}" .. >/dev/null && make -j2 >/dev/null)
echo "AlVin-fix @ $(cat "$HERE/AlVin.commit") + fix_alvin_x0"
