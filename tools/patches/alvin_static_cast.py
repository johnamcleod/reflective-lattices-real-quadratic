"""D4 profiling experiment (2026-12-01): in quadraticinteger.cpp, replace dynamic_cast by
static_cast. A profile of the corrected AlVin on <-(3+5sqrt2),1,1> over Q(sqrt2) spends ~70% of
its time in dynamic_cast called from QuadraticInteger::multiplyBy / isDivisibleBy / set, inside
QuadraticInteger_AlVin::findVector. Every cast there is dereferenced at once (no null test), and
in the quadratic-field code every AlgebraicInteger is a QuadraticInteger, so static_cast is
equivalent there (a wrong type would already be undefined behaviour or bad_cast).

Usage: python3 alvin_static_cast.py <AlVin source dir>"""
import pathlib
import re
import sys

f = pathlib.Path(sys.argv[1]) / "quadraticinteger.cpp"
t = f.read_text()
n = len(re.findall(r"dynamic_cast<", t))
assert n == 21, f"unexpected source ({n} casts)"
f.write_text(t.replace("dynamic_cast<", "static_cast<"))
print("patched", n, "casts in", f)
