"""D4 (2026-11-30): fix for AlVin's missed roots over quadratic fields (DISCREPANCIES #7, #10, #11).

quadraticinteger_alvinfractions.cpp (both branches: (1+sqrt d)/2 and sqrt d) bounds the
rational part x of the first coordinate x0 = x + y*w from below by
    iXMin = (iTemp % 2) ? iTemp / 2 + 1 : iTemp / 2;   // "ceil(iTemp / 2)"
C++ division truncates towards zero, so for odd iTemp < 0 this is ceil + 1: iTemp = -3 gives 0,
not -1. Every x0 with x = ceil(iTemp/2) < 0 is then skipped, e.g. x0 = -1 + w for the root
(w-1, w, 0) of <-w,1,1> over Z[(1+sqrt13)/2], and x0 = -1 + sqrt2 for (-1+sqrt2, 1+sqrt2, 0, 0)
of <-(7+5sqrt2),1,1,1>. Replaced by an exact ceiling. Applied on top of port_alvin.py.

Usage: python3 fix_alvin_x0.py <AlVin source dir>"""
import pathlib
import sys

f = pathlib.Path(sys.argv[1]) / "quadraticinteger_alvinfractions.cpp"
t = f.read_text()
old = "iXMin = (iTemp % 2) ? iTemp / 2 + 1 : iTemp / 2;"
assert t.count(old) == 2, "unexpected source"
f.write_text(t.replace(old, "iXMin = (iTemp >= 0) ? (iTemp + 1) / 2 : -((-iTemp) / 2); // exact ceil"))
print("fixed", f)
