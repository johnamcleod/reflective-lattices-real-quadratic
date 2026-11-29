"""Apply emit_sub.split_pnorms to an existing sub-form certificate on disk, without
regenerating it (the transformation is textual; theorem texts are unchanged).

Usage: tools/split_pnorms.py D CLS
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from tools.emit_sub import split_pnorms  # noqa: E402

D, ci = int(sys.argv[1]), int(sys.argv[2])
path = f"lean/ReflectZphi/Data/Cert{D}/C{ci:03d}.lean"
sub = path[:-5]
ns = f"ReflectZphi.Data.Cert{D}.C{ci:03d}"
out = {"": open(path).read()}
for f in os.listdir(sub):
    if f.endswith(".lean"):
        out[f[:-5]] = open(os.path.join(sub, f)).read()
new = split_pnorms(out, ns)
if new is out:
    sys.exit(f"class {ci}: Pnorms small enough, nothing to do")
os.remove(os.path.join(sub, "Pnorms.lean"))
for suf, text in new.items():
    open(path if not suf else os.path.join(sub, suf + ".lean"), "w").write(text)
print(f"class {ci}: Pnorms split into", sorted(k for k in new if k.startswith("Pnw")))
