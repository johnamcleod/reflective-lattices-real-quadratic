"""D2 over Z[sqrt2]: Guglielmetti (thesis 2017, 6.8.3.1) lists <-sqrt2, 3+sqrt2, 1, 1> as
reflective. Its determinant -(2+3sqrt2) is that of <-(2+3sqrt2), 1, 1, 1>, our L_1 for
d = 2+3sqrt2, whose step k = 1 is open (AlVin 600 s, fast path 1800 s / 400 roots).

Run our general implementation (zphi/vinbergn.py, v0 = e0) on both forms and record the
chambers; if both are reflective, compare them up to congruence. (Congruent chambers alone do
not prove the lattices isometric; that needs tools/d2_isometry.similarity, run separately.)
Output data/d2_gugl_sqrt2.json. Exact arithmetic.

Usage: caffeinate -i nice -n 19 tools/memcap.sh 4000 .venv/bin/python tools/d2_gugl_sqrt2.py [time_limit]
"""
from __future__ import annotations

import json
import pathlib
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
TL = float(sys.argv[1]) if len(sys.argv) > 1 else 3600
sys.argv = [sys.argv[0]]
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT))
import d1_eps_check as E  # noqa: E402
from zphi.ring import get_ring  # noqa: E402
from zphi.definite import is_root  # noqa: E402
from zphi.linalg import bil  # noqa: E402
from zphi.vinbergn import vinberg_n  # noqa: E402

R = get_ring(2)


def diag(entries):
    n = len(entries)
    return [[entries[i] if i == j else R.zero for j in range(n)] for i in range(n)]


FORMS = {"guglielmetti": [-R(0, 1), R(3, 1), R.one, R.one],
         "ours_d=2+3sqrt2": [-R(2, 3), R.one, R.one, R.one]}


def main():
    path = ROOT / "data/d2_gugl_sqrt2.json"
    out = json.load(open(path)) if path.exists() else {}  # resumable: finished forms kept
    ch = {}
    for name, entries in FORMS.items():
        G = diag(entries)
        if name in out:
            if out[name]["status"] == "reflective":
                ch[name] = E.cmatrix(G, [[R(*x) for x in v] for v in out[name]["roots"]])
            continue
        t0 = time.time()
        res = vinberg_n(G, [R.one, R.zero, R.zero, R.zero], time_limit=TL)
        rec = dict(entries=[x.to_json() for x in entries], status=res["status"],
                   reason=res.get("reason"), secs=round(time.time() - t0, 1))
        if res["status"] == "reflective":
            rts = res["roots"]
            rec.update(n_walls=len(rts), genuine=all(is_root(G, r) for r in rts),
                       roots=[[x.to_json() for x in r] for r in rts],
                       norms=[bil(G, r, r).to_json() for r in rts])
            ch[name] = E.cmatrix(G, rts)
        out[name] = rec
        print(name, {k: v for k, v in rec.items() if k not in ("roots", "norms")}, flush=True)
        json.dump(out, open(path, "w"), indent=1)
    if len(ch) == 2:
        out["congruent"] = E.congruent(*ch.values())
        print("congruent:", out["congruent"], flush=True)
    json.dump(out, open(path, "w"), indent=1)


if __name__ == "__main__":
    main()
