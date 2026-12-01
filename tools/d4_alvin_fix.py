"""D4 acceptance: AlVin with the x0 lower-bound fix (tools/build_alvin_fix.sh,
patches/fix_alvin_x0.py) on every reflective step L_k = <-d,1,1> + <1>^k of the diagonal
fast path (data/d1_fast_{D}.jsonl, our chambers).

Per step: does the fixed AlVin end; are its roots genuine; is its polytope congruent to our
chamber (Coxeter graphs, tools/d1_eps_check.congruent); and, where the pinned AlVin ended
(data/d1_roots_{D}.jsonl), is the fixed output the same root set up to sign.
Acceptance: congruent everywhere it ends; identical wherever the pinned AlVin already agreed
with our chamber.

Output data/d4_alvin_fix_{D}.jsonl (restartable). Exact arithmetic.
Usage: caffeinate -i nice -n 19 tools/memcap.sh 4000 .venv/bin/python tools/d4_alvin_fix.py D [timeout]
"""
from __future__ import annotations

import json
import os
import pathlib
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
D = int(sys.argv[1])
TL = int(sys.argv[2]) if len(sys.argv) > 2 else 600
sys.argv = [sys.argv[0], str(D), f"--timeout={TL}"]
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT))
import d1_diagonal as DD  # noqa: E402
sys.argv = [sys.argv[0]]
import d1_eps_check as E  # noqa: E402
import alvin_crosscheck as AC  # noqa: E402
from zphi.ring import get_ring  # noqa: E402
from zphi.definite import is_root  # noqa: E402

VARIANT = os.environ.get("ALVIN_VARIANT", "fix")  # fix | fast | search (tools/build_alvin_<variant>.sh)
FIX = ROOT / f"tools/src/AlVin-{VARIANT}/build/alvin"
assert FIX.exists(), f"run tools/build_alvin_{VARIANT}.sh"
DD.ALVIN = FIX
AC.D = D
R = get_ring(D)


def gram(d, k):
    diag = [-R(*d)] + [R.one] * (2 + k)
    n = len(diag)
    return [[diag[i] if i == j else R.zero for j in range(n)] for i in range(n)]


def key(r):
    t = tuple(tuple(x.to_json()) for x in r)
    return min(t, tuple(tuple(-c for c in x) for x in t))


def load(path, ok):
    out = {}
    if path.exists():
        for line in open(path):
            r = json.loads(line)
            if ok(r):
                out[(tuple(r["d"]), r["k"])] = r
    return out


def main():
    ours = load(ROOT / f"data/d1_fast_{D}.jsonl", lambda r: r["status"] == "reflective")
    pinned = load(ROOT / f"data/d1_roots_{D}.jsonl", lambda r: r.get("ended"))
    path = ROOT / f"data/d4_alvin_{VARIANT}_{D}.jsonl"
    done = load(path, lambda r: True)
    for (d, k), o in sorted(ours.items(), key=lambda t: (t[0][1], t[0][0])):
        if (d, k) in done:
            continue
        G = gram(d, k)
        t0 = time.time()
        al = DD.run_alvin(d, k)
        rec = dict(D=D, d=list(d), k=k, ended=al["ended"], timed_out=al["timed_out"],
                   n_fixed=al["nroots"], n_ours=len(o["roots"]), secs=round(time.time() - t0, 1))
        p = pinned.get((d, k))
        rec["pinned_ended"] = p is not None
        if VARIANT != "fix":
            rec["root_lines"] = al["root_lines"]
        if al["ended"]:
            A = [[R(*AC.parse_entry(t)) for t in line] for line in al["root_lines"]]
            O = [[R(*x) for x in v] for v in o["roots"]]
            rec["genuine"] = all(is_root(G, r) for r in A)
            rec["congruent_ours"] = E.congruent(E.cmatrix(G, A), E.cmatrix(G, O))
            if p is not None:
                P = [[R(*x) for x in v] for v in p["roots"]]
                rec["n_pinned"] = len(P)
                rec["identical_to_pinned"] = {key(r) for r in A} == {key(r) for r in P}
                rec["pinned_congruent_ours"] = E.congruent(E.cmatrix(G, P), E.cmatrix(G, O))
        print(json.dumps(rec), flush=True)
        with open(path, "a") as f:
            f.write(json.dumps(rec) + "\n")


if __name__ == "__main__":
    main()
