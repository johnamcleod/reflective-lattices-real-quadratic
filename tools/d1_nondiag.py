"""D1, non-diagonal classes: run the general rank-n Vinberg implementation (zphi/vinbergn.py)
on L_k = L ⊕ <1>^k for the rank-3 reflective classes L that are not isometric to a diagonal
<-d, 1, 1> (those are covered by tools/d1_diagonal.py, d1_fast.py, d1_crosscheck.py).

For each class (data/<ring>_rank3.json, in list order), k = 1, 2, ... while the step is
reflective. v0 = (v, 0, ..., 0), v a short vector of L that is timelike at the identity
embedding (smallest |Q(v)|, coordinates a + b w with |a|, |b| <= 2). A step that reaches the
time or root limit is recorded as "undetermined", never as non-reflective.

Output data/d1_nondiag_{D}.jsonl (restartable: (class, k) already present are skipped).

Usage: caffeinate -i nice -n 19 tools/memcap.sh 4000 .venv/bin/python tools/d1_nondiag.py [time_limit] [--D=5] [--kmax=K]
"""
from __future__ import annotations

import itertools
import json
import pathlib
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
from zphi.ring import get_ring  # noqa: E402
from zphi.vinbergn import vinberg_n, bil  # noqa: E402

RANK3 = {5: "zphi_rank3.json", 2: "zsqrt2_rank3.json", 3: "zsqrt3_rank3.json",
         13: "zsqrt13_rank3.json"}


def diagonal_labels(D):
    d = json.load(open(ROOT / f"data/diagonal_{D}.json"))
    return {r["in_list"] for r in d["b"] if r.get("in_list")}


def short_timelike(R, G):
    """A vector of L timelike at the identity embedding: for a coordinate plane {i, j} on
    which G is positive definite at id, the G-orthogonal complement
    v = det(M) e_k - adj(M) (G_ik, G_jk) (M = G restricted to the plane) has
    Q(v) = det(M) det(G) < 0. Falls back to a small box search."""
    for i, j, k in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
        a, b, c = G[i][i], G[i][j], G[j][j]
        dM = a * c - b * b
        if a.sign() > 0 and dM.sign() > 0:
            v = [R.zero] * 3
            v[k] = dM
            v[i] = -(c * G[i][k] - b * G[j][k])
            v[j] = -(-b * G[i][k] + a * G[j][k])
            assert bil(G, v, v).sign() < 0
            return v
    best = None
    vals = [R(a, b) for a in range(-2, 3) for b in range(-2, 3)]
    for v in itertools.product(vals, repeat=3):
        if all(x.is_zero() for x in v):
            continue
        q = bil(G, list(v), list(v))
        if q.sign() < 0 and (best is None or (best[0] - q).sign() < 0):
            best = (q, list(v))
    return best[1]


def enc(x):
    return [[e.a, e.b, e.n] if e.n != 1 else [e.a, e.b] for e in x]


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    opts = dict(a[2:].split("=") for a in sys.argv[1:] if a.startswith("--"))
    tl = float(args[0]) if args else 600.0
    D = int(opts.get("D", 5))
    kmax = int(opts.get("kmax", 8))
    R = get_ring(D)
    data = json.load(open(ROOT / "data" / RANK3[D]))
    diag = diagonal_labels(D)
    out = ROOT / f"data/d1_nondiag_{D}.jsonl"
    seen = {}
    if out.exists():
        for line in open(out):
            r = json.loads(line)
            seen[(r["cls"], r["k"])] = r["status"]
    for ci, c in enumerate(data["classes"]):
        labels = {c["representative"]} | {m["label"] for m in c.get("members", [])}
        if labels & diag:
            continue
        G3 = [[R(*e) for e in row] for row in c["gram"]]
        v = short_timelike(R, G3)
        for k in range(1, kmax + 1):
            st = seen.get((ci, k))
            if st is not None:
                if st != "reflective":
                    break
                continue
            n = 3 + k
            G = [[(G3[i][j] if i < 3 and j < 3 else (R.one if i == j else R.zero))
                  for j in range(n)] for i in range(n)]
            v0 = v + [R.zero] * k
            t0 = time.time()
            try:
                res = vinberg_n(G, v0, time_limit=tl)
                rec = dict(D=D, cls=ci, representative=c["representative"],
                           sides=c.get("sides"), k=k, v0=enc(v), status=res["status"],
                           reason=res.get("reason"), nroots=len(res["roots"]),
                           roots=[enc(r) for r in res["roots"]],
                           coxiter=res.get("coxiter"), secs=round(time.time() - t0, 1))
            except Exception as e:  # recorded, never read as a result
                rec = dict(D=D, cls=ci, representative=c["representative"], k=k,
                           status="error", reason=repr(e)[:300],
                           secs=round(time.time() - t0, 1))
            with open(out, "a") as f:
                f.write(json.dumps(rec) + "\n")
            print(ci, k, rec["status"], rec.get("nroots"), rec["secs"], flush=True)
            if rec["status"] != "reflective":
                break


if __name__ == "__main__":
    main()
