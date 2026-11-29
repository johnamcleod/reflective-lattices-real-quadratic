"""D1 over Z[sqrt3], the series <-d, 1, 1> + <eps>^k (tools/d1_diagonal.py 3 --eps): checks of
every reflective record of data/d1_diag_3_eps.jsonl.

For each reflective (d, k):
  * AlVin is rerun and its roots extracted; each must be a genuine root of
    G = diag(-d, 1, 1, eps, ..., eps) ((r, r) totally positive, r primitive, 2 (r, e_j)/(r, r)
    integral);
  * our general implementation (zphi/vinbergn.py, v0 = e0) is run on the same G;
  * the two chambers are compared up to congruence: there must be a bijection of walls
    preserving c_ij = (r_i . r_j)^2 / ((r_i . r_i)(r_j . r_j)), which is unchanged when a
    root is scaled by a unit. (The diagonal fast path and the signed-permutation
    normalisation of d1_crosscheck.py assume all entries after -d equal 1, so neither
    applies here; and with v0 = e0 the two programs may start in different chambers of the
    stabiliser of e0, so root sets need not coincide even up to units.)

Records go to data/d1_eps_check_3.jsonl (restartable). Exact arithmetic throughout.

--pairs: for the forms d, d' = eps d (mod unit squares) in one rank-3 class, eps <-d', 1, 1> is
isometric to <-d, 1, 1>, so <-d, 1, 1> + <1>^k is similar to <-d', 1, 1> + <eps^-1>^k, i.e. to the
eps-series of d' (eps^-1 = eps * eps^-2). Compare, at every k where both are reflective, the
chamber of the <1>-series of d (data/d1_roots_3.jsonl) with the eps-series chamber of d'
(congruent expected), and the two series of each d with each other. -> data/d1_eps_pairs_3.json

Usage: caffeinate -i nice -n 19 tools/memcap.sh 4000 .venv/bin/python tools/d1_eps_check.py [time_limit]
       .venv/bin/python tools/d1_eps_check.py --pairs
"""
from __future__ import annotations

import json
import pathlib
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
PAIRS = "--pairs" in sys.argv
_a = [a for a in sys.argv[1:] if not a.startswith("--")]
TL = float(_a[0]) if _a else 3600
sys.argv = [sys.argv[0], "3", "--eps"]
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT))
import d1_diagonal as DD  # noqa: E402
import alvin_crosscheck as AC  # noqa: E402
from zphi.ring import get_ring  # noqa: E402
from zphi.linalg import bil  # noqa: E402
from zphi.definite import is_root  # noqa: E402
from zphi.vinbergn import vinberg_n  # noqa: E402

D = 3
AC.D = D
R = get_ring(D)
OUT = ROOT / "data/d1_eps_check_3.jsonl"


def gram(d, k):
    diag = [-R(*d), R.one, R.one] + [R(*DD.EPS)] * k
    n = len(diag)
    return [[diag[i] if i == j else R.zero for j in range(n)] for i in range(n)]


def cmatrix(G, roots):
    nn = [bil(G, r, r) for r in roots]
    return [[bil(G, a, b) * bil(G, a, b) / (nn[i] * nn[j]) for j, b in enumerate(roots)]
            for i, a in enumerate(roots)]


def congruent(A, B):
    """Is there a permutation p with A[i][j] == B[p i][p j]? Backtracking on rows."""
    n = len(A)
    if n != len(B):
        return False
    key = lambda M, i: sorted(repr(x.to_json()) for x in M[i])
    ka, kb = [key(A, i) for i in range(n)], [key(B, i) for i in range(n)]
    if sorted(map(tuple, ka)) != sorted(map(tuple, kb)):
        return False
    p, used = [None] * n, [False] * n

    def go(i):
        if i == n:
            return True
        for j in range(n):
            if not used[j] and ka[i] == kb[j] and all(A[i][t] == B[j][p[t]] for t in range(i)):
                p[i], used[j] = j, True
                if go(i + 1):
                    return True
                used[j] = False
        return False
    return go(0)


def gram1(d, k):
    n = 3 + k
    return [[(-R(*d) if i == j == 0 else (R.one if i == j else R.zero)) for j in range(n)]
            for i in range(n)]


def pairs():
    one = {(tuple(x["d"]), x["k"]): x for x in map(json.loads, open(ROOT / "data/d1_roots_3.jsonl"))}
    eps = {(tuple(x["d"]), x["k"]): x for x in map(json.loads, open(OUT))
           if x["status"] == "reflective" and x["genuine"] and x["congruent"]}
    els = lambda v: [[R(*x) for x in r] for r in v]
    C1 = lambda d, k: cmatrix(gram1(d, k), els(one[(d, k)]["roots"]))
    Ce = lambda d, k: cmatrix(gram(d, k), els(eps[(d, k)]["alvin_roots"]))
    by_class = {}
    for b in json.load(open(ROOT / "data/diagonal_3.json"))["b"]:
        if b["status"] == "reflective":
            by_class.setdefault(b["in_list"], []).append(tuple(b["d"]))
    out = dict(cross=[], own=[])
    for ds in by_class.values():
        for d in ds:
            for d2 in ds:
                if d2 == d:
                    continue
                for k in sorted({k for (x, k) in one if x == d and k >= 1}):
                    if (d2, k) in eps:
                        out["cross"].append(dict(one=list(d), eps=list(d2), k=k,
                                                 congruent=congruent(C1(d, k), Ce(d2, k))))
    for (d, k) in sorted(eps):
        if (d, k) in one:
            out["own"].append(dict(d=list(d), k=k, congruent=congruent(C1(d, k), Ce(d, k))))
    json.dump(out, open(ROOT / "data/d1_eps_pairs_3.json", "w"), indent=1)
    print(json.dumps(out))


def main():
    if PAIRS:
        return pairs()
    done = set()
    if OUT.exists():
        done = {(tuple(r["d"]), r["k"]) for r in map(json.loads, open(OUT))}
    recs = [json.loads(l) for l in open(ROOT / "data/d1_diag_3_eps.jsonl")]
    todo = sorted({(tuple(r["d"]), r["k"]) for r in recs
                   if not r.get("final") and r["status"] == "reflective"} - done,
                  key=lambda x: (x[1], x[0]))
    with open(OUT, "a") as f:
        for d, k in todo:
            G = gram(d, k)
            al = DD.run_alvin(d, k)
            A = [[R(*AC.parse_entry(t)) for t in line] for line in al["root_lines"]]
            rec = dict(D=D, d=list(d), k=k, summand=list(DD.EPS), alvin_ended=al["ended"],
                       n_alvin=len(A), genuine=all(is_root(G, r) for r in A),
                       alvin_roots=[[x.to_json() for x in r] for r in A],
                       alvin_norms=[bil(G, r, r).to_json() for r in A])
            t0 = time.time()
            res = vinberg_n(G, [R.one] + [R.zero] * (len(G) - 1), time_limit=TL)
            rec.update(status=res["status"], secs=round(time.time() - t0, 1),
                       reason=res.get("reason"))
            if res["status"] == "reflective":
                O = res["roots"]
                rec.update(n_ours=len(O), ours_roots=[[x.to_json() for x in r] for r in O],
                           congruent=congruent(cmatrix(G, A), cmatrix(G, O)))
            f.write(json.dumps(rec) + "\n")
            f.flush()
            print(json.dumps({x: rec.get(x) for x in ("d", "k", "n_alvin", "genuine", "status",
                                                      "n_ours", "congruent", "secs")}), flush=True)


if __name__ == "__main__":
    main()
