"""D2: explicit similarities between lattices whose chambers are congruent.

For two reflective lattices (G1, chamber roots r_i) and (G2, chamber roots s_j) whose
chambers are congruent (tools/d1_eps_check.congruent), look for a linear map M with
  M r_i = u_i s_{p(i)} (u_i units),   M^T G2 M = lam G1 (lam a totally positive unit),
and M, M^{-1} with entries in O. Then M is a similarity L1 -> L2 (an isometry if lam = 1).
The bijection p and the units are found by search; the result is checked exactly on the
whole matrix, so the search carries no weight.

Cases (D2 novelty check, ZZ[sqrt3], k = 1):
  * <-(-3+2 sqrt3), 1, 1, eps>  vs  <-sqrt3, 1, 1, 1> (Guglielmetti 2017, reflective n <= 3);
  * <-(-1+sqrt3), 1, 1, eps>   vs  <-(1+sqrt3), 1, 1, 1>  and  (1+sqrt3) vs (-1+sqrt3)
    (same class #3, expected from eps (-1+sqrt3) = (1+sqrt3) * unit^2 ... up to similarity).
Also the rank-3 identifications d' = u^2 d used in the paper are checked (e0 -> u e0).

Output: data/d2_isometries.json. Exact arithmetic throughout.
Usage: .venv/bin/python tools/d2_isometry.py
"""
from __future__ import annotations

import itertools
import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.argv = [sys.argv[0]]
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT))
import d1_eps_check as E  # noqa: E402
from zphi.ring import get_ring, unit_sqrt  # noqa: E402
from zphi.linalg import bil, inv, mat_mul, transpose, is_integral_mat, det  # noqa: E402


def perms(A, B):
    """All wall bijections p with A[i][j] == B[p i][p j] (generator)."""
    n = len(A)
    key = lambda M, i: sorted(repr(x.to_json()) for x in M[i])
    ka, kb = [key(A, i) for i in range(n)], [key(B, i) for i in range(n)]
    p, used = [None] * n, [False] * n

    def go(i):
        if i == n:
            yield list(p)
            return
        for j in range(n):
            if not used[j] and ka[i] == kb[j] and all(A[i][t] == B[j][p[t]] for t in range(i)):
                p[i], used[j] = j, True
                yield from go(i + 1)
                used[j] = False
    yield from go(0)


def basis_idx(R, roots, m):
    for idx in itertools.combinations(range(len(roots)), m):
        Mx = [[roots[i][r] for i in idx] for r in range(m)]
        if not det(Mx).is_zero():
            return list(idx)
    raise ValueError("roots do not span")


def similarity(R, G1, r, G2, s):
    """Search for M as above. Returns (M, lam, p) or None."""
    m = len(G1)
    A, B = E.cmatrix(G1, r), E.cmatrix(G2, s)
    idx = basis_idx(R, r, m)
    Rb = [[r[i][row] for i in idx] for row in range(m)]
    Rinv = inv(Rb)
    for p in perms(A, B):
        for lam in (R.one, R.eps):
            us = []
            for i in idx:
                w = bil(G1, r[i], r[i]) / (lam * bil(G2, s[p[i]], s[p[i]]))
                u = unit_sqrt(w) if w.is_integral() else None
                if u is None:
                    break
                us.append(u)
            else:
                for signs in itertools.product((1, -1), repeat=m):
                    Sb = [[s[p[i]][row] * us[t] * signs[t] for t, i in enumerate(idx)]
                          for row in range(m)]
                    M = mat_mul(Sb, Rinv)
                    if not is_integral_mat(M):
                        continue
                    if mat_mul(mat_mul(transpose(M), G2), M) != [[lam * x for x in row] for row in G1]:
                        continue
                    if not is_integral_mat(inv(M)):
                        continue
                    return M, lam, p
    return None


def main():
    R = get_ring(3)
    els = lambda v: [[R(*x) for x in rr] for rr in v]
    one = {(tuple(x["d"]), x["k"]): x for x in map(json.loads, open(ROOT / "data/d1_roots_3.jsonl"))}
    eps = {(tuple(x["d"]), x["k"]): x for x in map(json.loads, open(ROOT / "data/d1_eps_check_3.jsonl"))
           if x["status"] == "reflective"}
    lat = lambda kind, d: ((E.gram1(d, 1), els(one[(d, 1)]["roots"])) if kind == "one"
                           else (E.gram(d, 1), els(eps[(d, 1)]["alvin_roots"])))
    cases = [(("eps", (-3, 2)), ("one", (0, 1))),
             (("eps", (-1, 1)), ("one", (1, 1))),
             (("eps", (1, 1)), ("one", (-1, 1)))]
    out = []
    for a, b in cases:
        G1, r = lat(*a)
        G2, s = lat(*b)
        res = similarity(R, G1, r, G2, s)
        rec = dict(D=3, k=1, source=dict(series=a[0], d=list(a[1])), target=dict(series=b[0], d=list(b[1])),
                   found=res is not None)
        if res:
            M, lam, p = res
            rec.update(M=[[x.to_json() for x in row] for row in M], lam=lam.to_json(),
                       check="M, M^-1 integral; M^T G2 M = lam G1 (exact)")
        out.append(rec)
        print(a, b, "found" if res else "none", (res[1].to_json() if res else ""))
    # rank 3: d' = u^2 d, so e0 -> u e0 is an isometry <-d', 1, 1> -> <-d, 1, 1>
    r3 = []
    # (D, d as in a source, d as in our list): Guglielmetti's 3+2 Theta_3, 3+3 Theta_13,
    # 1+3 Theta_5 = phi^2 sqrt5; Bogachev's eps = (3+sqrt13)/2 = 1+omega; Bugaenko's phi;
    # phi^3 = 1+2phi; the thesis's 3+2sqrt5 = 1+4phi and -3+2sqrt5 = -5+4phi.
    for D, d, d2 in ((3, (3, 2), (-3, 2)), (13, (3, 3), (-6, 3)), (13, (1, 1), (-2, 1)),
                     (5, (0, 1), (-1, 1)), (5, (1, 2), (-1, 1)), (5, (1, 3), (-1, 2)),
                     (5, (1, 4), (-2, 3)), (5, (-5, 4), (-1, 3))):
        Rr = get_ring(D)
        q = Rr(*d) / Rr(*d2)
        u = unit_sqrt(q) if q.is_integral() else None
        r3.append(dict(D=D, d=list(d), d_list=list(d2), unit_square=u is not None,
                       u=(u.to_json() if u else None)))
        print(D, d, d2, "u^2 d" if u else "NOT a unit square", u.to_json() if u else "")
    json.dump(dict(rank4=out, rank3=r3), open(ROOT / "data/d2_isometries.json", "w"), indent=1)


if __name__ == "__main__":
    main()
