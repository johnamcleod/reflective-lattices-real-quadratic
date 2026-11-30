"""D2: the chamber of L_2 for d = sqrt2 (8 walls, compact, dimension 4) against Burcroff's list
of compact Coxeter 4-polytopes with 8 facets (arXiv:2201.03437v2, App. A).

1. Combinatorial type: the missing faces (minimal sets of facets whose Gram submatrix is not
   positive definite, or of size 5), in lexicographically least form over relabellings; to be
   compared with Burcroff's Table in App. A (type G13: 01, 02, 034, 15, 26, 347, 567).
2. The Coxeter diagram is matched with the transcribed drawing in tools/d2_novelty.BURCROFF.
3. Drawings omit dashed weights; Burcroff (Sec. 4) determines them by the rank condition
   (rank of the Gram matrix = d + 1). Here: for each dashed pair, every 6x6 principal minor in
   which it is the only dashed entry is a polynomial of degree <= 2 in that entry; one root
   is our value, and the other must be inadmissible (an acute-angled polytope has
   non-positive off-diagonal Gram entries). Then her polytope has our Gram matrix.
Exact arithmetic over Q(sqrt2). Output data/d2_burcroff_check.json.

Usage: .venv/bin/python tools/d2_burcroff_check.py
"""
from __future__ import annotations

import itertools
import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
from zphi.ring import get_ring  # noqa: E402
from zphi.linalg import bil, det  # noqa: E402

R = get_ring(2)


def main():
    rec = [r for r in map(json.loads, open(ROOT / "data/d1_fast_2.jsonl"))
           if r["d"] == [0, 1] and r["k"] == 2 and r["status"] == "reflective"][-1]
    diag = [-R(0, 1)] + [R.one] * 4
    G = [[diag[i] if i == j else R.zero for j in range(5)] for i in range(5)]
    rts = [[R(*x) for x in v] for v in rec["roots"]]
    n = len(rts)
    assert n == 8
    B = [[bil(G, a, b) for b in rts] for a in rts]

    def posdef(S):
        return all(det([[B[i][j] for j in S[:m]] for i in S[:m]]).sign() > 0
                   for m in range(1, len(S) + 1))

    face = {S: posdef(list(S)) for m in range(1, 5) for S in itertools.combinations(range(n), m)}
    nonface = lambda S: len(S) >= 5 or not face[S]  # noqa: E731
    mf = [S for m in range(2, 6) for S in itertools.combinations(range(n), m)
          if nonface(S) and all(not nonface(T) for T in itertools.combinations(S, m - 1))]
    canon = min(sorted("".join(map(str, sorted(p[i] for i in S))) for S in mf)
                for p in itertools.permutations(range(n)))

    dashed = [(i, j) for i in range(n) for j in range(i + 1, n)
              if (B[i][j] * B[i][j] - B[i][i] * B[j][j]).sign() > 0]
    checks = []
    for e in dashed:
        x0 = B[e[0]][e[1]]
        for S in itertools.combinations(range(n), 6):
            if not set(e) <= set(S) or any(set(f) <= set(S) for f in dashed if f != e):
                continue

            def dx(t):
                M = [[B[i][j] for j in S] for i in S]
                a, b = S.index(e[0]), S.index(e[1])
                M[a][b] = M[b][a] = t
                return det(M)
            g, d1, dm = dx(R.zero), dx(R.one), dx(-R.one)
            a, b = (d1 + dm) / R(2, 0) - g, (d1 - dm) / R(2, 0)
            assert (a * x0 * x0 + b * x0 + g).sign() == 0
            if a.sign() == 0:
                other, ok = None, b.sign() != 0
            else:
                other = g / (a * x0)
                ok = not (other.sign() < 0 and
                          (other * other - B[e[0]][e[0]] * B[e[1]][e[1]]).sign() > 0)
            checks.append(dict(pair=list(e), minor=list(S), value=x0.to_json(),
                               other_root=other.to_json() if other is not None else None,
                               determined=ok))
    pairs_ok = {tuple(c["pair"]) for c in checks if c["determined"]}
    out = dict(d=[0, 1], k=2, missing_faces=["".join(map(str, S)) for S in mf],
               type_canonical=", ".join(canon), burcroff_G13="01, 02, 034, 15, 26, 347, 567",
               dashed=[list(e) for e in dashed], dashed_checks=checks,
               all_dashed_determined=pairs_ok == set(dashed))
    out["type_is_G13"] = out["type_canonical"] == out["burcroff_G13"]
    json.dump(out, open(ROOT / "data/d2_burcroff_check.json", "w"), indent=1)
    print(out["type_canonical"], "G13:", out["type_is_G13"],
          "dashed determined:", out["all_dashed_determined"])


if __name__ == "__main__":
    main()
