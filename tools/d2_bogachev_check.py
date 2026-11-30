"""D2 over Z[sqrt2]: Bogachev's Theorem C (arXiv:2003.11944v5, Table on p. 4) lists
  no.1 [-1-sqrt2]+[1]^3 (5 facets), no.2 [-1-2sqrt2]+[1]^3 (6), no.4 [-11-8sqrt2]+[1]^3 (17),
  no.6 [-7-5sqrt2]+[1]^3 (5)
as pairwise non-isomorphic. But 7+5sqrt2 = eps^3 and 11+8sqrt2 = eps^2 (1+2sqrt2), eps = 1+sqrt2,
so e0 -> eps^{-1} e0 is an isometry no.6 -> no.1 and no.4 -> no.2, and isometric lattices have
congruent chambers.

For each of the four forms <-d,1,1,1>: AlVin's polytope (roots checked genuine) and our general
implementation's chamber (zphi/vinbergn.py, v0 = e0); then pairwise congruence of all chambers
(tools/d1_eps_check.congruent). Output data/d2_bogachev_check.json. Exact arithmetic.

Also Table 4 of the source (p. 23, L(4) = no.4 and L(9) = no.6): its roots, transcribed by hand from
papers/bogachev_2003.11944.txt (pdftotext drops the sqrt signs; a trailing "2" after a coefficient
or "+" is sqrt2). Each is checked to be a genuine root, compared as a set with AlVin's roots, and
its Coxeter graph enters the pairwise congruence test as (name, "Table4").

Usage: caffeinate -i nice -n 19 tools/memcap.sh 4000 .venv/bin/python tools/d2_bogachev_check.py
"""
from __future__ import annotations

import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT))
sys.argv = [sys.argv[0], "2"]
import d1_diagonal as DD  # noqa: E402  (D = 2)
sys.argv = [sys.argv[0]]
import d1_eps_check as E  # noqa: E402
import alvin_crosscheck as AC  # noqa: E402
from zphi.ring import get_ring  # noqa: E402
from zphi.definite import is_root  # noqa: E402
from zphi.vinbergn import vinberg_n  # noqa: E402

AC.D = 2
R = get_ring(2)
FORMS = {"no.1": (1, 1), "no.6": (7, 5), "no.2": (1, 2), "no.4": (11, 8)}

# Table 4, entries (a, b) = a + b sqrt2.
_A123 = [[(0, 0), (-1, 0), (1, 0), (0, 0)], [(0, 0), (0, 0), (-1, 0), (1, 0)],
         [(0, 0), (0, 0), (0, 0), (-1, 0)]]
TABLE4 = {
    "no.4": _A123 + [  # L(4) = [-11-8sqrt2] + [1]^3, a4..a17
        [(1, 0), (2, 1), (2, 1), (1, 0)],
        [(1, 0), (2, 2), (1, 0), (0, 0)],
        [(1, 0), (2, 1), (1, 1), (1, 1)],
        [(2, 1), (7, 5), (3, 3), (2, 1)],
        [(1, 2), (8, 5), (4, 3), (3, 2)],
        [(1, 2), (8, 6), (3, 2), (2, 2)],
        [(2, 3), (13, 9), (7, 5), (2, 1)],
        [(4, 2), (13, 10), (9, 6), (0, 0)],
        [(4, 4), (19, 14), (9, 6), (8, 6)],
        [(4, 4), (20, 14), (11, 8), (1, 0)],
        [(4, 2), (14, 10), (6, 4), (5, 4)],
        [(4, 3), (17, 12), (8, 5), (6, 4)],
        [(4, 3), (17, 12), (9, 7), (1, 1)],
        [(5, 4), (22, 15), (13, 9), (1, 1)]],
    "no.6": _A123 + [  # L(9) = [-7-5sqrt2] + [1]^3, a4, a5
        [(2, -1), (1, 1), (1, 0), (0, 0)],
        [(1, 0), (1, 1), (1, 1), (1, 1)]],
}


def _key(r):
    """Root up to sign, as a hashable tuple."""
    t = tuple(x.to_json() if hasattr(x, "to_json") else x for x in r)
    t = tuple(tuple(x) if isinstance(x, list) else x for x in t)
    neg = tuple(tuple(-c for c in x) if isinstance(x, tuple) else -x for x in t)
    return min(t, neg)


def gram(d):
    diag = [-R(*d), R.one, R.one, R.one]
    return [[diag[i] if i == j else R.zero for j in range(4)] for i in range(4)]


def main():
    ch, out = {}, {"forms": {}, "congruent": []}
    for name, d in FORMS.items():
        G = gram(d)
        al = DD.run_alvin(d, 1)
        A = [[R(*AC.parse_entry(t)) for t in line] for line in al["root_lines"]]
        res = vinberg_n(G, [R.one, R.zero, R.zero, R.zero], time_limit=1800)
        rec = dict(d=list(d), alvin_ended=al["ended"], n_alvin=len(A),
                   alvin_genuine=all(is_root(G, r) for r in A), ours=res["status"])
        ch[(name, "AlVin")] = E.cmatrix(G, A)
        if res["status"] == "reflective":
            rec["n_ours"] = len(res["roots"])
            ch[(name, "ours")] = E.cmatrix(G, res["roots"])
        if name in TABLE4:
            T = [[R(*x) for x in v] for v in TABLE4[name]]
            rec["table4"] = dict(n=len(T), genuine=all(is_root(G, r) for r in T),
                                 same_set_as_alvin={_key(r) for r in T} == {_key(r) for r in A})
            ch[(name, "Table4")] = E.cmatrix(G, T)
        out["forms"][name] = rec
        print(name, rec, flush=True)
    keys = list(ch)
    for i, a in enumerate(keys):
        for b in keys[i + 1:]:
            c = E.congruent(ch[a], ch[b])
            out["congruent"].append(dict(a=list(a), b=list(b), congruent=c))
            if c:
                print("congruent:", a, b, flush=True)
    json.dump(out, open(ROOT / "data/d2_bogachev_check.json", "w"), indent=1)


if __name__ == "__main__":
    main()
