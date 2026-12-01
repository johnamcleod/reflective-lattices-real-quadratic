"""Referee report 2, M4(a) and M4(b): the two classes over Z[sqrt2] missing from Mark's list.

(a) Mark's hull. Mark [Section 2.9] enlarges the root lattice Lambda of a configuration inside
    H = {v : 2(r.v)/r^2 in O for every root r of Lambda}  (all roots of Lambda, not only the
    configuration roots). For a root r of norm n, 2r/n lies in Lambda^# (root condition) and in
    (2/n)Lambda, so H contains the dual of sum_n (Lambda^# ∩ (2/n)Lambda), which is
        ∩_n (Lambda + (n/2) Lambda^#),
    n over the possible root norms of Lambda (totally positive divisors of 2 det Lambda modulo
    unit squares; Lemma 3.1 of Paper 1). So, exactly:
        M ⊆ Lambda + (n/2)Lambda^# for every such n   ==>   M ⊆ H,
    i.e. Mark's enlargement step, as described, produces M from this configuration. The check
    is a sufficient condition; a configuration that fails it is reported as "inconclusive".

(b) Twin pairs. For every ring, the pairs of classes with the same cyclic angle sequence (up to
    rotation and reflection) and the same |N(det)|, whose determinants are associate to each
    other's Galois conjugates but not to each other; over Z[sqrt2] also whether Mark's list
    contains each member (data/zsqrt2_rank3.json, field mark_classes).

Output: data/m4_mark_twins.json. Exact arithmetic.
Usage: caffeinate -i nice -n 19 tools/memcap.sh 3000 .venv/bin/python tools/m4_mark_twins.py
"""
from __future__ import annotations

import json
import pathlib
import sys
from collections import defaultdict

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from zphi.configs import build  # noqa: E402
from zphi.linalg import det, gram_of, hnf_basis, inv, mat_mul, mat_vec, transpose  # noqa: E402
from zphi.ring import from_json, get_ring, tp_classes  # noqa: E402
from zphi.run_lattices import records  # noqa: E402

FILES = {2: "zsqrt2_rank3.json", 5: "zphi_rank3.json", 13: "zsqrt13_rank3.json"}


def _cols(B):
    return [[B[i][j] for i in range(len(B))] for j in range(len(B[0]))]


def _in_span(B, v):
    return all(x.n == 1 for x in mat_vec(inv(B), v))


def mark_hull(R, label):
    kind, key, li = label.split("|")
    key, li = json.loads(key), int(li)
    rec = next(r for r in records(R.D, kind) if r["key"] == key)
    M = _cols([[from_json(R, x) for x in row] for row in rec["lattices"][li]["basis"]])
    cfg = build(kind, tuple(from_json(R, x) for x in key))
    B = hnf_basis(cfg.roots)                                  # Lambda, columns
    Bd = transpose(inv(mat_mul(transpose(B), cfg.G)))         # Lambda^#, dual basis columns
    norms = tp_classes(2 * det(gram_of(cfg.G, B)))
    fail = []
    for n in norms:
        S = hnf_basis(_cols(B) + [[n / 2 * x for x in c] for c in _cols(Bd)])
        if not all(_in_span(S, m) for m in M):
            fail.append(n.to_json())
    return {"config": label, "root_norms": [n.to_json() for n in norms],
            "in_mark_hull": not fail, "norms_failing_sufficient_test": fail}


def _canon(a):
    rots = [tuple(a[i:] + a[:i]) for i in range(len(a))]
    return min(rots + [tuple(reversed(r)) for r in rots])


def _assoc(x, y):
    return (x / y).n == 1 and (y / x).n == 1


def twin_pairs(D):
    R = get_ring(D)
    d = json.load(open(ROOT / "data" / FILES[D]))
    groups = defaultdict(list)
    for i, c in enumerate(d["classes"], 1):
        x = from_json(R, c["det"])
        groups[(_canon(c["polygon"]["angles"]), abs(x.norm_num()))].append((i, x, c))
    pairs = []
    for (ang, nd), v in groups.items():
        for a in range(len(v)):
            for b in range(a + 1, len(v)):
                (i, x, ci), (j, y, cj) = v[a], v[b]
                if _assoc(x, y.conj()) and not _assoc(x, y):
                    p = {"classes": [i, j], "angles": list(ang), "abs_norm_det": nd,
                         "dets": [x.to_json(), y.to_json()]}
                    if D == 2:
                        p["mark"] = [ci["mark_classes"], cj["mark_classes"]]
                    pairs.append(p)
    return {"classes": len(d["classes"]), "pairs": pairs, "n_pairs": len(pairs),
            "classes_in_pairs": len({i for p in pairs for i in p["classes"]})}


def main():
    R = get_ring(2)
    d2 = json.load(open(ROOT / "data" / FILES[2]))
    new = [c for c in d2["classes"] if not c["mark_classes"]]
    hull = []
    for c in new:
        labels = [c["representative"]] + [m["label"] for m in c["members"]]
        res = [mark_hull(R, lab) for lab in labels]
        hull.append({"det": c["det"], "angles": c["polygon"]["angles"], "configs": res,
                     "some_config_in_mark_hull": any(r["in_mark_hull"] for r in res)})
        print(c["det"], [r["in_mark_hull"] for r in res], flush=True)
    twins = {D: twin_pairs(D) for D in (2, 5, 13)}
    for D, t in twins.items():
        print(D, t["n_pairs"], "pairs,", t["classes_in_pairs"], "of", t["classes"], "classes", flush=True)
    p2 = twins[2]["pairs"]
    both = sum(1 for p in p2 if all(p["mark"]))
    one = [p for p in p2 if sum(bool(m) for m in p["mark"]) == 1]
    out = {"mark_hull": hull, "twins": twins,
           "zsqrt2_pairs_both_in_mark": both, "zsqrt2_pairs_one_in_mark": one}
    print("Z[sqrt2]: pairs with both in Mark's list:", both, "; with one:", len(one))
    json.dump(out, open(ROOT / "data/m4_mark_twins.json", "w"), indent=1)


if __name__ == "__main__":
    main()
