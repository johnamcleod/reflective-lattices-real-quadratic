"""D2: known/new status of every reflective L_k (k >= 1) of the D1 series, for the manuscript.

"Known" (user, 2026-11-30: "Both 1 and 2 - only keep the diagrams for new examples"):
  * lattice  -- a source states that this lattice (up to similarity) is reflective in this
                dimension; the identification is d_source = u^2 d (data/d2_isometries.json,
                "rank3", tools/d2_isometry.py);
  * polytope -- the chamber is a Coxeter polytope in a published classification or list
                (Tumarkin's compact n+3 polytopes; Kaplinskaya's simplicial prisms), or is
                congruent to the chamber of a known reflective lattice;
  * duplicate -- the lattice is isometric to another lattice of the table (explicit
                isometry, data/d2_isometries.json, "rank4"); its diagram is that one's.
  * new      -- none of these.
The literature facts are entered by hand below (notes/d2-novelty.md gives the sources and
pages); the Tumarkin identifications are checked here by graph isomorphism against a
hand transcription of the two drawings (Felikson's reproduction of Tumarkin's Table 4,
papers/felikson/f3.pdf, p. 4), so the transcription is the remaining manual step.

Output: data/d2_novelty.json. Usage: .venv/bin/python tools/d2_novelty.py
"""
from __future__ import annotations

import itertools
import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT))
import d1_tikz as T  # noqa: E402

# Tumarkin 2007, Table 4 (compact 4-polytopes with 7 facets), as reproduced on p. 4 of
# Felikson's tables. Vertices named by position in the drawing; w = m for pi/m (plain
# edge 3, double 4, triple 5), 1 for a dashed edge (ultraparallel). No edge: pi/2.
TUMARKIN = {
    "Table 4 (cont.), row 1, column 3": [
        ("A", "B", 5), ("B", "C", 3), ("C", "D", 4), ("B", "E", 3),
        ("E", "F", 1), ("F", "G", 1), ("G", "D", 1)],
    "Table 4 (cont.), row 3, column 1": [
        ("T", "L1", 3), ("T", "R1", 5), ("L1", "R1", 3), ("L1", "L2", 4), ("L2", "B1", 1),
        ("B1", "B2", 3), ("B2", "R2", 1), ("R2", "R1", 3), ("T", "B2", 3), ("R2", "B1", 3)],
}

# Burcroff, arXiv:2201.03437v2, App. A ("List of Coxeter 4-polytopes with 8 facets", p. 67),
# type G13 (missing faces 01, 02, 034, 15, 26, 347, 567), third drawing; transcribed by hand
# from the rendered page. Weight 1 = dashed (ultraparallel). Dashed weights are not drawn, but a
# compact Coxeter polytope in dimension >= 3 is determined by its combinatorics and angles
# (Andreev), and the diagram determines both.
BURCROFF = {
    "App. A, type G13, diagram 3": [
        ("T1", "T2", 4), ("T1", "M", 4), ("T2", "M", 4), ("M", "X", 3), ("X", "Y", 8),
        ("X", "B", 3), ("T1", "L", 1), ("L", "B", 1), ("T2", "R", 1), ("R", "B", 1)],
}

LIT = {  # (D, series, d, k) -> (status, cite key, location, text)
    **{(5, "one", (-1, 1), k): ("lattice", "Bugaenko1984", "",
                                r"$\langle-\varphi,1^{n}\rangle$ reflective for $n\le7$")
       for k in range(1, 6)},
    **{(5, "one", (-1, 2), k): ("lattice", "Guglielmetti2017", r"\S6.8.3",
                                r"$\langle-\sqrt5,1^{n}\rangle$ reflective for $n\le5$")
       for k in range(1, 4)},
    (5, "one", (-1, 3), 1): ("lattice", "McLeod2013", r"\S3.2.2",
                             r"$\langle-(-3+2\sqrt5),1^{3}\rangle$ reflective"),
    (5, "one", (-2, 2), 1): ("polytope", "Kaplinskaya1974", "",
                             "a triangular prism (Kaplinskaya's simplicial prisms)"),
    (5, "one", (-3, 3), 1): ("polytope", "Kaplinskaya1974", "",
                             "a triangular prism (Kaplinskaya's simplicial prisms)"),
    **{(13, "one", (-2, 1), k): ("lattice", "BogachevTG2023", r"Thm.~6.2",
                                 r"unimodular, reflective iff $n\le4$")
       for k in (1, 2)},
    **{(3, "one", (-3, 2), k): ("lattice", "Guglielmetti2017", r"\S6.8.3",
                                r"$\langle-(3+2\sqrt3),1^{n}\rangle$ reflective for $n\le4$")
       for k in (1, 2)},
    (3, "one", (0, 1), 1): ("lattice", "Guglielmetti2017", r"\S6.8.3",
                            r"$\langle-\sqrt3,1^{n}\rangle$ reflective for $n\le3$"),
    # Z[sqrt2]: -1+sqrt2 = eps^-1 ~ 1+sqrt2 (Bugaenko 1990, as quoted in Guglielmetti's table
    # 6.8.3.2: reflective iff n <= 6); -1+2sqrt2 ~ 5+4sqrt2 (Guglielmetti: n <= 5); Bogachev's
    # Theorem C (arXiv:2003.11944v5) no.2 = 1+2sqrt2, no.5 = sqrt2, and Prop. 7.3:
    # 7+6sqrt2 ~ -3+4sqrt2 reflective. The unit-square identities are checked in main()
    # (SQRT2_IDS).
    **{(2, "one", (-1, 1), k): ("lattice", "Guglielmetti2017", r"\S6.8.3.2",
                                r"$\langle-(1+\sqrt2),1^{n}\rangle$ reflective iff $n\le6$ (Bugaenko)")
       for k in range(1, 5)},
    **{(2, "one", (-1, 2), k): ("lattice", "Guglielmetti2017", r"\S6.8.3.2",
                                r"$\langle-(5+4\sqrt2),1^{n}\rangle$ reflective for $n\le5$")
       for k in range(1, 4)},
    (2, "one", (1, 2), 1): ("lattice", "BogachevTG2023", r"Thm.~C, no.~2",
                            r"$\langle-(1+2\sqrt2),1,1,1\rangle$ reflective"),
    (2, "one", (0, 1), 1): ("lattice", "BogachevTG2023", r"Thm.~C, no.~5",
                            r"$\langle-\sqrt2,1,1,1\rangle$ reflective"),
    (2, "one", (-3, 4), 1): ("lattice", "BogachevTG2023", r"Prop.~7.3",
                             r"$\langle-(7+6\sqrt2),1,1,1\rangle$ reflective"),
}
# further sources for the same statement (Bogachev, Theorem C: no.1 = 1+sqrt2, no.3 = 5+4sqrt2)
ALSO = {(2, "one", (-1, 1), 1): [("BogachevTG2023", r"Thm.~C, no.~1")],
        (2, "one", (-1, 2), 1): [("BogachevTG2023", r"Thm.~C, no.~3")]}
# d as in the source vs d in our list: source = u^2 * ours (checked exactly in main())
SQRT2_IDS = [((1, 1), (-1, 1)), ((5, 4), (-1, 2)), ((1, 2), (1, 2)), ((0, 1), (0, 1)),
             ((7, 6), (-3, 4))]


def iso(n, e1, e2):
    names = sorted({v for e in e2 for v in e[:2]})
    W1 = {frozenset((i, j)): w for i, j, w in e1}
    W2 = {frozenset((a, b)): w for a, b, w in e2}
    if len(names) != n or sorted(W1.values()) != sorted(W2.values()):
        return None
    for p in itertools.permutations(names):
        if all(W2.get(frozenset((p[i], p[j])), 2) == W1.get(frozenset((i, j)), 2)
               for i in range(n) for j in range(i + 1, n)):
            return dict(zip(range(n), p))
    return None


def main():
    isos = json.load(open(ROOT / "data/d2_isometries.json"))
    assert all(r["unit_square"] for r in isos["rank3"])
    dup = {(3, "eps", tuple(r["source"]["d"]), r["k"]): (r["target"]["series"], tuple(r["target"]["d"]))
           for r in isos["rank4"] if r["found"]}
    out = []
    from zphi.ring import get_ring, unit_sqrt
    R2 = get_ring(2)
    for src, ours in SQRT2_IDS:
        q = R2(*src) / R2(*ours)
        assert q.is_integral() and q.is_unit() and unit_sqrt(q) is not None, (src, ours)
    for x in T.collect((5, 13, 3, 2)):
        ser = "eps" if x["eps"] else "one"
        key = (x["D"], ser, (x["a"], x["b"]), x["k"])
        rec = dict(D=x["D"], series=ser, d=[x["a"], x["b"]], k=x["k"], dim=2 + x["k"],
                   walls=x["n"], ultraparallel=sum(1 for e in x["edges"] if e[2] == 1))
        if key in LIT:
            st, cite, loc, txt = LIT[key]
            rec.update(status=st, cite=cite, loc=loc, text=txt)
            if key in ALSO:
                rec["also"] = [list(a) for a in ALSO[key]]
        elif key in dup:
            s, d = dup[key]
            rec.update(status="duplicate", same=dict(series=s, d=list(d), k=x["k"]),
                       text="isometric to the lattice of the first series (explicit isometry)")
        elif key == (3, "eps", (-3, 2), 1):
            # congruent to the chamber of <-sqrt3,1,1,1> (tools/d2_isometry.py: chambers
            # congruent, but no similarity of the lattices exists)
            rec.update(status="polytope", cite="Guglielmetti2017", loc=r"\S6.8.3",
                       same=dict(series="one", d=[0, 1], k=1),
                       text=r"congruent to the chamber of $\langle-\sqrt3,1,1,1\rangle$; "
                            "the lattices are not similar")
        elif x["k"] == 2 and x["n"] == 8:
            # compact 4-polytopes with 8 facets are classified (Ma-Zheng, arXiv:2201.00154, J.
            # Algebraic Combin. 59 (2024); Burcroff, arXiv:2201.03437): 348 polytopes, drawn in
            # Burcroff's App. A. Compare with the transcribed drawings (BURCROFF).
            hits = {t: iso(x["n"], x["edges"], e) for t, e in BURCROFF.items()}
            hits = {t: p for t, p in hits.items() if p}
            if hits:
                (t, p), = hits.items()
                rec.update(status="polytope", cite="Burcroff2022", loc=r"App.~A, type $G_{13}$",
                           text="compact $4$-polytope with $8$ facets")
                rec["burcroff"] = dict(drawing=t, bijection={str(i): v for i, v in p.items()})
            else:
                rec.update(status="unchecked", cite="MaZheng2024", loc="",
                           text="compact $4$-polytope with $8$ facets; in the classification of "
                                "Ma--Zheng and Burcroff, not yet compared")
        elif x["k"] == 1 and x["n"] == 5:
            # a compact Coxeter polytope is simple, so a compact 3-polytope with 5 faces is a
            # triangular prism; these are classified by Kaplinskaya
            rec.update(status="polytope", cite="Kaplinskaya1974", loc="",
                       text="a triangular prism (Kaplinskaya's simplicial prisms)")
        else:
            rec.update(status="new")
        if x["k"] >= 2 and x["n"] == x["k"] + 5:  # n+3 facets, dimension >= 4
            hits = {t: iso(x["n"], x["edges"], e) for t, e in TUMARKIN.items()}
            hits = {t: p for t, p in hits.items() if p}
            if hits:
                (t, p), = hits.items()
                assert rec["status"] in ("new", "lattice"), rec
                if rec["status"] == "new":
                    rec.update(status="polytope", cite="Tumarkin2007", loc="Table~4",
                               text="compact $4$-polytope with $7$ facets")
                rec["tumarkin"] = dict(drawing=t, bijection={str(i): v for i, v in p.items()})
        out.append(rec)
    json.dump(out, open(ROOT / "data/d2_novelty.json", "w"), indent=1)
    from collections import Counter
    print(Counter(r["status"] for r in out))
    for r in out:
        print(r["D"], r["series"], r["d"], r["k"], r["walls"], r["status"], r.get("cite", ""),
              "T" if "tumarkin" in r else "")


if __name__ == "__main__":
    main()
