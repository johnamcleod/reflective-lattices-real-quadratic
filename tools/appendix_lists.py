"""Appendix lists of the manuscript (LaTeX longtables), from the exported class data.

  paper1-general/sections/z-list.tex
                          the 144 classes over Z[phi]     (data/zphi_rank3.json). The shared
                          sections/z-list.tex belongs to the original manuscript and is frozen.
  sections/z-list-2.tex   the 2 new classes over Z[sqrt2] (data/zsqrt2_rank3.json, the
                          classes matching no entry of Mark's appendix), with simple roots
  paper1-general/sections/z-list-13.tex
                          the 39 classes over Z[omega] and the undecided candidates, if any
                          (data/zsqrt13_rank3.json). Since Q10 was closed (2026-12-01) there are
                          none. The shared sections/z-list-13.tex (still listing the two formerly
                          undecided candidates) belongs to the original manuscript, which stays
                          untouched, so it is no longer regenerated.

For each class: the cyclic angle sequence pi/m_i, the cyclic sequence of root norms
r_i^2 (canonical totally positive representative modulo unit squares, zphi.ring.tp_normalise;
with the determinant ideal this is the chamber invariant iota of the paper), and the
determinant and Gram matrix of the member with the smallest Gram matrix (sum of |coefficients|);
for a class isometric to a diagonal form <-d,1,1> (data/diagonal_D.json) the Gram matrix column
gives that form instead (referee report 2, minor 9). The last column is the area divided by pi,
(n - 2) - sum 1/m_i.
Classes are ordered by number of sides, then by that size; for Z[phi] this is the numbering
# used throughout the paper (as in the earlier tools/appendix_table.py).

Usage: .venv/bin/python tools/appendix_lists.py [--shared]   (--shared: also the frozen shared lists)
"""
from __future__ import annotations

import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
from zphi.ring import get_ring, from_json, gcd_list, sq_normalise  # noqa: E402
from zphi.linalg import bil, det  # noqa: E402
from fractions import Fraction  # noqa: E402

PAPER = ROOT.parent / "reflect-zphi-paper/sections"
SYM = {5: r"\varphi", 2: r"\sqrt2", 13: r"\omega", 3: r"\sqrt3"}


def el(x, D):
    a, b = x[0], x[1]
    den = x[2] if len(x) > 2 else 1
    g = SYM[D]
    if b == 0:
        s = str(a)
    else:
        bs = {1: g, -1: f"-{g}"}.get(b, f"{b}{g}")
        s = bs if a == 0 else f"{a}{'+' if b > 0 else ''}{bs}"
    return s if den == 1 else rf"\tfrac{{{s}}}{{{den}}}"


def height(g):
    return sum(abs(c) for row in g for x in row for c in x[:2])


def gram_tex(g, D):
    return (r"\begin{psmallmatrix}" + r"\\".join("&".join(el(x, D) for x in row) for row in g)
            + r"\end{psmallmatrix}")


def vec_tex(v, D):
    return "(" + ", ".join(el(x, D) for x in v) + ")"


def _small(R, d):
    """The representative of d modulo unit squares with the smallest coefficients."""
    x = from_json(R, d)
    best = x
    for _ in range(2):
        for u in (R.sq, R.sq.inv() if hasattr(R.sq, "inv") else R.one / R.sq):
            y = best
            for _ in range(20):
                y = y * u
                if sum(map(abs, y.to_json()[:2])) < sum(map(abs, best.to_json()[:2])):
                    best = y
    return best.to_json()


def norms(R, cl):
    G = [[from_json(R, x) for x in row] for row in cl["gram"]]
    out = []
    for v in cl["polygon"]["roots"]:
        r = [from_json(R, x) for x in v]
        out.append(sq_normalise(bil(G, r, r)).to_json())
    return out


def rows(D):
    R = get_ring(D)
    d = json.load(open(ROOT / "data" / {5: "zphi_rank3.json", 2: "zsqrt2_rank3.json",
                                        13: "zsqrt13_rank3.json", 3: "zsqrt3_rank3.json"}[D]))
    cands = {f"{c['kind']}|{json.dumps(c['key'])}|{c['li']}": c for c in d["candidates"]}

    def lookup(label):
        k, key, li = label.split("|")
        return cands[f"{k}|{json.dumps(json.loads(key))}|{li}"]
    diag = {}
    dpath = ROOT / "data" / f"diagonal_{D}.json"
    if dpath.exists():
        for x in json.load(open(dpath))["a"]:
            if x.get("ok") and x.get("scale", [1, 0]) == [1, 0]:
                diag[x["class"]] = _small(R, [-c for c in x["det"]])
    out = []
    for cl in d["classes"]:
        labels = [cl["representative"]] + [m["label"] for m in cl["members"]]
        best = min((lookup(l) for l in labels), key=lambda c: height(c["gram"]))
        out.append(dict(sides=cl["sides"], h=height(best["gram"]), cl=cl, best=best,
                        norms=norms(R, cl), new=not cl["mark_classes"],
                        diag=diag.get(cl["representative"])))
    out.sort(key=lambda r: (r["sides"], r["h"]))
    return d, out


HEAD = ("\\begin{longtable}{r>{\\raggedright\\arraybackslash}p{3.7cm}lll}\n\\toprule\n"
        "\\# & angles $\\pi/m_i$; norms $r_i^2$ & $\\det$ & Gram matrix & area$/\\pi$\\\\\n"
        "\\midrule\\endhead\n")


def area(angles):
    a = (len(angles) - 2) - sum(Fraction(1, m) for m in angles)
    return str(a.numerator) if a.denominator == 1 else rf"\tfrac{{{a.numerator}}}{{{a.denominator}}}"


def gram_col(r, D):
    if r["diag"] is not None:
        s = el(r["diag"], D)
        s = f"({s})" if ("+" in s or "-" in s) else s
        return rf"\langle-{s},1,1\rangle"
    return gram_tex(r["best"]["gram"], D)


def scaled(r, D):
    """True if the printed Gram has content (flip): the lattice is flip*L with L primitive
    and negative definite at sigma (no (N2); paper Lemma lem:normalform)."""
    R = get_ring(D)
    if R.n2:
        return False
    g = gcd_list([from_json(R, x) for row in r["best"]["gram"] for x in row], R)
    return not g.is_unit()


def line(i, r, D):
    ang = ",\\allowbreak ".join(str(a) for a in r["cl"]["polygon"]["angles"])
    nm = ",\\allowbreak ".join(f"${el(x, D)}$" for x in r["norms"])
    if scaled(r, D):
        i = f"{i}$^*$"
    det = r["best"]["det"] if r["diag"] is None else [-c for c in r["diag"]]
    return (f"{i} & ({ang});\\allowbreak\\ ({nm}) & ${el(det, D)}$ & "
            f"${gram_col(r, D)}$ & ${area(r['cl']['polygon']['angles'])}$\\\\[2pt]\n")


# Paper 1's compact lists (referee report 3): one line per class, no Gram matrix; the
# full lists with Gram matrices go to data/supplement/ (supplementary data).
HEAD_C = ("\\begin{longtable}{r>{\\raggedright\\arraybackslash}p{3.0cm}"
          ">{\\raggedright\\arraybackslash}p{5.0cm}ll}\n\\toprule\n"
          "\\# & angles $\\pi/m_i$ & norms $r_i^2$ & $\\det$ & area$/\\pi$\\\\\n"
          "\\midrule\\endhead\n")


def line_c(i, r, D):
    ang = ",\\allowbreak ".join(str(a) for a in r["cl"]["polygon"]["angles"])
    nm = ",\\allowbreak ".join(f"${el(x, D)}$" for x in r["norms"])
    det = r["best"]["det"] if r["diag"] is None else [-c for c in r["diag"]]
    mark = "^\\dagger" if r["diag"] is not None else ""
    return (f"{i} & ({ang}) & ({nm}) & ${el(det, D)}{mark}$ & "
            f"${area(r['cl']['polygon']['angles'])}$\\\\[1pt]\n")


SUPP = ROOT / "data" / "supplement"


def write_pair(D, rs, compact_path, full_name, src):
    with open(compact_path, "w") as f:
        f.write(f"% Generated by reflect-zphi/tools/appendix_lists.py from data/{src}. Do not edit.\n")
        f.write(HEAD_C)
        for i, r in enumerate(rs, 1):
            f.write(line_c(i, r, D))
        f.write("\\bottomrule\n\\end{longtable}\n")
    SUPP.mkdir(exist_ok=True)
    with open(SUPP / full_name, "w") as f:
        f.write(f"% Supplementary data to Paper 1: the full list with Gram matrices, generated by\n"
                f"% tools/appendix_lists.py from data/{src}. Numbering as in the paper's appendix.\n")
        f.write(HEAD)
        for i, r in enumerate(rs, 1):
            f.write(line(i, r, D))
        f.write("\\bottomrule\n\\end{longtable}\n")


def write_3_paper2():
    """Paper 2 (referee report 2): compact list of the 89 classes over Z[sqrt3] in
    paper2-sqrt3/sections/list3.tex, full list with Gram matrices in
    data/supplement/zsqrt3_classes.tex. A sigma-negative class (star) is printed as the
    primitive lattice L, negative definite at sigma (the stored Gram matrix is sqrt3*L).
    Determinants are reduced modulo unit squares (smallest coefficients). Marks: dagger,
    L similar to <-d,1,1>; double dagger, L similar to P (+) <-d> (data/b2_3.json)."""
    R = get_ring(3)
    s3 = R(0, 1)
    d, rs = rows(3)
    if any(c["status"] not in ("reflective", "nonreflective") for c in d["candidates"]):
        raise SystemExit("undecided Z[sqrt3] candidates")
    b2 = json.load(open(ROOT / "data" / "b2_3.json"))["classes"]
    for r in rs:
        G = [[from_json(R, x) for x in row] for row in r["best"]["gram"]]
        r["star"] = scaled(r, 3)
        if r["star"]:
            G = [[x / s3 for x in row] for row in G]
        r["G"] = [[x.to_json() for x in row] for row in G]
        # Referee report 4: norms, determinant and Gram matrix all of the printed member L
        # (r["best"], the member with the smallest Gram matrix); before, the norms were those
        # of the class representative's chamber, which may be the other isometry class.
        # Every norm and the determinant are reduced to smallest coefficients mod U^2.
        Gb = [[from_json(R, x) for x in row] for row in r["best"]["gram"]]
        nb = [bil(Gb, v, v) for v in ([from_json(R, x) for x in w] for w in r["best"]["polygon"]["roots"])]
        r["norms"] = [_small(R, ((n / s3) if r["star"] else n).to_json()) for n in nb]
        r["det3"] = _small(R, det(G).to_json())
        k = b2.get(r["cl"]["representative"], {}).get("kind")
        r["mark"] = {"a": "{}^\\dagger", "b": "{}^\\ddagger"}.get(k, "")

    def num(i, r):
        return f"{i}$^*$" if r["star"] else str(i)

    def angs(r):
        return ",\\allowbreak ".join(str(a) for a in r["best"]["polygon"]["angles"])

    def nms(r):
        return ",\\allowbreak ".join(f"${el(x, 3)}$" for x in r["norms"])
    with open(PAPER.parent / "paper2-sqrt3/sections/list3.tex", "w") as f:
        f.write("% Generated by reflect-zphi/tools/appendix_lists.py from data/zsqrt3_rank3.json and data/b2_3.json. Do not edit.\n")
        # Referee report 4: fixed columns first, the (wrapping) norms last.
        f.write("\\begin{longtable}{r>{\\raggedright\\arraybackslash}p{2.9cm}lc"
                ">{\\raggedright\\arraybackslash}p{5.2cm}}\n\\toprule\n"
                "\\# & angles $\\pi/m_i$ & $\\det$ & area$/\\pi$ & norms $r_i^2$\\\\\n"
                "\\midrule\\endhead\n")
        for i, r in enumerate(rs, 1):
            f.write(f"{num(i, r)} & ({angs(r)}) & ${el(r['det3'], 3)}{r['mark']}$ & "
                    f"${area(r['best']['polygon']['angles'])}$ & ({nms(r)})\\\\[1pt]\n")
        f.write("\\bottomrule\n\\end{longtable}\n")
    SUPP.mkdir(exist_ok=True)
    import csv
    with open(SUPP / "zsqrt3_classes.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["number", "sigma_negative", "kind", "angles_m", "root_norms", "det", "area_over_pi", "gram"])
        for i, r in enumerate(rs, 1):
            j = lambda x: (f"{x[0]}{x[1]:+d}*sqrt3" if x[0] else f"{x[1]}*sqrt3") if x[1] else str(x[0])
            w.writerow([i, int(r["star"]), {"{}^\\dagger": "a", "{}^\\ddagger": "b"}.get(r["mark"], ""),
                        " ".join(map(str, r["best"]["polygon"]["angles"])),
                        " ".join(j(x) for x in r["norms"]), j(r["det3"]),
                        area(r["best"]["polygon"]["angles"]).replace("\\tfrac{", "").replace("}{", "/").replace("}", ""),
                        ";".join(",".join(j(x) for x in row) for row in r["G"])])
    with open(SUPP / "zsqrt3_classes.tex", "w") as f:
        f.write("% Supplementary data to Paper 2: the 89 classes over Z[sqrt3] with Gram matrices, generated\n"
                "% by tools/appendix_lists.py from data/zsqrt3_rank3.json. Numbering as in the paper's appendix.\n"
                "% Star: sigma-negative; the Gram matrix is that of the primitive lattice L (negative definite\n"
                "% at sigma), and the stored representative in the data is sqrt3*L.\n")
        f.write(HEAD)
        for i, r in enumerate(rs, 1):
            f.write(f"{num(i, r)} & ({angs(r)});\\allowbreak\\ ({nms(r)}) & ${el(r['det3'], 3)}{r['mark']}$ & "
                    f"${gram_tex(r['G'], 3)}$ & ${area(r['best']['polygon']['angles'])}$\\\\[2pt]\n")
        f.write("\\bottomrule\n\\end{longtable}\n")
    print(len(rs), "Z[sqrt3] classes (Paper 2)")


def main():
    if "--paper2" in sys.argv:
        write_3_paper2()
        return
    # Z[phi]
    _, rs = rows(5)
    write_pair(5, rs, PAPER.parent / "paper1-general/sections/z-list.tex", "zphi_classes.tex",
               "zphi_rank3.json")
    print(len(rs), "Z[phi] classes")
    write_13()
    if "--shared" not in sys.argv:
        # sections/z-list-2.tex and sections/z-list-3.tex are shared with the original
        # manuscript (frozen) and Paper 2; they are regenerated only on request.
        return
    # Z[sqrt2]: the classes not matching Mark's appendix
    _, rs = rows(2)
    new = [r for r in rs if r["new"]]
    with open(PAPER / "z-list-2.tex", "w") as f:
        f.write("% Generated by reflect-zphi/tools/appendix_lists.py from data/zsqrt2_rank3.json. Do not edit.\n")
        for r in new:
            cl = r["cl"]
            f.write("\\begin{itemize}\n\\item angles $(" + ",".join(str(a) for a in cl["polygon"]["angles"])
                    + ")$, root norms mod unit squares $(" + ", ".join(el(x, 2) for x in r["norms"]) + ")$, $\\det="
                    + el(cl["det"], 2) + "$,\n\\[G=" + gram_tex(cl["gram"], 2).replace("psmallmatrix", "pmatrix")
                    + ",\\]\nsimple roots (in cyclic order) "
                    + ", ".join("$" + vec_tex(v, 2) + "$" for v in cl["polygon"]["roots"]) + ".\n\\end{itemize}\n")
    print(len(new), "new Z[sqrt2] classes")
    write_3()


def write_13():
    d, rs = rows(13)
    und = [c for c in d["candidates"] if c["status"] not in ("reflective", "nonreflective")]
    if und:
        raise SystemExit("undecided Z[omega] candidates: the compact list does not print them")
    write_pair(13, rs, PAPER.parent / "paper1-general/sections/z-list-13.tex", "zsqrt13_classes.tex",
               "zsqrt13_rank3.json")
    print(len(rs), "Z[omega] classes")


def write_3():
    if not (ROOT / "data" / "zsqrt3_rank3.json").exists():
        return
    d, rs = rows(3)
    und = [c for c in d["candidates"] if c["status"] not in ("reflective", "nonreflective")]
    with open(PAPER / "z-list-3.tex", "w") as f:
        f.write("% Generated by reflect-zphi/tools/appendix_lists.py from data/zsqrt3_rank3.json. Do not edit.\n")
        f.write(HEAD)
        for i, r in enumerate(rs, 1):
            f.write(line(i, r, 3))
        f.write("\\bottomrule\n\\end{longtable}\n")
        if und:
            f.write("The undecided candidates:\n\\begin{itemize}\n")
            for c in und:
                kind = {"short_edge": "short edge", "short_pair": "short pair", "close_pair": "close pair"}[c["kind"]]
                f.write(f"\\item from a {kind} configuration: $\\det={el(c['det'], 3)}$,\n"
                        f"\\[G={gram_tex(c['gram'], 3).replace('psmallmatrix', 'pmatrix')}.\\]\n")
            f.write("\\end{itemize}\n")
    print(len(rs), "Z[sqrt3] classes,", len(und), "undecided")


if __name__ == "__main__":
    main()
