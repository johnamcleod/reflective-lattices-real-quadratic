"""Independent checker (referee report 2, M1(c)), step 1: transcribe the certificates of
data/{zsqrt2,zphi,zsqrt13}_rank3.json into PARI/GP syntax, one record per line, for
tools/indep/check.gp. Plain JSON only: nothing from zphi/ is imported, no arithmetic is done.

An element [a, b] (or [a, b, n]) is (a + b*w)/n, with w = sqrt2, sqrt3, phi or (1+sqrt13)/2
(PARI: w = quadgen(8), quadgen(12), quadgen(5), quadgen(13)). Vectors are columns.

Records (GP vectors):
  ["R", label, G, roots]                     reflective candidate: polygon certificate
  ["N", label, G, [x, a, b, c, d, g]]        non-reflective candidate: translation certificate
  ["C", label, G, roots, det]                class representative: chamber certificate
  ["I", label, from, Gfrom, Gto, phi, s]     similarity phi^T (s Gfrom) phi = Gto, s a unit (s = 1: isometry)
  ["L", label, status]                       every candidate (status bookkeeping)
  ["S", n_candidates, n_reflective, n_nonreflective, n_classes]   claimed totals

Usage: .venv/bin/python tools/indep/export.py D     (D = 2, 3, 5, 13) -> data/indep/records_D.gp
"""
import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
FILES = {2: "zsqrt2_rank3.json", 3: "zsqrt3_rank3.json", 5: "zphi_rank3.json", 13: "zsqrt13_rank3.json"}


def el(x):
    a, b = int(x[0]), int(x[1])
    n = int(x[2]) if len(x) > 2 else 1
    s = f"({a}+{b}*w)" if b else f"({a})"
    return s if n == 1 else f"{s}/{n}"


def vec(v):
    return "[" + ",".join(el(x) for x in v) + "]~"


def mat(M):
    return "[" + ";".join(",".join(el(x) for x in row) for row in M) + "]"


def roots(rs):
    return "[" + ",".join(vec(r) for r in rs) + "]"


def q(s):
    return '"' + s.replace('"', "'") + '"'


def main():
    D = int(sys.argv[1])
    d = json.load(open(ROOT / "data" / FILES[D]))
    out = ROOT / "data" / "indep" / f"records_{D}.gp"
    out.parent.mkdir(exist_ok=True)
    lab = lambda c: f"{c['kind']}|{json.dumps(c['key'])}|{c['li']}"
    gram = {lab(c): c["gram"] for c in d["candidates"]}
    if D == 2:
        for i, m in enumerate(json.load(open(ROOT / "data/mark_zsqrt2_432.json"))):
            gram[f"mark|{i}"] = m["gram"]
    lines = []
    st = {"reflective": 0, "nonreflective": 0}
    for c in d["candidates"]:
        L = lab(c)
        st[c["status"]] = st.get(c["status"], 0) + 1
        lines.append(f'["L",{q(L)},{q(c["status"])}]')
        if c["status"] == "reflective":
            lines.append(f'["R",{q(L)},{mat(c["gram"])},{roots(c["polygon"]["roots"])}]')
        elif c["status"] == "nonreflective":
            k = c["certificate"]
            lines.append(f'["N",{q(L)},{mat(c["gram"])},[{vec(k["x"])},{vec(k["a"])},{vec(k["b"])},'
                         f'{vec(k["c"])},{vec(k["d"])},{mat(k["g"])}]]')
    for cl in d["classes"]:
        rep = cl["representative"]
        lines.append(f'["C",{q(rep)},{mat(cl["gram"])},{roots(cl["polygon"]["roots"])},{el(cl["det"])}]')
        for m in cl["members"]:
            src = m["phi_from"]
            sc = el(m["scale"]) if "scale" in m else "(1)"
            lines.append(f'["I",{q(m["label"])},{q(src)},{mat(gram[src])},{mat(gram[m["label"]])},{mat(m["phi"])},{sc}]')
    lines.append(f'["S",{len(d["candidates"])},{st["reflective"]},{st["nonreflective"]},{len(d["classes"])}]')
    out.write_text("\n".join(lines) + "\n")
    print(out, len(lines), "records", st)


if __name__ == "__main__":
    main()
