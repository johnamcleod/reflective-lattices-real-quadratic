"""Root tables of the reflective L_k = <-d, 1^n> (n = 2 + k, hyperbolic dimension n), in
Bugaenko's format: one row per chamber root, with the dimensions n in which it is a wall.

Input (all in AlVin's chamber convention at v0 = e0: stabiliser walls -e_i + e_{i+1},
-e_n; every root of L_k padded with zeros is a vector of L_{k+1}):
  data/d1_roots_5.jsonl     AlVin chambers over Z[phi] (tools/d1_roots.py)
  data/d1_roots_ours.jsonl  our chambers (zphi/vinbergn.py; tools/d1_roots_ours.py) for
                            Q(sqrt13) and the Z[phi] forms AlVin does not finish in rank 3.
A root r (trailing zeros dropped) is listed once, with S(r) = {n : r padded is a wall of
the chamber of L_{n-2}}. The stabiliser family is listed as two rows.

Output: ../reflect-zphi-paper/sections/x13-roots.tex
"""
from __future__ import annotations

import json
import sys
import pathlib

GEN = {5: r"\varphi", 13: r"\omega", 3: r"\sqrt3", 2: r"\sqrt2"}  # generator w of O = Z[w]
RING = {5: r"\ZZ[\varphi]", 13: r"\ZZ[\omega]", 3: r"\ZZ[\sqrt3]", 2: r"\ZZ[\sqrt2]"}

ROOT = pathlib.Path(__file__).resolve().parent.parent
# --fields=5,13,3 (default: the original manuscript) and --out=PATH (default: its x13-roots.tex;
# the companion paper on higher dimensions uses --fields=5,13,3,2 --out=.../paper3-higher/...)
_opts = dict(a[2:].split("=", 1) for a in sys.argv[1:] if a.startswith("--") and "=" in a)
FIELDS = tuple(int(x) for x in _opts.get("fields", "5,13,3").split(","))
OUT = pathlib.Path(_opts["out"]) if "out" in _opts else ROOT.parent / "reflect-zphi-paper/sections/x13-roots.tex"
NEW = "out" in _opts  # companion papers: corrected wording; default output unchanged


def el(x, D):
    a, b = x[0], x[1]
    den = x[2] if len(x) > 2 else 1
    g = GEN[D]
    if b == 0:
        s = str(a)
    else:
        t = g if b == 1 else (f"-{g}" if b == -1 else f"{b}{g}")
        s = t if a == 0 else f"{a}{'+' if b > 0 else ''}{t}"
    return s if den == 1 else rf"\tfrac{{{s}}}{{{den}}}"


def runs(entries):
    """Runs of >= 3 equal entries a written a^{(m)}."""
    out, i = [], 0
    while i < len(entries):
        j = i
        while j + 1 < len(entries) and entries[j + 1] == entries[i]:
            j += 1
        m = j - i + 1
        if m >= 3:
            e = entries[i]
            base = e if all(c.isalnum() or c == "\\" for c in e) else f"({e})"
            out.append(f"{base}^{{({m})}}")
        else:
            out += entries[i:j + 1]
        i = j + 1
    return ", ".join(out)


def strip(r):
    r = [tuple(x) for x in r]
    while len(r) > 1 and r[-1][0] == 0 and r[-1][1] == 0:
        r.pop()
    return tuple(r)


def is_stab(r):
    """-e_i + e_{i+1} or -e_n (x0 = 0, entries in {0, +-1})."""
    if tuple(r[0]) != (0, 0):
        return False
    nz = [(i, tuple(x)) for i, x in enumerate(r) if tuple(x) != (0, 0)]
    if len(nz) == 1 and nz[0][1] == (-1, 0):
        return True
    return (len(nz) == 2 and nz[0][1] == (-1, 0) and nz[1][1] == (1, 0)
            and nz[1][0] == nz[0][0] + 1)


def ranges(S, ntop):
    S = sorted(S)
    if S and S == list(range(S[0], ntop + 1)):
        return f"$n\\ge{S[0]}$" if len(S) > 1 else f"$n={S[0]}$"
    parts, i = [], 0
    while i < len(S):
        j = i
        while j + 1 < len(S) and S[j + 1] == S[j] + 1:
            j += 1
        parts.append(f"{S[i]}" if i == j else f"{S[i]}\\text{{--}}{S[j]}")
        i = j + 1
    if len(parts) == 1 and "--" not in parts[0]:
        return f"$n={parts[0]}$"
    return "$n\\in\\{" + ",".join(parts) + "\\}$"


def load():
    forms = {}
    for p in [ROOT / f"data/d1_roots_{D}.jsonl" for D in FIELDS if D in (5, 3, 2)] + [ROOT / "data/d1_roots_ours.jsonl"]:
        if not p.exists():
            continue
        for line in open(p):
            r = json.loads(line)
            D = r.get("D", 5)
            if r.get("status", "reflective") != "reflective" or not r.get("roots"):
                continue
            if "ended" in r and not r["ended"]:
                continue
            src = "AlVin" if "ended" in r else "ours"
            key = (D, tuple(r["d"]))
            forms.setdefault(key, {})[r["k"]] = dict(roots=r["roots"], norms=r["norms"], src=src,
                                                       normalised=r.get("normalised", True))
    # chambers from the diagonal fast path (zphi/vinbergdiag.py, tools/d1_fast.py), already in
    # AlVin's convention; used only for steps no other source covers
    for D in FIELDS:
        p = ROOT / f"data/d1_fast_{D}.jsonl"
        if not p.exists():
            continue
        for line in open(p):
            r = json.loads(line)
            if r.get("status") != "reflective" or r.get("role") != "known":
                continue
            ch = forms.setdefault((D, tuple(r["d"])), {})
            if r["k"] not in ch:
                ch[r["k"]] = dict(roots=r["roots"], norms=r["norms"], src="ours", normalised=True)
    return forms


def kmax_alvin(D, d):
    for line in open(ROOT / f"data/d1_diag_{D}.jsonl"):
        r = json.loads(line)
        if r.get("final") and tuple(r["d"]) == tuple(d):
            return r["k_reflective_max"]
    return None


def table(D, d, ch):
    ks = sorted(ch)
    ntop = 2 + ks[-1]
    ka = kmax_alvin(D, d)
    missing = [] if ka is None else [k for k in range(ka + 1) if k not in ch]
    rows = {}
    for k in ks:
        for r, m in zip(ch[k]["roots"], ch[k]["norms"]):
            if is_stab(r):
                continue
            key = strip(r)
            rows.setdefault(key, [m, set()])[1].add(2 + k)
    def sortkey(item):
        r, (m, S) = item
        return (min(S), len(r), [abs(x[0]) + abs(x[1]) for x in r])
    srcs = sorted({ch[k]["src"] for k in ks})
    g = GEN[D]
    top = max([ntop] + [2 + k for k in missing])
    rng = "$n=2$" if top == 2 else f"$2\\le n\\le{top}$"
    out = [r"\begin{center}\footnotesize",
           r"\begin{tabular}{@{}lll@{}}",
           rf"\multicolumn{{3}}{{@{{}}l}}{{\normalsize $d={el(list(d), D)}$}}\\",
           rf"\multicolumn{{3}}{{@{{}}l}}{{reflective for {rng}; chambers: {', '.join(srcs)}}}\\[2pt]",
           r"\toprule", r"root $(x_0;x_1,\dots)$ & $r^2$ & $n$ \\", r"\midrule",
           r"$-e_i+e_{i+1}$, $1\le i<n$ & $2$ & all \\",
           r"$-e_n$ & $1$ & all \\"]
    for r, (m, S) in sorted(rows.items(), key=sortkey):
        coords = "; ".join([el(list(r[0]), D), runs([el(list(x), D) for x in r[1:]])]) if len(r) > 1 else el(list(r[0]), D)
        out.append(rf"$({coords})$ & ${el(m, D)}$ & {ranges(S, ntop)} \\")
    out += [r"\bottomrule", r"\end{tabular}"]
    if missing:
        dims = ", ".join(str(2 + k) for k in missing)
        out.append(r"\\[2pt]For $n=" + dims + r"$ the reflectivity is from AlVin; the chamber is not"
                   r" verified and its roots are not listed.")
    out += [r"\end{center}", r"\medskip", ""]
    bad = [k for k in ks if not ch[k]["normalised"]]
    if bad:
        out.insert(0, f"% WARNING: chambers for k in {bad} could not be normalised")
    return "\n".join(out)


def eps_tables():
    """Z[sqrt3], the series <-d,1,1> + <eps>^k (data/d1_eps_check_3.jsonl: AlVin's walls, each a
    genuine root, chamber confirmed up to congruence by the general implementation). The
    stabiliser of e0 is not of type B_n here, so every wall is listed."""
    p = ROOT / "data/d1_eps_check_3.jsonl"
    if not p.exists():
        return []
    recs = [json.loads(l) for l in open(p)]
    recs = [r for r in recs if r["status"] == "reflective" and r["genuine"] and r["congruent"]]
    if not recs:
        return []
    out = [r"\subsubsection*{Over $\ZZ[\sqrt3]$: the series $\langle-d,1,1\rangle\oplus\langle\varepsilon\rangle^k$}",
           r"Here $L_k=\langle-d,1,1,\varepsilon,\dots,\varepsilon\rangle$ ($k$ entries $\varepsilon=2+\sqrt3$).",
           r"All walls of the chamber at $v_0=e_0$ are listed, as AlVin returns them.", ""]
    for r in sorted(recs, key=lambda r: (-r["d"][1], r["d"][0], r["k"])):
        D = 3
        out += [r"\begin{center}\footnotesize", r"\begin{tabular}{@{}ll@{}}",
                rf"\multicolumn{{2}}{{@{{}}l}}{{\normalsize $d={el(r['d'], D)}$, $k={r['k']}$}}\\[2pt]",
                r"\toprule", r"root $(x_0;x_1,\dots)$ & $r^2$ \\", r"\midrule"]
        for v, m in zip(r["alvin_roots"], r["alvin_norms"]):
            out.append(rf"$({el(v[0], D)};{','.join(el(x, D) for x in v[1:])})$ & ${el(m, D)}$ \\")
        out += [r"\bottomrule", r"\end{tabular}", r"\end{center}", r"\medskip", ""]
    return out


def main():
    forms = load()
    out = ["% Generated by tools/d1_tables.py; do not edit.",
           r"\subsection{Root tables}\label{sec:d1-roots}",
           "For each reflective diagonal class we list the roots of the chamber of $L_k$ at",
           "$v_0=e_0$ for every reflective $k$, writing $n=2+k$ for the hyperbolic dimension.",
           ("For the series $L_k=\\langle-d,1,1\\rangle\\oplus\\langle1\\rangle^k$ the chambers are"
            " normalised (the $\\varepsilon$-series over $\\ZZ[\\sqrt3]$ at the end of this section is"
            " listed as AlVin returns it) so that the stabiliser of $v_0$ contributes the walls"
            if NEW and 3 in FIELDS else
            "The chambers are normalised so that the stabiliser of $v_0$ contributes the walls"),
           "$-e_i+e_{i+1}$ ($1\\le i<n$) and $-e_n$; every other wall then has",
           "$x_1\\ge\\dots\\ge x_n\\ge0$, and a root of $L_k$ padded with zeros is a vector of",
           "$L_{k+1}$. A root is written with its trailing zeros dropped, and the last column",
           "gives the dimensions $n$ in which (padded with zeros) it is a wall of the chamber;",
           "``$n\\ge a$'' means every $a\\le n\\le n_{\\max}$, with $n_{\\max}$ the largest",
           ("dimension in which $L$ is recorded reflective here, $n_{\\max}=2+k_A$. In a root,"
            " $a^{(m)}$ stands for" if NEW else
            "dimension in which $L$ is known to be reflective. In a root, $a^{(m)}$ stands for"),
           "$m$ consecutive coordinates equal to~$a$. A root is determined by its mirror only up",
           "to multiplication by a unit; we list the representatives of the program that computed",
           "the chamber (``AlVin'' or ``ours'' in the table header), and the norm column refers to",
           "that representative.", ""]
    for D in FIELDS:
        ring = RING[D]
        out.append(rf"\subsubsection*{{Over ${ring}$}}")
        keys = sorted([k for k in forms if k[0] == D], key=lambda k: (-max(forms[k]), -k[1][1], k[1][0]))
        for key in keys:
            out.append(table(D, key[1], forms[key]))
    if 3 in FIELDS:
        out += eps_tables()
    OUT.write_text("\n".join(out) + "\n")
    print(f"{sum(1 for _ in forms)} tables -> {OUT}")


if __name__ == "__main__":
    main()
