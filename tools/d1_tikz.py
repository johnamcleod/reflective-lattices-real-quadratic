"""TikZ Coxeter diagrams of the reflective L_k = <-d, 1^(2+k)>, k >= 1 (D1), for the manuscript.

Input: the CoxIter graphs data/d1_graphs_{D}/d{a}_{b}_k{k}.coxiter (one line "i j w" per pair
that is not orthogonal: w = m for angle pi/m, 0 parallel, 1 ultraparallel). For D = 13 the
graphs come from our own Vinberg run (logs/vn13.jsonl, zphi/vinbergn.py) when present, since
AlVin's Q(sqrt13) polytopes may belong to a reflection subgroup (DISCREPANCIES #7).

Drawing convention (standard): no edge = orthogonal; plain edge = pi/3; edge labelled m =
pi/m (m >= 4); bold edge = parallel; dotted edge = ultraparallel.

Layout (default, the original manuscript): a spring embedding (floats; the layout carries no
mathematical content), the best of several seeds by number of crossings of non-dotted edges;
rank 4 drawn as the dual polyhedron. Deterministic.

Layout with --out (Papers; 2026-12-07): every rank is drawn as a standard Coxeter diagram.
The walls with a non-dotted edge are placed on lattice points by a deterministic annealing
(lattice_layout): the square grid by preference (axis edges, then diagonals, then longer
edges), the triangular lattice only if it is strictly better in crossings and long edges;
crossings are tested exactly in integer lattice coordinates. The other walls are on a circle
around the outside, ordered by the direction of their dotted neighbours. Dotted edges are
drawn first, underneath, and bent (the smallest bend that works) where a straight line
would pass through another vertex or along a solid edge.

Usage: .venv/bin/python tools/d1_tikz.py  ->  ../reflect-zphi-paper/sections/x13-diagrams.tex
"""
from __future__ import annotations

import json
import pathlib
import re

import numpy as np

GEN = {5: r"\varphi", 13: r"\omega", 3: r"\sqrt3", 2: r"\sqrt2"}  # generator w of O = Z[w]
RING = {5: r"\ZZ[\varphi]", 13: r"\ZZ[\omega]", 3: r"\ZZ[\sqrt3]", 2: r"\ZZ[\sqrt2]"}

ROOT = pathlib.Path(__file__).resolve().parent.parent
import sys  # noqa: E402
sys.path.insert(0, str(ROOT))
# --fields=5,13,3 (default: the original manuscript) and --out=PATH (default: its x13-diagrams.tex)
_opts = dict(a[2:].split("=", 1) for a in sys.argv[1:] if a.startswith("--") and "=" in a)
FIELDS = tuple(int(x) for x in _opts.get("fields", "5,13,3").split(","))
OUT = pathlib.Path(_opts["out"]) if "out" in _opts else ROOT.parent / "reflect-zphi-paper/sections/x13-diagrams.tex"
# Output for the companion papers (--out given) uses the corrected layout below; the default
# reproduces the original manuscript's file byte for byte.
NEW = "out" in _opts


def parse(text):
    lines = text.strip().splitlines()
    n = int(lines[0].split()[0])
    edges = []
    for line in lines[2:]:
        i, j, w = map(int, line.split())
        edges.append((i - 1, j - 1, w))
    return n, edges


def crossings(P, edges):
    E = [(i, j) for i, j, w in edges if w != 1]

    def ccw(a, b, c):
        return (c[1] - a[1]) * (b[0] - a[0]) - (b[1] - a[1]) * (c[0] - a[0])

    cnt = 0
    for x in range(len(E)):
        for y in range(x + 1, len(E)):
            a, b = E[x]
            c, d = E[y]
            if len({a, b, c, d}) < 4:
                continue
            A, B, C, D = P[a], P[b], P[c], P[d]
            if (ccw(A, B, C) * ccw(A, B, D) < 0) and (ccw(C, D, A) * ccw(C, D, B) < 0):
                cnt += 1
    return cnt


def spring(n, edges, seed, iters=300):
    """Stress majorization (SMACOF) on graph distances: solid edges length 1, dotted 2."""
    INF = 10 ** 9
    Dm = np.full((n, n), float(INF))
    np.fill_diagonal(Dm, 0)
    for i, j, w in edges:
        L = 2.0 if w == 1 else 1.0
        Dm[i, j] = Dm[j, i] = min(Dm[i, j], L)
    for k in range(n):
        Dm = np.minimum(Dm, Dm[:, k:k + 1] + Dm[k:k + 1, :])
    fin = Dm[Dm < INF]
    Dm[Dm >= INF] = fin.max() + 1
    Wt = np.divide(1.0, Dm ** 2, out=np.zeros_like(Dm), where=Dm > 0)
    rng = np.random.default_rng(seed)
    X = rng.uniform(-1, 1, size=(n, 2)) * Dm.max()
    V = -Wt.copy()
    np.fill_diagonal(V, Wt.sum(axis=1))
    Vp = np.linalg.pinv(V)
    for _ in range(iters):
        E = np.linalg.norm(X[:, None] - X[None], axis=2)
        Bm = np.where(E > 1e-9, -Wt * Dm / np.maximum(E, 1e-9), 0)
        np.fill_diagonal(Bm, 0)
        np.fill_diagonal(Bm, -Bm.sum(axis=1))
        X = Vp @ Bm @ X
    X -= X.mean(axis=0)
    return X


def layout(n, edges):
    best = None
    for seed in range(24):
        P = spring(n, edges, seed)
        c = crossings(P, edges)
        if best is None or c < best[0]:
            best = (c, P)
    P = best[1]
    span = max(np.ptp(P[:, 0]), np.ptp(P[:, 1]), 1e-9)
    width = 3.0 if n <= 6 else (4.5 if n <= 12 else 7.5)
    return P * (width / span)


def tikz(n, edges, P=None, dual=False):
    """dual=False: standard Coxeter diagram (no edge = pi/2, plain = pi/3, dotted =
    ultraparallel). dual=True (edges from alt_edges): plain = pi/2, labelled m = pi/m for
    m >= 3, no edge = ultraparallel."""
    if P is None:
        P = layout(n, edges)
    else:
        span = max(np.ptp(P[:, 0]), np.ptp(P[:, 1]), 1e-9)
        P = P * ((4.5 if n <= 12 else 6.5) / span)
    out = [r"\begin{tikzpicture}[v/.style={circle,draw,fill=white,inner sep=0pt,minimum size=5pt}]"]
    for i in range(n):
        out.append(rf"\node[v] (n{i}) at ({P[i,0]:.2f},{P[i,1]:.2f}) {{}};")
    for i, j, w in edges:
        if w == 1:
            out.append(rf"\draw[densely dotted,gray] (n{i}) -- (n{j});")
    for i, j, w in edges:
        if w == 0:
            out.append(rf"\draw[line width=1.6pt] (n{i}) -- (n{j});")
        elif (w == 3 and not dual) or (w == 2 and dual):
            out.append(rf"\draw (n{i}) -- (n{j});")
        elif w >= 3 or w == 2:
            out.append(rf"\draw (n{i}) -- node[fill=white,inner sep=0.5pt,font=\scriptsize] {{{w}}} (n{j});")
    out.append(r"\end{tikzpicture}")
    return "\n".join(out)


def alt_edges(n, edges):
    """The alternative convention: draw pi/2 pairs as edges labelled 2, omit ultraparallel
    pairs (no edge = ultraparallel; no pair is parallel in a compact polytope)."""
    nonorth = {(i, j) for i, j, w in edges}
    out = [(i, j, w) for i, j, w in edges if w != 1]
    out += [(i, j, 2) for i in range(n) for j in range(i + 1, n) if (i, j) not in nonorth]
    return out


def polyhedron_layout(n, edges):
    """Rank 4 (compact acute-angled 3-polytope P): the graph with an edge for each pair of
    intersecting facets is the 1-skeleton of the dual of P, a planar triangulation whose
    faces are the vertices of P (triples at angles pi/p, pi/q, pi/r with
    1/p + 1/q + 1/r > 1; P is simple). Tutte's barycentric embedding with a vertex of P
    as the outer face is then crossing-free. Returns positions, or None if the data do
    not form a triangulated sphere (V - E + F = 2 with every edge in two faces)."""
    from fractions import Fraction as Fr
    W = {}
    for i, j, w in edges:
        W[(i, j)] = W[(j, i)] = w
    ang = lambda i, j: W.get((i, j), 2)
    meet = lambda i, j: ang(i, j) >= 2 and ang(i, j) not in (0, 1)
    E = [(i, j) for i in range(n) for j in range(i + 1, n) if meet(i, j)]
    F = [(i, j, k) for i in range(n) for j in range(i + 1, n) for k in range(j + 1, n)
         if meet(i, j) and meet(j, k) and meet(i, k)
         and Fr(1, ang(i, j)) + Fr(1, ang(j, k)) + Fr(1, ang(i, k)) > 1]
    cnt = {e: 0 for e in E}
    for i, j, k in F:
        for e in ((i, j), (j, k), (i, k)):
            cnt[e] += 1
    if n - len(E) + len(F) != 2 or any(c != 2 for c in cnt.values()):
        return None
    best = None
    for outer in F:
        P = _tutte_balanced(n, E, outer)
        if crossings(P, [(i, j, 3) for i, j in E]) != 0:
            P = _tutte_barycentric(n, E, outer, np.ones(len(E)))
            if crossings(P, [(i, j, 3) for i, j in E]) != 0:
                continue
        span = max(np.ptp(P[:, 0]), np.ptp(P[:, 1]), 1e-9)
        dmin = min(np.linalg.norm(P[a] - P[b]) for a in range(n) for b in range(a + 1, n)) / span
        if best is None or dmin > best[0]:
            best = (dmin, P)
    return best[1]


def _tutte_barycentric(n, E, outer, w):
    P = np.zeros((n, 2))
    for t, v in enumerate(outer):
        P[v] = [np.cos(2 * np.pi * t / 3 + np.pi / 2), np.sin(2 * np.pi * t / 3 + np.pi / 2)]
    inner = [v for v in range(n) if v not in outer]
    if not inner:
        return P
    idx = {v: t for t, v in enumerate(inner)}
    A = np.zeros((len(inner), len(inner)))
    B = np.zeros((len(inner), 2))
    for (i, j), wij in zip(E, w):
        for u, v in ((i, j), (j, i)):
            if u in idx:
                A[idx[u], idx[u]] += wij
                if v in idx:
                    A[idx[u], idx[v]] -= wij
                else:
                    B[idx[u]] += wij * P[v]
    P[inner] = np.linalg.solve(A, B)
    return P


def _tutte_balanced(n, E, outer, iters=60):
    """Tutte's embedding with positive edge weights (crossing-free for every choice of
    positive weights, by Tutte's theorem for 3-connected planar graphs), reweighted to even
    out edge lengths: long edges get larger weights."""
    w = np.ones(len(E))
    P = _tutte_barycentric(n, E, outer, w)
    for _ in range(iters):
        L = np.array([np.linalg.norm(P[i] - P[j]) for i, j in E])
        w = w * np.clip(L / L.mean(), 0.8, 1.25)
        w = np.clip(w / w.mean(), 0.1, 10.0)
        P = _tutte_barycentric(n, E, outer, w)
    return P


def _untangle_refine(P, n, edges, rounds=800):
    """Move the crossing-free drawing P toward the stress-majorization optimum, accepting
    only steps that keep it crossing-free (shrinking the step otherwise)."""
    INF = 10 ** 9
    Dm = np.full((n, n), float(INF))
    np.fill_diagonal(Dm, 0)
    for i, j, _ in edges:
        Dm[i, j] = Dm[j, i] = 1.0
    for k in range(n):
        Dm = np.minimum(Dm, Dm[:, k:k + 1] + Dm[k:k + 1, :])
    Wt = np.divide(1.0, Dm ** 2, out=np.zeros_like(Dm), where=Dm > 0)
    V = -Wt.copy()
    np.fill_diagonal(V, Wt.sum(axis=1))
    Vp = np.linalg.pinv(V)
    X = P / max(np.ptp(P[:, 0]), 1e-9) * Dm.max()
    for _ in range(rounds):
        E_ = np.linalg.norm(X[:, None] - X[None], axis=2)
        Bm = np.where(E_ > 1e-9, -Wt * Dm / np.maximum(E_, 1e-9), 0)
        np.fill_diagonal(Bm, 0)
        np.fill_diagonal(Bm, -Bm.sum(axis=1))
        Y = Vp @ Bm @ X
        t = 1.0
        while t > 1e-5:
            Z = X + t * (Y - X)
            if crossings(Z, edges) == 0:
                X = Z
                break
            t /= 2
        else:
            break
    return X


# ---- Lattice layout (Paper 3, 2026-12-07) ------------------------------------------------
# The walls with at least one non-dotted edge (angle pi/m, m >= 3) are placed on lattice
# points, with straight edges: the square grid by preference, the triangular ("hexagonal")
# lattice when it is strictly better. The other walls go on a circle around the outside.
# All geometric tests (crossings, a vertex on an edge) are exact, in integer lattice
# coordinates: an orientation determinant in the lattice basis has the sign of the Euclidean
# one, since the basis is positively oriented. The cost is a heuristic; the layout carries no
# mathematical content. Deterministic (fixed seeds).

SQUARE_AXIS = {(1, 0), (-1, 0), (0, 1), (0, -1)}
SQUARE_DIAG = {(1, 1), (1, -1), (-1, 1), (-1, -1)}
HEX_UNIT = {(1, 0), (-1, 0), (0, 1), (0, -1), (-1, 1), (1, -1)}   # basis (1,0), (1/2, sqrt3/2)


def _orient(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def _on_segment(p, a, b):
    """p strictly inside the segment ab (exact)."""
    if p == a or p == b or _orient(a, b, p) != 0:
        return False
    return min(a[0], b[0]) <= p[0] <= max(a[0], b[0]) and min(a[1], b[1]) <= p[1] <= max(a[1], b[1])


def _clash(a, b, c, d):
    """Segments ab and cd (no shared endpoint) cross or overlap (exact)."""
    o1, o2, o3, o4 = _orient(a, b, c), _orient(a, b, d), _orient(c, d, a), _orient(c, d, b)
    if o1 * o2 < 0 and o3 * o4 < 0:
        return True
    return _on_segment(c, a, b) or _on_segment(d, a, b) or _on_segment(a, c, d) or _on_segment(b, c, d)


def _edge_cost(delta, lattice):
    if lattice == "square":
        if delta in SQUARE_AXIS:
            return 1.0
        if delta in SQUARE_DIAG:
            return 1.6
        return 4.0 + delta[0] ** 2 + delta[1] ** 2
    if delta in HEX_UNIT:
        return 1.0
    return 4.0 + delta[0] ** 2 + delta[0] * delta[1] + delta[1] ** 2


def _is_unit(delta, lattice):
    return delta in (SQUARE_AXIS | SQUARE_DIAG if lattice == "square" else HEX_UNIT)


def _layout_cost(pos, E, lattice):
    """(crossings and vertices on edges, non-unit edges, heuristic total)."""
    bad = 0
    for x in range(len(E)):
        a, b = E[x]
        for p, q in pos.items():
            if p not in (a, b) and _on_segment(q, pos[a], pos[b]):
                bad += 1
        for y in range(x + 1, len(E)):
            c, d = E[y]
            if len({a, b, c, d}) == 4 and _clash(pos[a], pos[b], pos[c], pos[d]):
                bad += 1
    long_ = 0
    tot = 0.0
    for a, b in E:
        dl = (pos[b][0] - pos[a][0], pos[b][1] - pos[a][1])
        long_ += not _is_unit(dl, lattice)
        tot += _edge_cost(dl, lattice)
    xs = [p[0] for p in pos.values()]
    ys = [p[1] for p in pos.values()]
    tot += 0.05 * (max(xs) - min(xs) + 1) * (max(ys) - min(ys) + 1)
    return bad, long_, tot


def _anneal(V, E, lattice, seed, steps):
    rng = np.random.default_rng(seed)
    adj = {v: [] for v in V}
    for a, b in E:
        adj[a].append(b)
        adj[b].append(a)
    units = sorted(SQUARE_AXIS) + sorted(SQUARE_DIAG) if lattice == "square" else sorted(HEX_UNIT)
    # greedy start: breadth first from a vertex of largest degree, each new vertex on the
    # free unit neighbour of a placed neighbour that is cheapest so far
    order, seen = [], set()
    for s in sorted(V, key=lambda v: (-len(adj[v]), v)):
        if s in seen:
            continue
        queue = [s]
        seen.add(s)
        while queue:
            v = queue.pop(0)
            order.append(v)
            for w in sorted(adj[v], key=lambda w: -len(adj[w])):
                if w not in seen:
                    seen.add(w)
                    queue.append(w)
    pos = {}
    for v in order:
        placed = [w for w in adj[v] if w in pos]
        if not pos:
            pos[v] = (0, 0)
            continue
        if not placed:          # a new component: to the right of what is placed
            pos[v] = (max(p[0] for p in pos.values()) + 3, 0)
            continue
        taken = set(pos.values())
        cands = {(pos[w][0] + dx * r, pos[w][1] + dy * r) for w in placed for dx, dy in units
                 for r in (1, 2)} - taken
        best = None
        for c in sorted(cands):
            trial = dict(pos)
            trial[v] = c
            sub = [(a, b) for a, b in E if a in trial and b in trial]
            cost = _layout_cost(trial, sub, lattice)
            key = (cost[0], cost[1], cost[2] + 0.01 * float(rng.random()))
            if best is None or key < best[0]:
                best = (key, c)
        pos[v] = best[1]
    cur = _layout_cost(pos, E, lattice)
    best = (cur, dict(pos))
    T0 = 2.0
    for t in range(steps):
        T = T0 * (1 - t / steps) + 0.02
        v = V[int(rng.integers(len(V)))]
        if adj[v] and rng.random() < 0.8:
            w = adj[v][int(rng.integers(len(adj[v])))]
            dx, dy = units[int(rng.integers(len(units)))]
            r = 1 if rng.random() < 0.8 else 2
            new = (pos[w][0] + dx * r, pos[w][1] + dy * r)
        else:
            dx, dy = units[int(rng.integers(len(units)))]
            new = (pos[v][0] + dx, pos[v][1] + dy)
        trial = dict(pos)
        occ = [u for u, p in pos.items() if p == new]
        if occ:
            if occ[0] == v:
                continue
            trial[occ[0]] = pos[v]          # swap
        trial[v] = new
        c = _layout_cost(trial, E, lattice)
        f = lambda z: 1000 * z[0] + 20 * z[1] + z[2]  # noqa: E731
        if f(c) <= f(cur) or rng.random() < np.exp((f(cur) - f(c)) / T):
            pos, cur = trial, c
            if c < best[0]:
                best = (c, dict(pos))
    return best


def lattice_layout(n, edges):
    """Positions (floats, Euclidean) of all n walls: the walls with a non-dotted edge on the
    square grid (or the triangular lattice if strictly better), the others on a circle."""
    E = sorted({(min(i, j), max(i, j)) for i, j, w in edges if w != 1})
    V = sorted({v for e in E for v in e})
    pts = {}
    lattice = "square"
    if V:
        steps = 4000 if len(V) <= 10 else 12000
        res = {}
        for lat in ("square", "hex"):
            res[lat] = min((_anneal(V, E, lat, seed, steps) for seed in range(4)),
                           key=lambda r: r[0])
        lattice = "square" if res["square"][0][:2] <= res["hex"][0][:2] else "hex"
        grid = res[lattice][1]
        for v, (a, b) in grid.items():
            pts[v] = (a + 0.5 * b, b * np.sqrt(3) / 2) if lattice == "hex" else (float(a), float(b))
    rest = [v for v in range(n) if v not in pts]
    if pts:
        cx = (max(p[0] for p in pts.values()) + min(p[0] for p in pts.values())) / 2
        cy = (max(p[1] for p in pts.values()) + min(p[1] for p in pts.values())) / 2
        rad = max(np.hypot(p[0] - cx, p[1] - cy) for p in pts.values()) + 1.2
    else:
        cx = cy = 0.0
        rad = max(1.0, len(rest) / (2 * np.pi) * 1.2)
    if rest:
        dot = {v: [] for v in rest}
        for i, j, w in edges:
            if w == 1:
                for u, x in ((i, j), (j, i)):
                    if u in dot and x in pts:
                        dot[u].append(x)

        def ang(v):
            if not dot[v]:
                return (1, 0.0, v)
            mx = sum(pts[x][0] for x in dot[v]) / len(dot[v]) - cx
            my = sum(pts[x][1] for x in dot[v]) / len(dot[v]) - cy
            return (0, float(np.arctan2(my, mx)) % (2 * np.pi), v)
        ordered = sorted(rest, key=ang)
        a0 = ang(ordered[0])[1]
        m = len(ordered)
        for t, v in enumerate(ordered):
            th = a0 + 2 * np.pi * t / m
            pts[v] = (cx + rad * np.cos(th), cy + rad * np.sin(th))
    P = np.array([pts[v] for v in range(n)], dtype=float)
    return P, lattice


def _bezier(P0, P3, bend, steps=40):
    """Points of TikZ's 'to[bend left=bend]' (looseness 1) from P0 to P3 (bend < 0: right)."""
    d = P3 - P0
    L = float(np.hypot(*d))
    th = np.arctan2(d[1], d[0])
    t1 = th + np.radians(bend)
    t2 = th + np.pi - np.radians(bend)
    P1 = P0 + 0.3915 * L * np.array([np.cos(t1), np.sin(t1)])
    P2 = P3 + 0.3915 * L * np.array([np.cos(t2), np.sin(t2)])
    t = np.linspace(0, 1, steps)[:, None]
    return (1 - t) ** 3 * P0 + 3 * (1 - t) ** 2 * t * P1 + 3 * (1 - t) * t ** 2 * P2 + t ** 3 * P3


def _seg_dist(Q, A, B):
    """Distance from each point of Q to the segment AB."""
    d = B - A
    t = np.clip(((Q - A) @ d) / max(float(d @ d), 1e-12), 0, 1)
    return np.hypot(*(Q - (A + t[:, None] * d)).T)


def _dotted_bend(P, i, j, edges, clear=0.14):
    """The smallest bend (degrees; 0 = straight) for which the dotted edge ij keeps a
    distance > clear (cm) from every other vertex and does not run along a solid edge."""
    others = np.array([P[v] for v in range(len(P)) if v not in (i, j)])
    solid = [(a, b) for a, b, w in edges if w != 1]
    for bend in (0, 12, -12, 22, -22, 32, -32, 45, -45):
        C = _bezier(P[i], P[j], bend)
        inner = C[3:-3]
        if len(others) and np.min(np.hypot(*(inner[:, None, :] - others[None, :, :]).transpose(2, 0, 1))) <= clear:
            continue
        if any(np.mean(_seg_dist(inner, P[a], P[b]) < 0.05) > 0.3 for a, b in solid):
            continue
        return bend
    return 0


def tikz_lattice(n, edges, width):
    """Standard Coxeter diagram (no edge = pi/2, plain = pi/3, label m = pi/m, dotted =
    ultraparallel) in the lattice layout; dotted edges are drawn first, under the others."""
    P, lattice = lattice_layout(n, edges)
    span = max(np.ptp(P[:, 0]), np.ptp(P[:, 1]), 1e-9)
    P = P * min(0.9, width / span)
    out = [r"\begin{tikzpicture}[v/.style={circle,draw,fill=white,inner sep=0pt,minimum size=5pt}]"]
    for i, j, w in edges:
        if w == 1:
            bend = _dotted_bend(P, i, j, edges)
            how = "--" if bend == 0 else f"to[bend {'left' if bend > 0 else 'right'}={abs(bend)}]"
            out.append(rf"\draw[densely dotted,gray!70] ({P[i,0]:.2f},{P[i,1]:.2f}) {how} ({P[j,0]:.2f},{P[j,1]:.2f});")
    for i, j, w in edges:
        a, b = f"({P[i,0]:.2f},{P[i,1]:.2f})", f"({P[j,0]:.2f},{P[j,1]:.2f})"
        if w == 0:
            out.append(rf"\draw[line width=1.6pt] {a} -- {b};")
        elif w == 3:
            out.append(rf"\draw {a} -- {b};")
        elif w >= 4:
            out.append(rf"\draw {a} -- node[fill=white,inner sep=0.5pt,font=\scriptsize] {{{w}}} {b};")
    for i in range(n):
        out.append(rf"\node[v] at ({P[i,0]:.2f},{P[i,1]:.2f}) {{}};")
    out.append(r"\end{tikzpicture}")
    return "\n".join(out), lattice


LATTICES = []   # (caption, lattice) of each drawn diagram, reported on stdout

CONV_NEW = [
    "Every polytope is compact, so no two mirrors are parallel. We draw the standard Coxeter",
    "diagram: a vertex for each wall; no edge for orthogonal mirrors; a plain edge for the",
    "angle $\\pi/3$; an edge labelled~$m$ for $\\pi/m$, $m\\ge4$; a dotted edge for",
    "ultraparallel mirrors. The walls that meet another wall at an angle $\\pi/m$ with $m\\ge3$",
    "are placed on a square grid (or a triangular lattice), the others on a circle around it,",
    "and the dotted edges are drawn underneath the others. Each caption gives $d$, $k$, the",
    "rank $3+k$ and the number of walls; every diagram is computed exactly from the roots of",
    "the chamber found by our own programs (Section~\\ref{sec:d1-checks}).",
    "",
]


def fmt_d(D, a, b):
    g = GEN[D]
    if b == 0:
        return str(a)
    t = (g if b == 1 else (f"-{g}" if b == -1 else f"{b}{g}"))
    if a == 0:
        return t
    return f"{a}{'+' if b > 0 else ''}{t}"


def collect(fields=None):
    items = []
    for D in (fields or FIELDS):
        ours = {}
        p = ROOT / "logs/vn13.jsonl"
        if D == 13 and p.exists():
            for line in open(p):
                r = json.loads(line)
                if r["status"] == "reflective":
                    ours[(tuple(r["d"]), r["k"])] = r["graph"]
        p = ROOT / "data/d1_fast_13.jsonl"
        if D == 13 and p.exists():
            # chambers of the diagonal fast path (zphi/vinbergdiag.py) not covered by vn13
            from zphi.ring import get_ring
            from zphi.vinbergn import coxiter_graph
            R = get_ring(13)
            for line in open(p):
                r = json.loads(line)
                key = (tuple(r["d"]), r["k"])
                if r["status"] == "reflective" and r["k"] >= 1 and key not in ours:
                    n = 3 + r["k"]
                    G = [[(-R(*r["d"]) if i == j == 0 else (R.one if i == j else R.zero))
                          for j in range(n)] for i in range(n)]
                    ours[key] = coxiter_graph(G, [[R(*x) for x in v] for v in r["roots"]])
        if NEW:
            # companion papers: every diagram is computed exactly (coxiter_graph) from our own
            # chamber -- the diagonal fast path (data/d1_fast_{D}.jsonl) -- never read from
            # AlVin's graph file (Paper 3 review)
            from zphi.ring import get_ring
            from zphi.vinbergn import coxiter_graph
            R = get_ring(D)
            ours = {}
            for line in open(ROOT / f"data/d1_fast_{D}.jsonl"):
                r = json.loads(line)
                if r["status"] == "reflective" and r["k"] >= 1:
                    n = 3 + r["k"]
                    G = [[(-R(*r["d"]) if i == j == 0 else (R.one if i == j else R.zero))
                          for j in range(n)] for i in range(n)]
                    ours[(tuple(r["d"]), r["k"])] = coxiter_graph(G, [[R(*x) for x in v] for v in r["roots"]])
        for f in sorted((ROOT / f"data/d1_graphs_{D}").glob("*.coxiter")):
            a, b, k = map(int, re.match(r"d(-?\d+)_(-?\d+)_k(\d+)", f.stem).groups())
            if k < 1:
                continue
            if NEW:
                assert ((a, b), k) in ours, (D, a, b, k)  # every AlVin step has a fast-path chamber
            src = "AlVin"
            text = f.read_text()
            if (a, b) in [x[0] for x in ours] and ((a, b), k) in ours:
                text, src = ours[((a, b), k)], "ours"
            n, edges = parse(text)
            items.append(dict(D=D, a=a, b=b, k=k, n=n, edges=edges, src=src, eps=False))
        # Z[sqrt3]: the series <-d,1,1> + <eps>^k (tools/d1_diagonal.py 3 --eps); each chamber
        # was confirmed by the general implementation up to congruence (data/d1_eps_check_3.jsonl)
        same = {}
        p = ROOT / f"data/d1_eps_pairs_{D}.json"
        if p.exists():
            for c in json.load(open(p))["cross"]:
                if c["congruent"]:
                    same[(tuple(c["eps"]), c["k"])] = tuple(c["one"])
        epsours = {}
        if NEW and (ROOT / f"data/d1_eps_check_{D}.jsonl").exists():
            # epsilon series: the general implementation's chamber (zphi/vinbergn.py)
            from zphi.ring import get_ring
            from zphi.vinbergn import coxiter_graph
            R = get_ring(D)
            for line in open(ROOT / f"data/d1_eps_check_{D}.jsonl"):
                r = json.loads(line)
                if r.get("status") == "reflective" and r.get("ours_roots"):
                    n = 3 + r["k"]
                    diag = [-R(*r["d"]), R.one, R.one] + [R(*r["summand"])] * r["k"]
                    G = [[diag[i] if i == j else R.zero for j in range(n)] for i in range(n)]
                    epsours[(tuple(r["d"]), r["k"])] = coxiter_graph(
                        G, [[R(*x) for x in v] for v in r["ours_roots"]])
        for f in sorted((ROOT / f"data/d1_graphs_{D}_eps").glob("*.coxiter")):
            a, b, k = map(int, re.match(r"d(-?\d+)_(-?\d+)_k(\d+)", f.stem).groups())
            n, edges = parse(f.read_text())
            if NEW:
                assert ((a, b), k) in epsours, (D, a, b, k)
                n, edges = parse(epsours[((a, b), k)])
            items.append(dict(D=D, a=a, b=b, k=k, n=n, edges=edges, src=("ours" if NEW else "AlVin"), eps=True,
                              same=same.get(((a, b), k))))
    items.sort(key=lambda x: (x["D"], x["eps"], -x["b"], x["a"], x["k"]))
    return items


def neg(D, a, b):
    t = fmt_d(D, a, b)
    return "-" + t if (a == 0 or b == 0) else f"-({t})"


def status_table(items, nov):
    """The known/new column (data/d2_novelty.json, tools/d2_novelty.py) as a table."""
    W = {"lattice": "lattice known", "polytope": "polytope known", "duplicate": "isometric to",
         "new": r"\textbf{new}", "unchecked": r"not yet compared with"}
    rows, last = [], None
    for x in sorted(items, key=lambda x: (FIELDS.index(x["D"]), x["eps"], -x["b"], x["a"], x["k"])):
        r = nov[(x["D"], "eps" if x["eps"] else "one", x["a"], x["b"], x["k"])]
        lat = rf"$\langle{neg(x['D'], x['a'], x['b'])},1,1\rangle"
        lat += (r"\oplus\langle\varepsilon\rangle$" if x["eps"] else "$")
        st = W[r["status"]]
        if r["status"] in ("lattice", "polytope", "unchecked"):
            if r["status"] == "polytope" and r.get("same"):
                st += r": the chamber of $\langle-\sqrt3,1,1,1\rangle$"
            st += r" \cite" + (f"[{r['loc']}]" if r["loc"] else "") + "{" + r["cite"] + "}"
            for key, loc in r.get("also", []):
                st += r", \cite" + (f"[{loc}]" if loc else "") + "{" + key + "}"
        elif r["status"] == "duplicate":
            sd = r["same"]["d"]
            st += rf" $\langle{neg(x['D'], *sd)},1,1,1\rangle$"
        if x["D"] != last:
            if last is not None:
                rows.append(r"\midrule")
            rows.append(rf"\multicolumn{{5}}{{@{{}}l}}{{over ${RING[x['D']]}$}}\\[1pt]")
            last = x["D"]
        rows.append(rf"{lat} & ${x['k']}$ & ${2 + x['k']}$ & ${x['n']}$ & {st}\\")
    head = [r"\toprule", r"$L$ & $k$ & $n$ & walls & status\\", r"\midrule"]
    cap = [r"\caption{The reflective $L_k$, $k\ge1$: dimension $n=2+k$, number of walls,",
           r"and whether the lattice or its chamber is known.}\label{tab:d1-novelty}\\"]
    if NEW:
        heads = cap + head + [r"\endfirsthead", r"\caption[]{(continued)}\\"] + head + [r"\endhead"]
    else:
        heads = cap + head + [r"\endhead"]
    return [r"{\footnotesize", r"\begin{longtable}{@{}lccr>{\raggedright\arraybackslash}p{0.42\textwidth}@{}}"
            ] + heads + rows + [r"\bottomrule", r"\end{longtable}}"]


def main():
    items = collect()
    nov = {(r["D"], r["series"], r["d"][0], r["d"][1], r["k"]): r
           for r in json.load(open(ROOT / "data/d2_novelty.json"))}
    assert all((x["D"], "eps" if x["eps"] else "one", x["a"], x["b"], x["k"]) in nov for x in items)
    out = [
        "% Generated by tools/d1_tikz.py from data/d1_graphs_{D}/ (and logs/vn13.jsonl, data/d1_fast_13.jsonl, data/d2_novelty.json); do not edit.",
        r"\subsection{Coxeter diagrams}\label{sec:d1-diagrams}",
        "Table~\\ref{tab:d1-novelty} lists every reflective $L_k$ with $k\\ge1$ and whether it is",
        "known (Section~\\ref{sec:higher-known}): the lattice is stated to be reflective in a",
        "source, or its chamber is a polytope of a published classification, or the lattice is",
        "isometric to another one in the table. We give the Coxeter diagrams of the new ones",
        (("only, and of the chamber not yet compared with a classification; the roots of every"
          if any(v["status"] == "unchecked" for v in nov.values()) else "only; the roots of every")
         + " chamber are in the supplement (Section~\\ref{sec:d1-roots})." if NEW else
         "only; the roots of every chamber are in Section~\\ref{sec:d1-roots}."),
        "",
    ] + status_table(items, nov) + [
        "",
    ] + (CONV_NEW if NEW else [
        "No two mirrors are parallel, since every polytope is compact. Two conventions are used.",
        "",
        "\\emph{Rank $4$ ($k=1$).} The chamber is a compact acute-angled polyhedron, so two of",
        "its faces are adjacent exactly when their mirrors meet. We draw the dual polyhedron:",
        "a vertex for each wall, an edge for each pair of adjacent faces, plain for a right",
        "dihedral angle and labelled~$m$ for the angle $\\pi/m$, $m\\ge3$; walls not joined are",
        "ultraparallel. The drawing is planar and its triangular faces are the vertices of the",
        "polyhedron (triples of walls at angles $\\pi/p,\\pi/q,\\pi/r$ with $1/p+1/q+1/r>1$; for",
        "each diagram we check that these form a triangulated sphere).",
        "",
        "\\emph{Rank $\\ge5$.} The standard Coxeter diagram: no edge means orthogonal mirrors; a",
        "plain edge, angle $\\pi/3$; an edge labelled~$m$, angle $\\pi/m$; a dotted edge,",
        "ultraparallel mirrors. Each caption gives $d$, $k$, the rank $3+k$ and the number of walls"
        + (", and in brackets the program whose chamber is drawn (AlVin, or our own"
           " implementation; the two agree up to units or congruence, Section~\\ref{sec:d1-checks})."
           if NEW else "."),
        "",
    ])
    for D in FIELDS:
        # User (2026-11-30): diagrams only for the new examples (D2)
        group = [x for x in items if x["D"] == D
                 and nov[(D, "eps" if x["eps"] else "one", x["a"], x["b"], x["k"])]["status"]
                 in ("new", "unchecked")]
        if not group:
            continue
        ring = RING[D]
        out.append(rf"\subsubsection*{{Over ${ring}$}}\leavevmode\par\smallskip")
        if not NEW:
            out.append(r"\emph{Legend.} $k=1$ (rank $4$): dual polyhedron; a vertex per wall, a plain "
                   r"edge for a right dihedral angle, an edge labelled $m$ for $\pi/m$ ($m\ge3$). "
                   r"$k\ge2$: Coxeter diagram; no edge for orthogonal mirrors, a plain edge for "
                   r"$\pi/3$, label $m$ for $\pi/m$, dotted for ultraparallel mirrors.\par\smallskip")
        if D == 13 and not NEW:
            nv = sum(1 for x in group if x["src"] == "ours")
            out.append(
                "These diagrams are those of the chambers found by our own implementation "
                "(the general implementation, or the diagonal fast path of Section~\\ref{sec:d1-checks}) where it has finished" + (f" ({nv} of {len(group)}; the diagram marked [AlVin] is "
                "\\textbf{unverified})" if nv < len(group) else "")
                + ("." if NEW else "; AlVin's polytopes over this ring may belong to a reflection subgroup "
                   "(Section~\\ref{sec:zsqrt13}).") if nv else
                "\\textbf{Unverified:} these are AlVin's polytopes, which over this ring may "
                "belong to a proper reflection subgroup (DISCREPANCIES~\\#7); the chamber check "
                "by our own implementation is running.")
            out.append("")
        col = 0
        for x in group:
            cap = (f"$d={fmt_d(D, x['a'], x['b'])}$, $k={x['k']}$ (rank ${3 + x['k']}$), "
                   f"{x['n']} walls" + ("" if (D == 5 and not NEW) or NEW else f" [{x['src']}]"))
            if x["eps"]:
                cap = (r"$\langle-d,1,1\rangle\oplus\langle\varepsilon\rangle^{k}$, " + cap
                       + ("" if not x["same"] else
                          rf"; congruent to $d={fmt_d(D, *x['same'])}$, $k={x['k']}$ above"))
            wide = x["n"] > 12
            if wide and col:
                out.append(r"\par\medskip")
                col = 0
            w = r"\textwidth" if wide else r"0.48\textwidth"
            out.append(r"\noindent\begin{minipage}[b]{" + w + r"}\centering")
            if NEW:
                pic, lat = tikz_lattice(x["n"], x["edges"], 11.5 if wide else 5.6)
                out.append(pic)
                LATTICES.append((cap, lat))
            elif x["k"] == 1:
                P = polyhedron_layout(x["n"], x["edges"])
                assert P is not None, "rank-4 graph is not a triangulated sphere"
                A = alt_edges(x["n"], x["edges"])
                assert crossings(P, A) == 0
                out.append(tikz(x["n"], A, P, dual=True))
            else:
                out.append(tikz(x["n"], x["edges"]))
            out.append(r"\par\smallskip{\small " + cap + r"}\end{minipage}")
            if wide:
                out.append(r"\par\medskip")
            elif col == 0:
                out.append(r"\hfill")
                col = 1
            else:
                out.append(r"\par\medskip")
                col = 0
        if col:
            out.append(r"\par\medskip")
    OUT.write_text("\n".join(out) + "\n")
    for cap, lat in LATTICES:
        print(lat, cap)
    print(f"{len(items)} diagrams -> {OUT}")


if __name__ == "__main__":
    main()
