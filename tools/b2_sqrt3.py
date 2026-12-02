"""The pi/4 corners over Z[sqrt3] (Paper 2, referee report 2, M4).

Paper 2 proves: if L is a primitive SSF hyperbolic lattice over Z[sqrt3] with a chamber corner
of angle pi/4, with simple roots r, s there, then L = Lambda_rs (+) O z with no glue, where
Lambda_rs = O r + O s and z generates the orthogonal complement, and either
  (a) r^2/s^2 is 2 or 1/2 modulo unit squares, L is admissible and L ~ <-d, 1, 1>, or
  (b) r^2/s^2 is eps modulo unit squares, L is negative definite at sigma and L ~ P (+) <-d>,
      P = [[1+sqrt3, 1], [1, sqrt3-1]],
where ~ is similarity by 1 or eps. This script checks the conclusion, exactly, at every pi/4
corner of the chambers of the 89 classes: B = (r, s, z) is in GL_3(O) and
B^T G B = c * Lambda0 (+) <z^2> with c a totally positive unit, Lambda0 = [[1,-1],[-1,2]] in
case (a) and [[1+sqrt3,-1],[-1,sqrt3-1]] in case (b) (after naming the roots so that r^2/s^2
is 1/2 resp. eps, and rescaling s by a unit). It writes data/b2_3.json: per class the corner
kind and d = -z^2/c modulo unit squares, and compares (a) with data/diagonal_3.json.

Usage: .venv/bin/python tools/b2_sqrt3.py
"""
import json
import math
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
from zphi.ring import get_ring, from_json, gcd_list, unit_sqrt, sq_normalise  # noqa: E402
from zphi.linalg import det, bil, mat_mul, transpose  # noqa: E402

R = get_ring(3)
EPS, PI, S3 = R(2, 1), R(1, 1), R(0, 1)
L0 = {"a": [[R(1), R(-1)], [R(-1), R(2)]], "b": [[PI, R(-1)], [R(-1), R(-1, 1)]]}


def usq(x):
    """x a unit square?"""
    return x.is_integral() and x.is_unit() and unit_sqrt(x) is not None


def primvec(v):
    den = 1
    for x in v:
        den = den * x.coords()[2] // math.gcd(den, x.coords()[2])
    v = [x * R(den) for x in v]
    g = gcd_list([x for x in v if not x.is_zero()], R)
    return [x / g for x in v]


def cross(u, v):
    return [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]]


def corner(G, r, s):
    rr, ss, rs = bil(G, r, r), bil(G, s, s), bil(G, r, s)
    if rs * rs * R(2) != rr * ss:
        return None                                   # not a pi/4 corner
    q = rr / ss
    if usq(q * R(2)) or usq(q / R(2)):
        kind, target = "a", R(1, 0, 2)                # name the roots so that r^2/s^2 = 1/2
    elif usq(q / EPS) or usq(q * EPS):
        kind, target = "b", EPS                       # ... resp. eps
    else:
        raise AssertionError(f"pi/4 corner with ratio {q}")
    if not usq(q / target):
        r, s, rr, ss = s, r, ss, rr
        q = rr / ss
    u = unit_sqrt(q / target)                          # rescale s by a unit: r^2/s^2 = target
    if (u * bil(G, r, s)).sign() > 0:
        u = -u                                         # keep r.s < 0
    s = [u * x for x in s]
    Gv = [[sum((G[i][j] * v[j] for j in range(3)), R(0)) for i in range(3)] for v in (r, s)]
    z = primvec(cross(Gv[0], Gv[1]))
    B = [[r[i], s[i], z[i]] for i in range(3)]
    assert det(B).is_unit(), "glue: (r, s, z) is not a basis"
    H = mat_mul(mat_mul(transpose(B), G), B)
    c = -H[0][1]
    assert c.is_unit() and c.tpos(), "scale not a totally positive unit"
    assert [[H[i][j] for j in range(2)] for i in range(2)] == [[c * x for x in row] for row in L0[kind]]
    assert H[0][2].is_zero() and H[1][2].is_zero()
    d = sq_normalise(-H[2][2] / c) if (-H[2][2] / c).tpos() else -H[2][2] / c
    return kind, c, d, B


def main():
    data = json.load(open(os.path.join(ROOT, "data", "zsqrt3_rank3.json")))
    out = {}
    for cl in data["classes"]:
        P = cl["polygon"]
        G = [[from_json(R, x) for x in row] for row in cl["gram"]]
        g = gcd_list([x for row in G for x in row], R)
        neg = not g.is_unit()
        if neg:                                         # recorded as sqrt3 * L
            G = [[x / S3 for x in row] for row in G]
        rts = [[from_json(R, x) for x in v] for v in P["roots"]]
        res = [corner(G, rts[i], rts[(i + 1) % len(rts)]) for i in range(len(rts))]
        res = [x for x in res if x is not None]
        if not res:
            continue
        kinds = {x[0] for x in res}
        assert len(kinds) == 1
        kind = kinds.pop()
        assert (kind == "b") == neg, "corner kind and sign at sigma disagree"
        out[cl["representative"]] = {
            "kind": kind, "sigma_negative": neg, "corners": len(res),
            "scale": [x[1].to_json() for x in res], "d": [x[2].to_json() for x in res],
            "basis": [[[y.to_json() for y in row] for row in x[3]] for x in res]}
    # (a) against the diagonal check: every class of kind (a) contains a reflective <-d,1,1>
    diag = json.load(open(os.path.join(ROOT, "data", "diagonal_3.json")))
    dclasses = {x["class"] for x in diag["a"] if x.get("ok")}
    ka = {k for k, v in out.items() if v["kind"] == "a"}
    summary = {"pi4_classes": len(out), "kind_a": len(ka), "kind_b": len(out) - len(ka),
               "kind_a_equals_diagonal_classes": ka == dclasses}
    json.dump({"summary": summary, "classes": out}, open(os.path.join(ROOT, "data", "b2_3.json"), "w"),
              indent=1)
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
