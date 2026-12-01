"""Q10 diagnosis: rerun the boundary walk (zphi/walk.py) on the two undetermined Q(sqrt13)
candidates with a log per corner (time, angle pi/m, side length, root norms) and a log of the
ray progress inside next_corner. Decides nothing by itself; a closed walk or a translation is
still checked by check_polygon / check_nonreflective, as in tools/run_candidates.py.

Usage: caffeinate -i nice -n 19 tools/memcap.sh 4000 .venv/bin/python tools/q10_diagnose.py
       {short_pair|short_edge} [seconds]
Output: logs/q10_<kind>.jsonl (one line per corner, then a final status line).
"""
import json
import os
import signal
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, "tools"))

from zphi.configs import build  # noqa: E402
from zphi.lattices import primitive_gram, vertex_pairs  # noqa: E402
from zphi.linalg import inv, mat_vec, bil, gram_of  # noqa: E402
from zphi.ring import from_json, get_ring  # noqa: E402
from zphi.run_lattices import records  # noqa: E402
from zphi import walk as W  # noqa: E402
from zphi.vinberg import vertex_vector, check_polygon  # noqa: E402
from zphi.nonrefl import check_nonreflective  # noqa: E402

KEYS = {"short_pair": [[1, 0], [2, 1], [0, 0], [0, 0], [1, 0], [31, 22], [2, 0]],
        "short_edge": [[1, 0], [1, 0], [0, 0], [0, 0], [1, 0], [23, 17]]}
D = 13
kind = sys.argv[1]
LIMIT = int(sys.argv[2]) if len(sys.argv) > 2 else 1800
OUT = os.path.join(ROOT, f"logs/q10_{kind}.jsonl")
T0 = time.time()


def log(rec):
    rec["t"] = round(time.time() - T0, 1)
    print(json.dumps(rec), flush=True)
    with open(OUT, "a") as f:
        f.write(json.dumps(rec) + "\n")


class _Timeout(BaseException):
    pass


def main():
    R = get_ring(D)
    rec = next(r for r in records(D, kind) if r["key"] == KEYS[kind])
    L = rec["lattices"][0]
    key = tuple(from_json(R, x) for x in KEYS[kind])
    cfg = build(kind, key)
    Mb = [[from_json(R, x) for x in row] for row in L["basis"]]
    GM, _ = primitive_gram(gram_of(cfg.G, Mb))
    Minv = inv(Mb)
    rts = [mat_vec(Minv, r) for r in cfg.roots]
    pairs = list(vertex_pairs(kind, len(cfg.roots)))
    good = [p for p, (m, c) in zip(pairs, L["vertices"]) if m == c]
    i, j = good[0]
    orient = next((rts[k] for k in range(len(rts)) if k not in (i, j)
                   and not bil(GM, rts[k], vertex_vector(GM, rts[i], rts[j])).is_zero()), None)
    v0 = vertex_vector(GM, rts[i], rts[j])
    if orient is not None and bil(GM, orient, v0).sign() > 0:
        v0 = [-c for c in v0]
    log({"event": "start", "kind": kind, "gram": [[e.to_json() for e in row] for row in GM],
         "roots": [[x.to_json() for x in r] for r in rts], "start_pair": [i, j],
         "good_pairs": good, "limit": LIMIT})

    orig = W.next_corner
    state = {"n": 0}

    def traced(G, a, b, v, cache=None, **kw):
        t = time.time()
        W._TRACE[:] = [t]
        out = orig(G, a, b, v, cache, **kw)
        state["n"] += 1
        if out is None:
            log({"event": "corner", "n": state["n"], "result": "none (long side)",
                 "secs": round(time.time() - t, 1)})
        else:
            # cosh^2 of the side length |v w|: (v.w)^2 / (v.v w.w), float of the id embedding
            vw, vv, ww = bil(G, v, out["v"]), bil(G, v, v), bil(G, out["v"], out["v"])
            c2 = (vw * vw / (vv * ww))
            c2f = float(c2)
            log({"event": "corner", "n": state["n"], "m": out["m"],
                 "side_cosh2": c2f, "norm_c": bil(G, out["b"], out["b"]).to_json(),
                 "root": [x.to_json() for x in out["b"]], "secs": round(time.time() - t, 1)})
        return out

    W.next_corner = traced

    def alarm(s, f):
        raise _Timeout()
    signal.signal(signal.SIGALRM, alarm)
    signal.alarm(LIMIT)
    try:
        cs = W.boundary_walk(GM, rts[i], rts[j], v0, max_corners=400)
        st = cs["status"]
        res = {"event": "end", "status": st, "corners": cs.get("corners")}
        if st == "closed":
            c = check_polygon(GM, cs["roots"])
            res["check_polygon"] = c["ok"]
            res["roots"] = [[x.to_json() for x in r] for r in cs["roots"]]
        elif st == "translation":
            c = check_nonreflective(GM, cs["cert"])
            res["check_nonreflective"] = c["ok"]
            res["cert"] = cs["cert"]
        else:
            res["reason"] = cs.get("reason")
        log(res)
    except _Timeout:
        log({"event": "end", "status": "timeout", "corners": state["n"]})


if __name__ == "__main__":
    main()
