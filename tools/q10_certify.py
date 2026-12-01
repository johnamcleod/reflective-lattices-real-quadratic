"""Q10: decide the two undetermined Q(sqrt13) candidates (OPEN_QUESTIONS Q10).

The boundary walk (zphi/walk.py) on each candidate finds, within a few minutes, an isometry g
of L with tr g > 3 mapping the first corner of the chamber onto a later one (diagnosis:
tools/q10_diagnose.py, logs/q10_<kind>.jsonl). The earlier runs ran out of time inside the
exact check of that certificate (zphi/nonrefl.check_nonreflective), not in the walk. This
script runs the walk, saves the certificate (data/q10_<kind>_cert.json) before checking it,
then runs check_nonreflective with no time limit. Every 10 minutes it writes the Python stack
to the log (faulthandler), to show where the check spends its time.

Usage: caffeinate -i nice -n 19 tools/memcap.sh 4000 .venv/bin/python tools/q10_certify.py
       {short_pair|short_edge}
Output: data/q10_<kind>_cert.json, data/q10_<kind>_result.json, logs/q10_certify_<kind>.log
"""
import faulthandler
import json
import os
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)

from zphi.configs import build  # noqa: E402
from zphi.lattices import primitive_gram, vertex_pairs  # noqa: E402
from zphi.linalg import inv, mat_vec, bil, gram_of  # noqa: E402
from zphi.ring import from_json, get_ring  # noqa: E402
from zphi.run_lattices import records  # noqa: E402
from zphi.walk import boundary_walk  # noqa: E402
from zphi.vinberg import vertex_vector, check_polygon  # noqa: E402
from zphi.nonrefl import check_nonreflective  # noqa: E402

KEYS = {"short_pair": [[1, 0], [2, 1], [0, 0], [0, 0], [1, 0], [31, 22], [2, 0]],
        "short_edge": [[1, 0], [1, 0], [0, 0], [0, 0], [1, 0], [23, 17]]}
D = 13


def main():
    kind = sys.argv[1]
    logf = open(os.path.join(ROOT, f"logs/q10_certify_{kind}.log"), "a")
    faulthandler.dump_traceback_later(600, repeat=True, file=logf)
    t0 = time.time()

    def log(msg):
        logf.write(f"[{time.time() - t0:8.1f}s] {msg}\n")
        logf.flush()

    R = get_ring(D)
    rec = next(r for r in records(D, kind) if r["key"] == KEYS[kind])
    L = rec["lattices"][0]
    cfg = build(kind, tuple(from_json(R, x) for x in KEYS[kind]))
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
    gram = [[e.to_json() for e in row] for row in GM]
    log(f"start {kind}; walk")
    cs = boundary_walk(GM, rts[i], rts[j], v0, max_corners=400)
    log(f"walk: {cs['status']} after {cs.get('corners')} corners")
    out = {"kind": kind, "key": KEYS[kind], "gram": gram, "walk_status": cs["status"],
           "corners": cs.get("corners"), "roots": [[x.to_json() for x in r] for r in cs["roots"]]}
    if cs["status"] == "translation":
        with open(os.path.join(ROOT, f"data/q10_{kind}_cert.json"), "w") as f:
            json.dump({"gram": gram, "cert": cs["cert"]}, f)
        log("certificate saved; check_nonreflective")
        c = check_nonreflective(GM, cs["cert"])
        out.update(status="nonreflective" if c["ok"] else "nonrefl_cert_failed", check=c)
    elif cs["status"] == "closed":
        c = check_polygon(GM, cs["roots"])
        out.update(status="reflective" if c["ok"] else "certificate_failed", check=c)
    else:
        out.update(status="undetermined")
    out["secs"] = round(time.time() - t0, 1)
    log(f"result {out['status']} {json.dumps(out.get('check'))[:300]}")
    with open(os.path.join(ROOT, f"data/q10_{kind}_result.json"), "w") as f:
        json.dump(out, f)
    faulthandler.cancel_dump_traceback_later()


if __name__ == "__main__":
    main()
