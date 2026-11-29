"""Re-verify every certificate of the candidate run with the current checkers.

    python tools/verify_all.py D [workers]

Final status per candidate = the last pass that decided it (checkpoints/cand/<D>/ then
pass2, pass3, ... in order). Reflective: check_polygon on the stored cyclic roots.
Non-reflective: check_nonreflective on the stored certificate. Writes
data/cand_final_<D>.json with the final status and the re-check result of every
locally simple candidate.

Progress: one line per candidate on stderr (n/total, kind, status, re-check result, seconds,
ETA), slowest first in the final summary. Each result is appended to
checkpoints/verify/<D>.jsonl as it arrives; a rerun skips candidates already there whose
record (status, certificate) is unchanged, so an interrupted run resumes. --fresh ignores
the resume file."""
import glob
import json
import os
import re
import sys
import time
import hashlib
from collections import Counter
from multiprocessing import Pool

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)

from zphi.ring import get_ring, from_json  # noqa: E402
from zphi.vinberg import check_polygon  # noqa: E402
from zphi.nonrefl import check_nonreflective  # noqa: E402

D = int(sys.argv[1]) if len(sys.argv) > 1 else 2


def final_records(D):
    ck = os.path.join(ROOT, "checkpoints", "cand", str(D))
    dirs = [ck] + sorted((d for d in glob.glob(os.path.join(ck, "pass*")) if os.path.isdir(d)),
                         key=lambda d: int(re.sub(r"\D", "", os.path.basename(d)) or 0))
    final = {}
    for d in dirs:
        for f in sorted(glob.glob(os.path.join(d, "*.jsonl"))):
            for line in open(f):
                r = json.loads(line)
                k = (r["kind"], json.dumps(r["key"]), r["li"])
                if k not in final or r["status"] in ("reflective", "nonreflective") \
                        or final[k]["status"] not in ("reflective", "nonreflective"):
                    final[k] = r
    return final


def _digest(r):
    """Identifies the certified content, so a changed certificate is re-checked."""
    body = json.dumps([r["status"], r["gram"], r.get("roots"), r.get("cert")], sort_keys=True)
    return hashlib.sha256(body.encode()).hexdigest()[:16]


def check(r):
    t0 = time.time()
    R = get_ring(D)
    G = [[from_json(R, x) for x in row] for row in r["gram"]]
    st = r["status"]
    try:
        if st == "reflective":
            ok = check_polygon(G, [[from_json(R, x) for x in v] for v in r["roots"]])["ok"]
        elif st == "nonreflective":
            ok = check_nonreflective(G, r["cert"])["ok"]
        else:
            ok = None
    except Exception as ex:          # recorded, never hidden
        ok = f"exception {ex!r}"
    return {"kind": r["kind"], "key": r["key"], "li": r["li"], "status": st, "recheck": ok,
            "digest": _digest(r), "sec": round(time.time() - t0, 2)}


def main():
    workers = int(sys.argv[2]) if len(sys.argv) > 2 else os.cpu_count()
    final = final_records(D)
    recs = list(final.values())
    ckd = os.path.join(ROOT, "checkpoints", "verify")
    os.makedirs(ckd, exist_ok=True)
    resume = os.path.join(ckd, f"{D}.jsonl")
    done = {}
    if os.path.exists(resume) and "--fresh" not in sys.argv:
        for line in open(resume):
            o = json.loads(line)
            done[(o["kind"], json.dumps(o["key"]), o["li"], o["digest"])] = o
    out, todo = [], []
    for r in recs:
        o = done.get((r["kind"], json.dumps(r["key"]), r["li"], _digest(r)))
        (out.append(o) if o else todo.append(r))
    # the slow non-reflectivity checks first, so the ETA is pessimistic rather than optimistic
    todo.sort(key=lambda r: r["status"] != "nonreflective")
    n0, N = len(out), len(recs)
    print(f"verify D={D}: {N} candidates, {n0} already checked, {len(todo)} to do, "
          f"{workers} workers", file=sys.stderr, flush=True)
    t0 = time.time()
    with Pool(workers) as p, open(resume, "a") as f:
        for k, o in enumerate(p.imap_unordered(check, todo, chunksize=1), 1):
            f.write(json.dumps(o) + "\n")
            f.flush()
            out.append(o)
            el = time.time() - t0
            eta = el / k * (len(todo) - k)
            print(f"{n0 + k}/{N} {o['kind']} {json.dumps(o['key'])} {o['li']} "
                  f"{o['status']}:{o['recheck']} {o['sec']}s  elapsed {el / 60:.1f}m "
                  f"eta {eta / 60:.0f}m", file=sys.stderr, flush=True)
    summ = {"n": len(out), "status": dict(Counter(o["status"] for o in out)),
            "recheck": dict(Counter(f'{o["status"]}:{o["recheck"]}' for o in out))}
    json.dump({"summary": summ, "candidates": out},
              open(os.path.join(ROOT, "data", f"cand_final_{D}.json"), "w"))
    slow = sorted(out, key=lambda o: -o.get("sec", 0))[:5]
    summ["slowest_sec"] = [[o["kind"], o["status"], o.get("sec")] for o in slow]
    print(json.dumps(summ))


if __name__ == "__main__":
    main()
