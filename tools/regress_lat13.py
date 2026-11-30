"""Regression (2026-11-30, Paper 2 review): rerun the Z[omega] (D = 13) lattice stage with the
current code (after the (N2)-free refactor, c898ee7) into a scratch checkpoint directory and
compare every configuration's record with the recorded checkpoints of 2026-11-13
(checkpoints/lat/13/<kind>). Timing fields are ignored. Output data/regress_lat13.json.

Usage: caffeinate -i nice -n 19 tools/memcap.sh 4000 .venv/bin/python tools/regress_lat13.py SCRATCH_DIR [kinds]
"""
import glob
import json
import os
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
import zphi.run_lattices as RL  # noqa: E402

OLD = RL.BASE
NEW = sys.argv[1]
KINDS = sys.argv[2].split(",") if len(sys.argv) > 2 else ["short_edge", "short_pair"]


def load(base, kind):
    out = {}
    for f in sorted(glob.glob(os.path.join(base, "13", kind, "chunk_*.jsonl"))):
        for line in open(f):
            r = json.loads(line)
            r = {k: v for k, v in r.items() if k not in ("secs", "time", "elapsed")}
            out[json.dumps(r.get("key"), sort_keys=True)] = r
    return out


res = {}
for kind in KINDS:
    RL.BASE = NEW
    RL.run(13, kind, 2, 100)
    new = load(NEW, kind)
    RL.BASE = OLD
    old = load(OLD, kind)
    diff = [k for k in old if new.get(k) != old[k]] + [k for k in new if k not in old]
    res[kind] = dict(old=len(old), new=len(new), differ=len(diff), first_diffs=diff[:5],
                     summary_new=RL.summary(13, kind) if False else None)
    RL.BASE = NEW
    res[kind]["summary_new"] = RL.summary(13, kind)
    RL.BASE = OLD
    res[kind]["summary_old"] = RL.summary(13, kind)
    print(kind, {k: v for k, v in res[kind].items() if k != "first_diffs"}, flush=True)
json.dump(res, open(ROOT / "data/regress_lat13.json", "w"), indent=1)
