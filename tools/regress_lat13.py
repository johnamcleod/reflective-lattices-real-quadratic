"""Regression (2026-11-30, Paper 2 review): rerun the Z[omega] (D = 13) lattice stage with the
current code (after the (N2)-free refactor, c898ee7) and compare with the recorded checkpoints
of 2026-11-13 (checkpoints/lat/13/<kind>, read only).

1. The configuration keys are regenerated (zphi.run_lattices._keys_for_slice, slice order)
   and compared with keys.jsonl.
2. Every configuration is reprocessed (zphi.run_lattices.process_key) and its record compared
   with the recorded one.
Single process, nothing is written under checkpoints/. Output data/regress_lat13.json.

Usage: caffeinate -i nice -n 19 tools/memcap.sh 4000 .venv/bin/python tools/regress_lat13.py [kinds]
"""
import glob
import json
import os
import pathlib
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
import zphi.run_lattices as RL  # noqa: E402
from zphi.ring import get_ring  # noqa: E402

D = 13
KINDS = sys.argv[1].split(",") if len(sys.argv) > 1 else ["short_edge", "short_pair"]


def main():
    out_path = ROOT / "data/regress_lat13.json"
    res = json.load(open(out_path)) if out_path.exists() else {}
    for kind in KINDS:
        if kind in res:
            continue
        t0 = time.time()
        d = RL._dir(D, kind)
        old_keys = [json.loads(line) for line in open(os.path.join(d, "keys.jsonl"))]
        n = len(RL._ab_slices(get_ring(D), kind))
        new_keys = [kj for i in range(n) for kj in RL._keys_for_slice((D, kind, i))[1]]
        old = {}
        for f in sorted(glob.glob(os.path.join(d, "chunk_*.jsonl"))):
            for line in open(f):
                r = json.loads(line)
                old[json.dumps(r["key"])] = r
        differ, missing = [], 0
        for j, kj in enumerate(new_keys):
            r = json.loads(json.dumps(RL.process_key(D, kind, kj)))  # as recorded (tuples -> lists)
            o = old.get(json.dumps(kj))
            if o is None:
                missing += 1
            elif o != r:
                differ.append(kj)
            if j % 500 == 0:
                print(kind, j, len(new_keys), f"{time.time() - t0:.0f}s", flush=True)
        res[kind] = dict(keys_old=len(old_keys), keys_new=len(new_keys),
                         keys_identical=old_keys == new_keys, records_old=len(old),
                         missing_in_old=missing, records_differ=len(differ),
                         first_diffs=differ[:5], secs=round(time.time() - t0))
        print(kind, res[kind], flush=True)
        json.dump(res, open(out_path, "w"), indent=1)


if __name__ == "__main__":
    main()
