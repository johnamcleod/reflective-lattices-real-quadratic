"""ROADMAP D3 item 27: replay every module of the ReflectZphi library through the kernel with
`leanchecker` (the toolchain's successor of lean4checker; Lean v4.35.0), in batches, after a
complete `lake build` (run from lean/). Each batch replays the declarations of its modules,
their imports (Mathlib) being trusted as built. Resumable: logs/leanchecker.jsonl.

Usage: caffeinate -i nice -n 19 tools/memcap.sh 14000 .venv/bin/python tools/run_leanchecker.py [batch] (base footprint ~6 GB: the Mathlib environment; batch 50 reached 7.8 GB)
"""
import json
import os
import pathlib
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
BATCH = int(sys.argv[1]) if len(sys.argv) > 1 else 50
OUT = ROOT / "logs/leanchecker.jsonl"
CAP = os.environ.get("LEANCHECK_CAP", "9000")  # per leanchecker process (tools/memcap.sh); base ~6 GB for the Mathlib environment
# Aggregators: their environment is the whole certificate library (>13 GB), more than this
# machine can load next to other jobs. Their own declarations only combine the class theorems,
# each of which is replayed here in its own module.
EXCLUDE = {"ReflectZphi", "ReflectZphi.Results", "ReflectZphi.Data.Cert3", "ReflectZphi.Data.Cert5"}


def modules():
    mods = sorted(".".join(p.relative_to(LEAN).with_suffix("").parts)
                  for p in (LEAN / "ReflectZphi").rglob("*.lean"))
    return [m for m in ["ReflectZphi"] + mods if m not in EXCLUDE]


def main():
    done = set()
    if OUT.exists():
        for line in open(OUT):
            r = json.loads(line)
            if r["ok"]:
                done.update(r["modules"])
    todo = [m for m in modules() if m not in done]
    print(f"{len(todo)} modules to check", flush=True)
    queue = [todo[i:i + BATCH] for i in range(0, len(todo), BATCH)]
    checked = 0
    while queue:
        batch = queue.pop(0)
        t0 = time.time()
        p = subprocess.run([str(ROOT / "tools/memcap.sh"), CAP, "lake", "env", "leanchecker",
                            *batch], cwd=LEAN, capture_output=True, text=True)
        if p.returncode == 137 and len(batch) > 1:  # memory cap: split the batch and retry
            h = len(batch) // 2
            queue[:0] = [batch[:h], batch[h:]]
            print("split", len(batch), flush=True)
            continue
        rec = dict(modules=batch, ok=p.returncode == 0, rc=p.returncode,
                   out=(p.stdout + p.stderr)[-2000:], secs=round(time.time() - t0, 1))
        with open(OUT, "a") as f:
            f.write(json.dumps(rec) + "\n")
        checked += len(batch)
        print(checked, len(todo), rec["ok"], len(batch), rec["secs"], flush=True)

if __name__ == "__main__":
    main()
