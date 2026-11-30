"""ROADMAP D3 item 27: replay every module of the ReflectZphi library through the kernel with
`leanchecker` (the toolchain's successor of lean4checker; Lean v4.35.0), in batches, after a
complete `lake build` (run from lean/). Each batch replays the declarations of its modules,
their imports (Mathlib) being trusted as built. Resumable: logs/leanchecker.jsonl.

Usage: caffeinate -i nice -n 19 tools/memcap.sh 6000 .venv/bin/python tools/run_leanchecker.py [batch]
"""
import json
import pathlib
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
BATCH = int(sys.argv[1]) if len(sys.argv) > 1 else 50
OUT = ROOT / "logs/leanchecker.jsonl"


def modules():
    mods = sorted(".".join(p.relative_to(LEAN).with_suffix("").parts)
                  for p in (LEAN / "ReflectZphi").rglob("*.lean"))
    return ["ReflectZphi"] + mods


def main():
    done = set()
    if OUT.exists():
        for line in open(OUT):
            r = json.loads(line)
            if r["ok"]:
                done.update(r["modules"])
    todo = [m for m in modules() if m not in done]
    print(f"{len(todo)} modules to check", flush=True)
    for i in range(0, len(todo), BATCH):
        batch = todo[i:i + BATCH]
        t0 = time.time()
        p = subprocess.run(["lake", "env", "leanchecker", *batch], cwd=LEAN,
                           capture_output=True, text=True)
        rec = dict(modules=batch, ok=p.returncode == 0, rc=p.returncode,
                   out=(p.stdout + p.stderr)[-2000:], secs=round(time.time() - t0, 1))
        with open(OUT, "a") as f:
            f.write(json.dumps(rec) + "\n")
        print(i + len(batch), len(todo), rec["ok"], rec["secs"], flush=True)


if __name__ == "__main__":
    main()
