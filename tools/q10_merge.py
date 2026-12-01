"""Q10: merge the two translation certificates of tools/q10_certify.py into
data/zsqrt13_rank3.json. Each certificate is re-checked here with check_nonreflective on the
Gram matrix stored in the data file (not the one in the certificate file), and merged only if
the check passes; the status counts are recomputed.

Usage: caffeinate -i nice -n 19 tools/memcap.sh 4000 .venv/bin/python tools/q10_merge.py
"""
import json
import os
import sys
import time
from collections import Counter

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)

from zphi.ring import from_json, get_ring  # noqa: E402
from zphi.nonrefl import check_nonreflective  # noqa: E402

PATH = os.path.join(ROOT, "data/zsqrt13_rank3.json")


def main():
    R = get_ring(13)
    d = json.load(open(PATH))
    for kind in ("short_pair", "short_edge"):
        res = json.load(open(os.path.join(ROOT, f"data/q10_{kind}_result.json")))
        cert = json.load(open(os.path.join(ROOT, f"data/q10_{kind}_cert.json")))["cert"]
        c = next(x for x in d["candidates"] if x["kind"] == kind and x["key"] == res["key"])
        G = [[from_json(R, e) for e in row] for row in c["gram"]]
        t0 = time.time()
        chk = check_nonreflective(G, cert)
        print(kind, chk, round(time.time() - t0, 1), "s", flush=True)
        assert chk["ok"], kind
        c["status"] = "nonreflective"
        c["certificate"] = cert
        c["note"] = ("decided 2026-12-01 (OPEN_QUESTIONS Q10): translation certificate from the "
                     "boundary walk without time limit, tools/q10_certify.py")
    d["status"] = dict(Counter(x["status"] for x in d["candidates"]))
    with open(PATH, "w") as f:
        json.dump(d, f)
    print("status", d["status"])


if __name__ == "__main__":
    main()
