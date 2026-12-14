"""Benchmark harness for the Duet chunk checker.

Cuts the chosen roots of a certificate into chunks (mkchunks.py), writes one Lean file per
anchor table and one per chunk into OUT, compiles them with `lean` (LEAN_PATH must reach the
compiled Toroidal modules), and records per chunk: tokens, colour placements, nodes, kernel
seconds (Lean's "type checking took"), wall and CPU seconds and peak memory of the process.
Writes OUT/bench.csv and prints a summary.

usage: python3 run.py q proof OUT [--roots all|i,j,..] [--limit TOKENS] [--jobs N]
       [--lean lean] [--tstack KB]
"""
import argparse
import csv
import os
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

sys.set_int_max_str_digits(0)
sys.setrecursionlimit(100000)
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from certread import Space, read_proof, build_tree, walk  # noqa: E402
from mkchunks import cut, walk_inline, chunk_tokens, pack, table_lean  # noqa: E402


def run_lean(args, cwd, env):
    """Run one lean process; return (rc, output, wall, cpu, peak MB)."""
    t = time.time()
    p = subprocess.Popen(args, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    out = p.stdout.read().decode(errors="replace")
    _, status, ru = os.wait4(p.pid, 0)
    p.returncode = os.waitstatus_to_exitcode(status)
    return p.returncode, out, time.time() - t, ru.ru_utime + ru.ru_stime, ru.ru_maxrss / 1024


def kernel_seconds(out):
    tot = 0.0
    for m in re.finditer(r"type checking took ([0-9.]+)(ms|s)", out):
        tot += float(m.group(1)) / (1000 if m.group(2) == "ms" else 1)
    return tot


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("q", type=int)
    ap.add_argument("proof")
    ap.add_argument("out")
    ap.add_argument("--roots", default="0")
    ap.add_argument("--limit", type=int, default=20000)
    ap.add_argument("--block", type=int, default=128)
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--lean", default="lean")
    ap.add_argument("--tstack", type=int, default=0, help="lean --tstack in KB (0: default)")
    ap.add_argument("--emit-only", action="store_true")
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    S = Space(a.q)
    vals, roots = read_proof(a.proof, S)
    sel = range(len(roots)) if a.roots == "all" else [int(i) for i in a.roots.split(",")]
    tables, files, meta = {}, [], {}
    for i in sel:
        r, start = roots[i]
        if r.b not in tables:
            tables[r.b] = S.adj_masks(r.b)
            with open(os.path.join(a.out, "BenchTbl%d.lean" % r.b), "w") as f:
                f.write("import Toroidal.Checker.Tree\nnamespace Toroidal.Checker.Bench\nopen Toroidal.Checker\n")
                f.write("noncomputable def tbl%d : AdjTable :=\n  %s\nend Toroidal.Checker.Bench\n"
                        % (r.b, table_lean(tables[r.b], 0, S.N)))
        masks = tables[r.b]
        t = build_tree(vals, start, r.ids, masks)
        chunks = cut(t, masks, a.limit)
        for j, c in enumerate(chunks):
            refs = []

            def refidx(ch):
                refs.append(ch)
                return len(refs) - 1

            codes = chunk_tokens(c, masks, refidx)
            nm = "R%dC%d" % (i, j)
            nplace = sum(len(n.leaf) for n in walk_inline(c))
            nnodes = sum(1 for _ in walk_inline(c))
            with open(os.path.join(a.out, nm + ".lean"), "w") as f:
                f.write("import BenchTbl%d\nnamespace Toroidal.Checker.Bench\nopen Toroidal.Checker\n" % r.b)
                f.write("theorem %s : checkChunk tbl%d\n  0x%x\n  %d\n  [%s]\n  [%s] = true := by decide +kernel\n"
                        % (nm, r.b, c.V, c.k, ",\n   ".join("0x%x" % v for v in pack(codes, a.block)),
                           ", ".join("(0x%x, %d)" % (ch.V, ch.k) for ch in refs)))
                f.write("end Toroidal.Checker.Bench\n")
            files.append(nm)
            meta[nm] = (i, j, len(codes), nplace, nnodes, r.b)
    print("roots", len(list(sel)), "chunks", len(files), "anchors", len(tables), flush=True)
    if a.emit_only:
        return
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join([os.path.abspath(a.out)] + [p for p in env.get("LEAN_PATH", "").split(os.pathsep) if p])
    base = [a.lean] + (["--tstack=%d" % a.tstack] if a.tstack else []) + ["-Dprofiler=true", "-Dprofiler.threshold=1"]
    tblrows = []
    for b in tables:
        rc, out, w, c, m = run_lean(base + ["-o", "BenchTbl%d.olean" % b, "BenchTbl%d.lean" % b], a.out, env)
        if rc != 0:
            sys.exit("table %d failed:\n%s" % (b, out[-2000:]))
        tblrows.append((b, w, c, m))
        print("table %d: wall %.1fs cpu %.1fs peak %.0f MB" % (b, w, c, m), flush=True)

    def one(nm):
        rc, out, w, c, m = run_lean(base + [nm + ".lean"], a.out, env)
        return nm, rc, kernel_seconds(out), w, c, m, out

    rows = []
    with ThreadPoolExecutor(a.jobs) as ex:
        for nm, rc, ks, w, c, m, out in ex.map(one, files):
            i, j, ntok, npl, nno, b = meta[nm]
            rows.append([nm, i, j, b, ntok, npl, nno, rc, round(ks, 3), round(w, 3), round(c, 3), round(m)])
            if rc != 0:
                print("FAILED %s rc=%d\n%s" % (nm, rc, out[-1500:]), flush=True)
            print("%s tokens=%d placements=%d nodes=%d kernel=%.2fs wall=%.2fs peak=%.0fMB"
                  % (nm, ntok, npl, nno, ks, w, m), flush=True)
    with open(os.path.join(a.out, "bench.csv"), "w", newline="") as f:
        wr = csv.writer(f)
        wr.writerow(["chunk", "root", "index", "anchor", "tokens", "placements", "nodes", "rc",
                     "kernel_s", "wall_s", "cpu_s", "peak_mb"])
        wr.writerows(rows)
        for b, w, c, m in tblrows:
            wr.writerow(["table%d" % b, "", "", b, "", "", "", 0, "", round(w, 3), round(c, 3), round(m)])
    pl = sum(r[5] for r in rows)
    ks = sum(r[8] for r in rows)
    cpu = sum(r[10] for r in rows)
    fails = sum(1 for r in rows if r[7] != 0)
    print("SUMMARY chunks=%d failed=%d placements=%d nodes=%d kernel=%.1fs cpu=%.1fs "
          "kernel/1000pl=%.3fs cpu/1000pl=%.3fs max_peak=%.0fMB max_kernel=%.1fs"
          % (len(rows), fails, pl, sum(r[6] for r in rows), ks, cpu,
             1000 * ks / max(pl, 1), 1000 * cpu / max(pl, 1),
             max((r[11] for r in rows), default=0), max((r[8] for r in rows), default=0)))


if __name__ == "__main__":
    main()
