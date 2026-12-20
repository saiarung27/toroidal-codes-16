# Checker benchmarks

These tools measure how fast the Lean kernel checks certificate chunks. They are not part of the proof. A wrong output from any of them can only make a check fail, never pass.

`certread.py` reads a certificate in `evidence/` and rebuilds its node trees the same way `evidence/verify.cpp` does. `mkchunks.py` cuts a root into chunks in the format of `Toroidal/Checker/Format.lean`, and `example343.py` writes the small worked example `Toroidal/Checker/Example343.lean` from `evidence/3-4-3.proof`. The harness is `run.py`. It compiles one Lean file per anchor table and per chunk, and writes `bench.csv` with the tokens, placements, nodes, kernel time, wall time, CPU time and peak memory for each chunk.

Build the project first with `lake build`, then run the harness against the built files. For example, to measure root 0 of the q = 8 certificate:

    LEAN_PATH=.lake/build/lib/lean python3 Toroidal/Checker/Bench/run.py 8 evidence/8-4-20.proof /tmp/b820 --roots 0 --jobs 3

The measurements behind the chunk size choices are recorded in `logs/2026-12-14-optimization.md`. That log is a dated record from 14 December 2026, kept as written. Later runs superseded some of its open questions, in particular the q = 7 build and replay recorded in `lean/q7-2026-12-16/RESULT.md`.
