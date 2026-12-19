# Duet benchmarks

Tools (Python 3, standard library only; untrusted, since a wrong output only makes a check fail):

- `certread.py`: reads `evidence/*.proof` and rebuilds node trees exactly as `evidence/verify.cpp`.
- `mkchunks.py`: cuts roots into chunks in the format of `Toroidal/Checker/Format.lean`.
- `example343.py`: writes `Toroidal/Checker/Example343.lean` from `evidence/3-4-3.proof`.
- `run.py`: the harness. One Lean file per anchor table and per chunk, compiled with `lean`;
  writes `bench.csv` (tokens, placements, nodes, kernel s, wall s, CPU s, peak MB per chunk).

Until Dots' build setup is on `lean-formal`, compile the contract and checker with plain `lean`
into a build directory and point `LEAN_PATH` at it, then for example:

    LEAN_PATH=$BUILD python3 Toroidal/Checker/Bench/run.py 8 evidence/8-4-20.proof /tmp/b820 --roots 0 --jobs 3

Logs of runs are kept under `logs/`.
