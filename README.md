# Sixteen words on a torus

How far apart can sixteen four-digit combinations be if each dial wraps around? With seven settings per dial the best minimum distance is **2√3**. With eight settings it is **√19**.

[Paper](Toroidal.pdf) · [Illustrated introduction](Guide.pdf) · [Proof details](evidence/README.md) · [Second checker](evidence/SECOND-REPLAY.md) · [Actions](../../actions/workflows/verify.yml)

These are the two blank length-four cells in [Zhong, Luo and Song, Table 2, v1, page 18](https://arxiv.org/pdf/2606.13008v1#page=18). No claim of priority or peer review is made.

## What is proved, and how

For each coordinate take the shorter circular difference, square it and add the four squares. We allow any sixteen distinct words. An explicit set gives a lower bound. To prove that no better set exists, it suffices to rule out the next integer squared distance.

| Alphabet | Squared minimum attained | Threshold excluded | Certificate nodes |
|---|---:|---:|---:|
| 7 | 12 | 13 | 3,990,476 |
| 8 | 19 | 20 | 30,105 |

The upper bounds are proved in Lean. The theorems are `Toroidal.maxMin7 : Toroidal.MaxMinIs 7 12` and `Toroidal.maxMin8 : Toroidal.MaxMinIs 8 19`. They depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The q = 7 proof was replayed in the Lean kernel module by module. All 19,380 modules passed and none failed. The replay was run again under a stricter checker rule and passed again, 19,380 of 19,380. The Lean source and logs are on the `lean-formal` branch. They are not on this branch yet.

The C++ programs are a cross-check. [verify.cpp](evidence/verify.cpp) reconstructs the candidate lists and checks a coloring at every node. [peel.cpp](evidence/peel.cpp) checks the same certificates with a different argument for coverage. It removes an orbit only when all remaining neighbors are covered. A [simpler search](evidence/simple.cpp) drops the tie rule and the third anchor but shares the search kernel.

## Run the checks

Use Linux, Bash, Python 3, GCC with C++17, zstd, GNU coreutils and Lean 4.19.0. The Lean files use only the standard library. The [workflow](.github/workflows/verify.yml) specifies the toolchain download and checksum.

```sh
bash verify.sh
```

This checks the Lean statements, rejects two altered lower bounds, restores the large proof, validates checksums, checks nine calibrations and both targets, and compares the two replays and six damaged-certificate tests with their recorded outputs. Run from a clean checkout. For a full new search, use the following command once in a fresh little-endian Linux checkout with OpenMP.

```sh
bash evidence/regenerate.sh
```

It creates a new directory and compares all eleven proof files byte for byte. The five empty files are intentional. The checker rules out even a third point in those two-dimensional cases.

To rebuild the PDFs, install the Python package typst==0.15.2, Libertinus Serif and DejaVu Sans and Mono. Run `python3 build.py`.

## Attribution

Sai Arun Gunuganti, independent researcher. Claude supplied the candidate values, witnesses and initial computations. OpenAI Codex wrote the search, the C++ checkers and the manuscript and guide. Muse formalised the result in Lean for q = 3 to 8, including the q = 7 kernel replay and the checker fix. Duet and Dots worked on separate Lean lanes early on. Their work was taken over and checked in the final proof. The author has reviewed the statements and is responsible for the claims. No claim of priority or peer review is made. An external review on 18 December 2026 found the result likely correct. It did not independently replay the full q = 7 proof. The limits are recorded in the result note on the lean-formal branch. [Prior-work log](evidence/README.md#prior-work-log--all-checks-on-14-december-2026) · [Review checklist](docs/Review.md) · [Citation](CITATION.cff) · [Rights](LICENSE.md)
