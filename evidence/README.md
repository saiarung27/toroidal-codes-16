# Exact minimum distances for 16 points on two finite tori

Computational audit, first written 14 December 2026 and updated 19 December 2026

For a set C of 16 distinct words in (Z/qZ)^4, maximize the minimum over unordered pairs of the sum of the squares of the shorter circular coordinate differences. Write D* for that integer optimum. For the distance itself take the positive square root. No algebraic structure or prescribed encoder is imposed on C.

| q | D* | Maximum minimum distance | Minimum pairs out of 120 | Excluded threshold | Certificate roots | Verified tree nodes |
|---|---:|---:|---:|---:|---:|---:|
| 7 | 12 | 2√3 | 34 | 13 | 1,040 | 3,990,476 |
| 8 | 19 | √19 | 32 | 20 | 2,026 | 30,105 |

**Status.** This directory holds the certificate audit: explicit witnesses, the reduction below, and two C++ checkers that replay custom clique certificates. It is not a DRAT, LRAT or VeriPB artifact, and no solver output was trusted for the decisions. The same upper bounds are also proved in Lean, in `Toroidal/Main.lean` for q = 8 and `Toroidal/Main7.lean` for q = 7, with the q = 7 kernel replay recorded in `lean/q7-2026-12-16/RESULT.md`. Read this audit as a cross-check on those proofs, not as a replacement for them. No claim of priority or peer review is made. An external review on 18 December 2026 found the result likely correct and did not independently replay the full q = 7 proof.

The work was done with AI assistance. Claude proposed the candidate values and supplied the codes and the initial search results. OpenAI Codex wrote a separate search, generated the certificates, implemented both checkers and drafted the note and guide. Muse, a Meta AI agent, formalised the result in Lean for q = 3 to 8, including the q = 7 kernel replay and the checker fix. Duet, a Claude agent, and Dots, an OpenAI agent, worked on separate Lean lanes early on, and their work was taken over and checked in the final proof. The author has reviewed the statements and is responsible for the claims.

## Lower bounds

The supplied words, in coordinate order, are

    q=7  0000 2220 4363 3034 6623 1564 5450 2423 5232 0255 3002 4166 3516 2641 6316 1361
    q=8  0000 4111 5375 1264 4434 0655 4766 0323 6461 2350 1417 3025 7714 5052 1741 5520

The independent Python check validates length, alphabet, distinctness and every pair using the absolute coordinate difference a and min(a,q−a). It prints histograms. For example, 0000 to 2220 contributes 4+4+4+0, while 0000 to 4111 contributes 16+1+1+1. The upper bounds below show no better minimum is possible because all squared distances are integers.

## Upper bounds and symmetry proof

1. Translation, independent sign changes and coordinate permutations preserve the metric. A difference can always be sent to the nonincreasing list b of its Lee magnitudes, including zero and ties at q/2. Hence fixing a closest pair to 0,b and requiring every pair to have squared distance at least the squared norm of b is sound. Conversely any successful extension supplies a code. The threshold must range over **all** closest-pair types at or above the requested D. Excluding only exact distance D would be insufficient.
2. For a tighter partition, number each word in base q with its first coordinate most significant. Order edge types by the pair (squared distance, negative number of b), in increasing lexicographic order. Every code has a least edge type h. Normalize one of its edges to 0,b. All other edges must have type at least h. This strengthens the tie rule without losing a code. The solver encodes a type as 4096 times its squared distance plus 4095 minus the number of b. The verifier compares pairs directly.
3. Keep points x whose two incident types to 0,b are both at least h. The group preserving the unordered anchor pair consists here of signed permutations S fixing b, together with x ↦ b−Sx. Indeed a swap composed with the reflection x ↦ b−x fixes both endpoints. For each x use the key consisting of the sorted pair of its incident types, followed by the smallest word number in its orbit under this group. This key is constant on the orbit.
4. Among the remaining codewords choose one with least key. A group element sends it to its orbit representative z and preserves all keys. Thus enumerate every such z. Retain every other candidate of key **at least** that of z having type at least h to z. Equality permits multiple points from the same orbit. The canonical z itself cannot pass the last test since D is positive. The generator lists points by key then word number, so z is first among points tied at its key. The checker reconstructs the set using the non-strict key comparison.
5. Connect two remaining points precisely when their type is at least h. The required clique size is 16−3 = 13, or 4−3 = 1 for the two-dimensional calibrations. Every purported code occurs in at least one root by the preceding steps. Conversely any such clique together with the anchors is a valid code. Cases can overlap harmlessly.

### Why the certificates prove impossibility

At a node with active set V and required size k, a recorded branch on x covers all cliques containing x by checking size k−1 in the neighbors of x in V without x. Then delete x and continue on the rest. On termination the checker must color what remains with at most k−1 colors, so no k-clique remains. This proves the claim at that node by induction. A branch reaching k=0 is rejected because it would have completed a clique. The checker explicitly checks membership, reconstructs each child and independently colors the remainder. No heuristic or claimed node count is trusted.

Each proof is a little-endian stream of unsigned 16-bit values. A root contains b, z, candidate count and a permutation of the exact candidate numbers. Then comes its node in preorder. A node consists of zero or more nonzero branch numbers, each immediately followed by its child node, then zero. Zero cannot be a candidate. The remaining graph uses the inherited vertex order with deleted vertices removed. Its coloring is compressed by specifying first fit in that order. The search constructs independent sets by bit operations. The checker places each vertex individually in the first available class, testing all members for incompatibility. An unsuccessful coloring rejects the certificate. Every required root must occur exactly once and trailing data are rejected. Empty proofs in dimension two are intentional. At the higher threshold no admissible triple exists, as the checker establishes directly.

## Replication

Run `bash restore.sh` inside evidence to decompress the q=7 proof with zstd. The verification scripts also do this automatically. On Linux with GCC 14.2 and Python 3.12, from the extracted directory run

    bash check.sh

This compiles only verify.cpp and runs the lower-bound and calibration checks, all 11 impossibility checks and four corrupt-certificate tests. No network, solver, external libraries or attached files are needed. The two target checks alone can also be run with

    g++ -O3 -std=c++17 verify.cpp -o verify
    ./verify 7 4 13 7-4-13.proof
    ./verify 8 4 20 8-4-20.proof

For optional full regeneration on little-endian Linux run bash regenerate.sh once from a clean extraction. It requires GCC with OpenMP and creates a new generated directory. It compares all eleven certificates byte for byte. The supplied positive calibration witnesses may differ from a new parallel run. Their exact distances are checked separately. Search programs are intended only for the small parameters listed here.

| Dimension | q in order | Independently attained | Independently excluded |
|---|---|---|---|
| 4 | 3, 4, 5, 6 | 2, 4, 6, 12 | 3, 5, 7, 13 |
| 2 | 4, 5, 6, 7, 8 | 4, 5, 9, 10, 17 | 5, 6, 10, 11, 18 |

The checker rejected missing data, a duplicated candidate, an unjustified leaf and an invalid vertex. See rerun.txt. The computational cross-check simple.cpp uses only a closest pair with no type tie restriction, no third anchor and no proof output. It shares the new bitset kernel and is corroboration, not an independent implementation. Compile and run with

    g++ -std=c++17 -O3 -march=native -fopenmp simple.cpp -o simple
    OMP_NUM_THREADS=6 ./simple 7 4 13 unused
    OMP_NUM_THREADS=6 ./simple 8 4 20 unused

It rejected all 18 and 40 pair types respectively, visiting 78,402,139 and 183,622 nodes. In the q=7 cases 3200 and 2221 it visited 46,093,751 and 31,996,831 nodes. Search order and pruning change counts. The earlier reported node counts, LP, theta, SAT and timing claims were not reproduced or needed.

## Prior-work log

The first round of checks ran on 14 December 2026, and a second, wider round ran on 19 December 2026 before this pack was prepared for release. In both rounds the version histories were fetched directly from arXiv, the PDFs were downloaded and their text extracted, and the relevant tables, sections and references were inspected, because the web search index alone did not reliably serve these versions. Neither round located an earlier determination of either optimum. This is a bounded literature check, not a guarantee of priority, and it should be repeated before any public release.

| Source and query | Finding | Remaining limitation |
|---|---|---|
| [2606.13008 history](https://arxiv.org/abs/2606.13008) and [v1 PDF p. 18](https://arxiv.org/pdf/2606.13008v1#page=18), Table 2, exhaustive search, 16-point, q=7, q=8, §4 | Only v1, 11 June 2026. Both cells blank. Adjacent text explicitly records the failed searches. Later examples do not fill them. | No claim about unpublished updates. |
| [2611.25990 history](https://arxiv.org/abs/2611.25990) and [last available PDF](https://arxiv.org/pdf/2611.25990v1), 2606.13008, reference 20, table, 16-point | v1 dated 19 November. v2 on 22 November is a withdrawal over prior asymptotic work. No v2 PDF. The v1 paper cites the source and treats asymptotic bounds. No target optimum located. | Only the withdrawal notice exists for v2. |
| [2601.08452 history](https://arxiv.org/abs/2601.08452) and [PDF](https://arxiv.org/pdf/2601.08452v1), Table II, dimension four, exhaustive search | Only v1, 13 January. Specific constructions and error-rate comparisons, no exact target values found. | Different experimental parameters. |
| [ShuiyinL repository snapshot](https://github.com/ShuiyinL/Maximum-Toroidal-Distance-Codes-DFR-Estimation/tree/64c93e906faa683c583e0d3e4569ab88b842c36e), recursive HEAD tree and archive, filenames, Q and function definitions | README and three scripts for 2D, 4D and 8D error-rate estimation with Q=3329. No target result found. No code executed. | Current default branch only. No private material, deleted branches or full issue history checked. |
| [OpenAlex source](https://openalex.org/W7164584853) and [citing works filter](https://api.openalex.org/works?filter=cites:W7164584853), [2612.15583 history](https://arxiv.org/abs/2612.15583), [PDF](https://arxiv.org/pdf/2612.15583v1), reference 25 and toroidal | The filter returned Zhong's December 2 v1 on six-dimensional lattices. Its E8 discussion cites the source without giving the two optima. The November citation was confirmed separately. | Source count was two but the filter returned one. The index cannot certify complete coverage. |
| [Semantic Scholar citation query](https://api.semanticscholar.org/graph/v1/paper/ARXIV:2606.13008?fields=title,citations.title) | HTTP 429. Stopped requests to this service. | Its citing list remains unchecked. GitHub did not rate-limit this audit. |
| Web and arXiv literature searches for "2606.13008" "toroidal" Zhong Luo citing, "maximum toroidal distance codes" constructions 16, "2611.25990" codes toroidal exact finite length, "toroidal distance" "16-point" Lee Euclidean packing, "2606.13008" "toroidal" after:2026-11-19, "maximum toroidal distance" "sqrt{19}" | No further exact solution located. [Repeat title query](https://www.google.com/search?q=%22maximum+toroidal+distance+codes%22+16) | Search coverage varies. Other terminology, nonindexed work and simultaneous discoveries remain possible. |

| Second round, 19 December 2026: arXiv title and abstract search for toroidal distance codes, the Zhong, Luo and Song version history, GitHub repository and code search, the Zenodo catalogue, and the OEIS | The arXiv search returned three papers in total, and none gives the exact q = 7 or q = 8 optimum. Table 2 of Zhong, Luo and Song is still at version 1, with both cells blank. GitHub held no other solver for this problem, Zenodo held no record of it, and the OEIS held no relevant sequence. | Unpublished or unindexed work cannot be ruled out. Two citation indexes rate-limited the check, so their citing lists were not covered in this round either. |

SHA-256 of the PDFs examined, in arXiv order

    2601.08452v1 f18cb6fba9cbd19c33bfbd2916f50f6adc66ad90a00210ac25aa7fa05148f5d5
    2606.13008v1 604ddd4971c2b089dec03751b21921bcd75cfb52df9737463756a745e1966b73
    2611.25990v1 446fe9c5ee4b9a76d32682db1618c98811fd6aaf66a0fbc6314d46db40c88b19
    2612.15583v1 12ed3abe550767ccf2b49af51dd3f24ef0c7c4e5cba7a2b0899a598aa0211338
