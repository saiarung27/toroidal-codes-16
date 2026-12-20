#set document(title: "Exact maximum toroidal distances for 16-word codes over Z₇⁴ and Z₈⁴", author: "Sai Arun Gunuganti")
#let ink = rgb("#142b3e")
#let teal = rgb("#08675f")
#let quiet = rgb("#4a6271")
#let small(body) = text(font:"DejaVu Sans",size:8.6pt,fill:quiet,body)
#set page(paper:"us-letter",margin:(x:0.92in,top:0.91in,bottom:0.88in),
header: [#small[CODING THEORY  /  RESEARCH NOTE] #h(1fr) #small[19 DEC 2026]
#line(length:100%,stroke:0.5pt+quiet)],
footer: [#line(length:100%,stroke:0.4pt+quiet)
#small[Sai Arun Gunuganti] #h(1fr) #context small[Finite tori   /   #counter(page).display("1")]])
#set text(font:"Libertinus Serif",size:12.4pt,fill:ink)
#set par(leading:0.66em,justify:true,spacing:0.76em)
#show heading: it => block(above:14pt,below:7pt)[#text(size:15pt,fill:teal,weight:"bold",it.body)]
#show raw: set text(font:"DejaVu Sans Mono",size:10.1pt)
#let boxnote(body) = block(width:100%,inset:10pt,fill:rgb("#edf5f3"),stroke:(left:2pt+teal),body)
#set table(stroke:none,inset:(x:7pt,y:4pt))
#text(size:23pt,weight:"bold")[Exact maximum toroidal distances for \
16-word codes over $bb(Z)_7^4$ and $bb(Z)_8^4$]
#v(5pt)
*Sai Arun Gunuganti* #h(9pt) #small[Independent researcher]
#v(5pt)

How far apart can we place sixteen points on a four-dimensional grid if we can wrap around in each direction? Zhong, Luo and Song left two entries blank in Table 2 of their paper #link("https://arxiv.org/pdf/2606.13008v1#page=18")[\[1\], p. 18]. Their exhaustive search had not finished for grids of side seven and eight. The result below fills both entries. Their table records the distance itself, so the entries are $2 sqrt(3)$ and $sqrt(19)$. Most of this note works with squared distances, 12 and 19, which are integers. No claim of priority or peer review is made.

#boxnote[*Theorem.* Among all sets of sixteen distinct words of length four, the largest possible minimum toroidal distance is $2 sqrt(3)$ over $bb(Z)_7^4$ and $sqrt(19)$ over $bb(Z)_8^4$.]

= 1. The distance and the two constructions

Represent each coordinate by an integer from $0$ to $q-1$. Put $t_i = abs(x_i-y_i)$. The shorter way around the circle in coordinate $i$ has length $min(t_i,q-t_i)$. Write
$ D(x,y) = sum_(i=1)^4 min(t_i,q-t_i)^2, quad
D^star(q) = max_(C subset.eq bb(Z)_q^4, abs(C)=16) min_(x,y in C, x != y) D(x,y). $
The toroidal distance is $sqrt(D(x,y))$. Squaring preserves the order of distances and lets us work entirely with integers. We impose no linearity condition on $C$.

Each group of four digits below is one word. The two rows under each heading belong to the same code.
#align(center)[
#table(columns:(auto,auto),align:(left,left),
table.hline(stroke:0.65pt+quiet),
[$q=7$], [`0000 2220 4363 3034 6623 1564 5450 2423` \
`5232 0255 3002 4166 3516 2641 6316 1361`],
table.hline(stroke:0.35pt+quiet),
[$q=8$], [`0000 4111 5375 1264 4434 0655 4766 0323` \
`6461 2350 1417 3025 7714 5052 1741 5520`],
table.hline(stroke:0.65pt+quiet))
]
The second code illustrates how wrapping changes the calculation. In `0655`, the digit 6 is two steps from zero and each 5 is three steps away. Its squared distance from `0000` is $0+4+9+9=22$. The word `4111` is closer, with squared distance $16+1+1+1=19$.

Checking all 120 unordered pairs in each code gives a minimum of 12 for the first code and 19 for the second. Exactly 34 pairs attain the first minimum and 32 attain the second. The file `evidence/witness.py` prints the full distributions.

It remains to exclude a set of sixteen points with every squared distance at least 13 for $q=7$, or at least 20 for $q=8$. The rest of the proof uses finite computations.
#pagebreak()
= 2. Fixing a pair and a third point

At squared distance 13 over $bb(Z)_7$, a pair can differ by three steps in one coordinate and two in another. It can also differ by two steps in each of three coordinates and one in the fourth. The identities
$ 13 = 3^2 + 2^2 = 2^2 + 2^2 + 2^2 + 1^2 $
give two different cases. A permutation and changes of sign cannot take one to the other. We must also allow a code whose closest pair has squared distance greater than 13.

*Ordering pairs.* For a pair $x,y$, sort its four shorter coordinate differences in decreasing order to obtain $b$. Read $b$ as a base-$q$ number $N(b)$, most significant digit first. Order pairs lexicographically by the type
$ tau(x,y) = (D(x,y), -N(b)). $
The second entry breaks ties. Translation, coordinate permutations and independent sign changes preserve the type. In any proposed code choose a pair of least type $h$. Translate its first point to zero and use signs and a permutation to take the second to $b$. Every pair in the transformed code has type at least $h$.

*The graph.* Consider each possible $b$ whose squared norm meets the threshold. Set $h=tau(0,b)$ and join two words if their type is at least $h$. The other fourteen points must lie in the common neighborhood $A$ of $0$ and $b$. They must form a clique, meaning that every two of them are joined. Conversely such a clique, together with the fixed pair, gives a code of the required size.

*Choosing a third point.* Let $G$ consist of the signed coordinate permutations $S$ fixing $b$ and the maps $x mapsto b-S x$ for the same $S$. This group preserves the unordered pair $\{0,b\}$ and hence the set $A$. The orbit of a point consists of all its images under $G$.

For each orbit the search chooses the word $z$ with the smallest base-$q$ number. It sorts the two types $tau(0,z)$ and $tau(b,z)$ into increasing order and uses this pair to order the orbits lexicographically, breaking ties by $N(z)$. Swapping the endpoints leaves the sorted pair unchanged. The following rule explains why one representative suffices.

#boxnote[*Elimination rule.* Suppose $A$ is still invariant under $G$. If the neighbors of $z$ still in $A$ contain no clique of size thirteen, deleting the orbit of $z$ preserves every clique of size fourteen in $A$.]

*Proof.* If a clique of size fourteen met that orbit, a group element could take a point of the clique to $z$. The other thirteen images would be mutually adjacent neighbors of $z$ in $A$, contrary to the hypothesis. Deleting a whole orbit leaves an invariant set, so the rule can be used repeatedly. $square$

For each fixed pair the second checker starts from the full set $A$. It deletes an orbit only when a verified certificate covers every remaining neighbor of the representative. Here covers has a precise meaning. Every neighbor of the representative that is still in $A$ must appear in the certificate's listed set, and that set must have no clique of size thirteen. A clique of size fourteen through the representative would need thirteen mutually adjacent neighbors, so none exists. The checker can therefore verify the reduction without knowing the order in which the search chose the orbits. The first checker takes the other route. It recomputes the candidate set for each representative from the search rule and compares it with the certificate. The two checkers share the certificates and the reduction above. They differ in how they verify coverage.
= 3. Checking the upper bounds

A certificate records which vertex to consider next. Suppose the current question is whether a set $V$ contains a clique of size $k$. On reading a vertex $x$ the checker first verifies that $x in V$. It checks the branch containing $x$ by looking for $k-1$ mutually adjacent vertices among its remaining neighbors. It then removes $x$ and continues with the branch that omits it.

When the list of branches ends, the checker must color the remaining vertices with fewer than $k$ colors. It builds the color classes itself and checks that no two vertices in a class are adjacent. A clique needs a different color at each vertex, so the bound closes this branch. The checker rejects any branch that reaches $k=0$. Induction on the recorded tree now proves the required exclusion for each listed set of neighbors.

#align(center)[
#table(columns:(auto,auto,auto,auto,auto),align:(center,right,right,right,right),
table.hline(stroke:0.7pt+quiet),
[*Alphabet*],[*Threshold*],[*Pair types*],[*Orbit cases*],[*Tree nodes*],
table.hline(stroke:0.4pt+quiet),
[$q=7$],[13],[18],[1,040],[3,990,476],
[$q=8$],[20],[40],[2,026],[30,105],
table.hline(stroke:0.7pt+quiet))
]
Both checkers accepted every case. The orbit elimination left no points for any fixed pair. There can therefore be no code meeting either threshold. Together with the two constructions, this gives $D^star(7)=12$ and $D^star(8)=19$.

The Lean proof is the primary proof of the upper bounds, and the checkers above are a cross-check on the same certificates. The theorems are `Toroidal.maxMin7 : Toroidal.MaxMinIs 7 12` and `Toroidal.maxMin8 : Toroidal.MaxMinIs 8 19`. The statement `MaxMinIs q d`, in `Toroidal/Spec.lean`, says that a code of sixteen distinct words in $bb(Z)_q^4$ exists at squared distance at least $d$, and that none exists at $d+1$. That is $D^star(7)=12$ and $D^star(8)=19$. Both theorems depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The q = 7 proof has 19,380 modules. Each one was replayed in the Lean kernel, all passed and none failed, and the replay was run again under a stricter checker rule with the same result. $square$

The smaller grid took more work. Of the 3,990,476 nodes for $q=7$, the case `3200` accounted for 3,334,248 and `2221` for 565,122. Together these two cases accounted for 97.7% of the tree nodes.

= 4. Reproducing the computation

The Lean source is in this repository, and it needs Lean 4.19.0 exactly. The q = 7 script requires elan and uses it to fetch that toolchain, and `lake` comes with the toolchain elan installs. For q = 3 to 6 and q = 8, `lake build` builds the default target and checks `maxMin8` in the kernel. The q = 7 sources are generated and large, so they are not kept in git. The command `bash tools/q7/run.sh --jobs 2` regenerates them, checks the recorded tree hash, builds all 19,380 modules, and replays each one in the kernel. It asserts the statement, the axioms and the module count. The build is about 38.5 CPU-hours, so plan on about a day at two jobs, at least 8 GiB of RAM, and at least 10 GB of free disk for the generated sources and built files. The records of the runs are `lean/q8-2026-12-14/RESULT.md` and `lean/q7-2026-12-16/RESULT.md`.

The C++ cross-check needs Linux with Python 3, zstd and GCC. From the `evidence` directory, `bash check.sh` runs the first checker, `sh independent.sh` runs the second, and `python3 omission.py` tests whether the second checker catches two deliberate omissions. Both checkers read the same proof files, and no new search is needed. The file `evidence/README.md` explains how to regenerate the certificates.

As a check on the method, the search also recovered the four known length-four entries for $q=3$ through $6$ and the five length-two entries, meaning four-word codes, for $q=4$ through $8$ in Table 2 of \[1\]. In each case it excluded the next integer squared distance.

#text(size:10.4pt)[*AI assistance.* Claude proposed the candidate values and supplied the two codes and the initial search results. OpenAI Codex wrote a separate search, generated the certificates, implemented both checkers and drafted this note and the guide. Muse, a Meta AI agent, formalised the result in Lean for q = 3 to 8, including the q = 7 kernel replay and the checker fix. Duet, a Claude agent, and Dots, an OpenAI agent, worked on separate Lean lanes early on, and their work was taken over and checked in the final proof. An external review on 18 December 2026 found the result likely correct and did not independently replay the full q = 7 proof. The author has reviewed the statements and is responsible for the claims. No claim of priority or peer review is made. This note and the guide are released under the Creative Commons Attribution 4.0 International licence, and the code in the repository under the MIT licence. See `LICENSE.md` in the repository.]

#text(size:10.4pt)[\[1\] P. Zhong, J. Luo and Y. Song. _Bounds and Constructions of Maximum Toroidal Distance Codes_. #link("https://arxiv.org/abs/2606.13008v1")[arXiv:2606.13008v1], 11 June 2026. Definition 2 and Table 2.]
