#set document(title:"How far apart can sixteen words be?",author:"Sai Arun Gunuganti")
#let navy=rgb("#16344a")
#let green=rgb("#007362")
#let small(s)=text(font:"DejaVu Sans",size:9pt,fill:green,weight:"bold",s)
#set text(font:"Libertinus Serif",size:13.1pt,fill:navy)
#set par(leading:0.55em,spacing:0.65em)
#set page(paper:"us-letter",margin:(x:0.86in,top:0.85in,bottom:0.7in),header:[#small[THE GEOMETRY OF CODES] #h(1fr) #small[GUIDE]], footer:[#small[Sai Arun Gunuganti] #h(1fr) #context small[#counter(page).display("1 / 1", both: true)]])
#show heading: it => block(above:11pt,below:6pt)[#text(size:17pt,weight:"bold",fill:green,it.body)]
#let note(t)=block(width:100%,inset:11pt,fill:rgb("#eaf5f2"),t)
#text(size:26pt,weight:"bold")[How far apart can sixteen words be?]

Imagine a lock with four wheels. Each wheel carries the digits 0 through 7. You want to mark sixteen combinations so that even the closest two are far apart. Which combinations should you choose?

= A wheel takes the shorter route

From 0 to 6, turn back two clicks. Getting to 5 takes three. The longest trip on this wheel is four clicks. The green lines show one shortest route in each case.
#image("docs/rings.svg",width:100%)
= Four wheels give one distance

Compare `0000` and `0655`. Read each wheel separately, then square its number of clicks. Imagine each wheel as a separate direction. Adding these squares works just like finding the length of a diagonal on squared paper.

#note[
#align(center)[
#table(columns:(auto,1fr,1fr,1fr,1fr,auto),align:center,stroke:none,inset:4pt,
[Wheel],[1],[2],[3],[4],[Sum],
[Clicks],[0],[2],[3],[3],[—],
[Squares],[0],[4],[9],[9],[*22*])]
The distance is $sqrt(22)$. We keep the square, 22, so all comparisons are exact.
]

= The closest pair sets the score

Sixteen combinations make $16 times 15 / 2 = 120$ different pairs. In our example with eight digits per wheel, `0000` and `4111` score $4^2+1^2+1^2+1^2=19$. No pair in the chosen set scores less. Could a different set make every pair score at least 20?

#pagebreak()
#text(size:26pt,weight:"bold")[Ruling out a better arrangement]

Draw a dot for each possible combination. Join two dots if they are far enough apart. For eight digits per wheel, a line means a score of at least 20. A better arrangement would need sixteen dots with a line between every pair. Mathematicians call such a group a *clique*.

= How two colors can finish a search

In this small example, A and C have no line between them. Neither do B and D. Give each of those pairs a shared color.

#image("docs/colors.svg",width:95%)

Pick any three dots. Two must have the same color, so those two lack a line. We have just ruled out every triangle at once. The real checks use the same idea on larger graphs. If thirteen more dots are needed and twelve colors suffice, that part of the search is over.

= When colors alone fall short

Choose a dot. First ask what happens if we keep it. Only its neighbors can join it. Then ask what happens if we leave it out. Those two questions cover every possibility. A saved proof records the choices, and a checker rebuilds the sets of neighbors and tests the colors.

We also save work by turning each wheel by a fixed amount in every combination, reversing individual wheels, or exchanging their positions. These changes preserve every pair’s distance. The second checker verifies that no possible third point slips through when equivalent cases are grouped together.

#note[*The result.* With seven digits per wheel the best possible closest pair has squared distance 12. With eight it has squared distance 19. The actual distances are $2 sqrt(3)$ and $sqrt(19)$. The paper lists all sixteen combinations for each wheel size. Both upper bounds are proved in Lean. Two C++ programs, one for the trees and colors and one for the grouped cases, check the same certificates as a cross-check. No claim of priority or peer review is made.]

#text(size:10pt)[This guide accompanies the research note, and the work behind both was done with AI assistance. AI tools proposed the candidate values and the two codes, and were used to write a separate search and the checkers and to draft the text and diagrams. AI assistance was also used to formalise the result in Lean for q = 3 to 8, including the q = 7 kernel replay and the checker fix. Early work on separate Lean lanes was taken over and checked in the final proof. An external review on 18 December 2026 found the result likely correct, without replaying the full q = 7 proof. The author has reviewed the statements and is responsible for the claims, which concern these two finite grids and this distance rule. No claim of priority or peer review is made. This guide is under CC BY 4.0 and the repository code under MIT. See `LICENSE.md`.]
