# Common mantle construction for two classes of minimal graphs

## Original statement

Membership is equivalent to starting with a clique on $d+1$ vertices or a larger graph of the chosen class with minimum degree at least $d+1$, then attaching each new vertex to exactly $d$ earlier vertices. The $(d+1)$-core is empty for the clique seed and equals the seed otherwise. On fixed seed labels every permitted replacement, even across classes, admits the same mantle.

## Source or original work

Oren Dubin and Yuval Peled, arXiv 2612.01128v1, Core and mantle construction.

## Definitions and assumptions

Fix $d\ge2$ and $n\ge d+1$. Consider simple graphs with $dn-\binom{d+1}2$ edges that either have generic rigidity rank equal to the edge count in dimension $d$, or admit completion by successively adding edges that create a new $K_{d+2}$. Work separately in each class.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

On the structure of minimally weakly saturated graphs for cliques

https://arxiv.org/pdf/2612.01128v1

File SHA-256: 51c21ee4707a66bd6eb135613aa00a86d2664fbfb0854def745dc75ebb2b794b

p. 15, Core and mantle construction

1. Choose a subset C ⊆[n] of size k, where d+ 1 ≤k≤n.
2. Core: If k= d+ 1, take G[C] = KC. Otherwise, take G[C] to be a minimally
Kr-weakly saturated (respectively, minimally d-rigid) graph with minimum degree
at least d+ 1.
3. Mantle: Add the remaining n−k vertices one at a time, joining each new vertex
to exactly d of the vertices already present.
If k > d+ 1, then G[C] is precisely the (d+ 1)-core of G, whereas the case k= d+ 1
corresponds to an empty (d+ 1)-core. In both cases, G[C] has k vertices and dk−
$\binom{d+1}{2}$
edges. The two classes of graphs differ only in the choice of the core: for a fixed vertex
set C, the possible mantles are independent of the choice of G[C].
