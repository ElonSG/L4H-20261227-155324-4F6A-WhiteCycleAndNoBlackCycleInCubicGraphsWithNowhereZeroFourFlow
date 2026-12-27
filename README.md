# Black and White Cycle Conjecture for cubic graphs

## Original statement

Let $G$ be a nonempty finite cubic multigraph with a nowhere-zero $4$-flow. Color an edge $e$ white if $G-e$ admits a nowhere-zero $4$-flow and black otherwise. Then $G$ has an all-white cycle and has no all-black cycle.

## Source or original work

Arthur Hoffmann-Ostenhof proposed both conclusions together in September 2026. His 2020 conjecture asks only for a single white edge. Elias Badalov reports that every specified cycle of length three through nine has a white edge. This leaves both the unrestricted exclusion and the white cycle assertion to be settled.

## Definitions and assumptions

A cycle is a nonempty connected 2-regular subgraph. Parallel edges are allowed, and a loop contributes two to degree. A nowhere-zero $4$-flow assigns nonzero integers of absolute value at most three to oriented edges, balancing inflow and outflow at each vertex. The graph need not be connected.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Black and White Cycle Conjecture

https://www.openproblemgarden.org/op/black_and_white_cycle_conjecture

Paper 6b27ed8df485edd10a633570 / 6 / root

SHA-256: a025a844c9618a340eaee031aaec2ebcd0f86455a4c2dabcd08140baf44e9c8f

Black and White Cycle Conjecture, Conjecture paragraph and the following Used terminology paragraph

Conjecture Let $ G $ be a cubic graph with a nz-$ 4 $-flow, and let each edge $ e \in E(G) $ satisfying $ G-e $ does not have a nz-$ 4 $-flow be colored black, and let each edge $ e \in E(G) $ satisfying $ G-e $ has a nz-$ 4 $-flow be colored white. Then $ G $ contains a white cycle but not a black cycle.

Used terminology: nz-$ 4 $-flow is the abbrevation for nowhere-zero $ 4 $-flow, a cycle is a connected $ 2 $-regular graph, a cycle is called black (white) if each edge of the cycle is colored black (white).
