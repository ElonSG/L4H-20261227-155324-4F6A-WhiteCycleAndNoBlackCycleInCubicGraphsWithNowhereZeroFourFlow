# Removable edges in cubic graphs

These results concern the labelled, oriented multigraph and integer four-flow in the [admitted proposition](../../../lean/targets/proposition/Target.lean). A white edge is one whose deletion leaves a nowhere-zero integer four-flow. The two results below give a matching criterion and a complete finite check of one family. The general conjecture remains open.

## Perfect matching criterion

Let $e=uv$ be an edge of a loopless cubic multigraph. The edge is white exactly when some perfect matching containing $e$ has a complementary 2-factor of one of the following kinds.

- Every cycle is even and $u,v$ lie on the same cycle.
- Precisely two cycles are odd and $u,v$ lie on different odd cycles.

Use the three nonzero elements of the Klein four group as colors. At a cubic vertex the three colors are distinct. At a vertex of degree two the two colors agree. These are exactly the conservation constraints at those vertices. The graph stays within maximum degree three after deletion, so each even subgraph is a union of cycles. From a group flow, orient the cycles in each of the two coordinate supports to obtain signed unit flows $g_1,g_2$, and put $f=g_1+2g_2$. Every retained edge lies in at least one support, so its value is nonzero and has absolute value at most three. Conversely, the odd edges of an integer four-flow form an even subgraph. Orient its cycles to obtain a signed unit flow $g$. Reducing $g$ and $(f-g)/2$ modulo two yields the two group coordinates. Each odd edge has nonzero first coordinate and each even retained edge has integer value $2$ or $-2$, giving nonzero second coordinate.

Given a group flow after deletion, the two colors at each endpoint of the removed edge agree. Choose a color different from both endpoint colors. Edges of that color form a matching covering every vertex except $u,v$. Add $e$ to this matching. On a cycle of its complement, the remaining two colors alternate at all vertices except $u,v$. Closing the cycle requires an even number of alternations. Hence its length has the same parity as its count of endpoints from $\{u,v\}$, proving necessity.

For the first condition, alternate two colors on every cycle. On the cycle containing $u,v$, switch those colors along one of its paths from $u$ to $v$. The two colors then agree locally at each endpoint, and each other cycle vertex still sees both colors. For the second condition, alternate the two colors around each odd cycle except at its unique designated endpoint, where they agree. In both constructions color the other matching edges with the third color. This gives the required group flow of the deletion and the integer conversion above applies.

The 12-vertex instance in [IntegerWitness.lean](IntegerWitness.lean) has a white edge joining two vertices that never belong to the same complementary even cycle of a matching containing the edge. The file checks the cubic host and the signed integer flows before and after deletion. The [independent subset replay](check-matching-witness.rs) exhausts all perfect matchings containing that edge. The 2-factor cycle lengths are 4 and 8, then 7 and 5 twice. The endpoints lie on distinct cycles in every case. The second condition of the criterion is therefore essential, even when the host itself admits a proper three-edge coloring.

## A 12-cycle with four independent exterior vertices

Take a labelled cycle of length 12. Partition its vertices into four triples, and attach each triple to a separate new exterior vertex. The exterior vertices are independent. There are $12!/(4!(3!)^4)=15{,}400$ such encodings with the cycle labels fixed. The [complete Rust replay](FourTripods.rs) confirms that 15,368 admit the required flow. All 15,368 have a white cycle and no black cycle. The marked 12-cycle itself has at least six white edges, and the replay finds examples with exactly six.

Every exterior vertex in the full graph requires a permutation of the three nonzero colors on its incident edges. A single global color permutation fixes the assignment at the first exterior vertex. For any remaining assignment, write $s_i$ for the color of the attached edge at cycle vertex $i$. Conservation around the cycle makes its consecutive edge colors an arbitrary common offset plus the consecutive prefix sums of the $s_i$. Because every triple sums to zero, the colors close around the cycle for every offset. A full flow exists if an offset avoids all prefix values. An edge on the marked cycle can be deleted for an assignment exactly when its prefix value occurs once. For deletion of an attached edge, the other two edges at that exterior vertex must have equal colors. Fix the order of the colors at an unaffected exterior vertex, compare the three choices of the equal color and all permutations at the other two vertices, and again test the offsets. These tests exhaust all assignments. For every positive deletion the program constructs and checks a signed integer flow on the retained edges. It also checks both cycle assertions on the resulting white and black edge sets.

The marked-cycle white-edge counts from 6 through 12 are 28, 24, 381, 84, 2826, 240 and 11785 respectively. The minimum is attained for exterior triples $\{0,1,2\}$, $\{3,4,11\}$, $\{5,6,10\}$ and $\{7,8,9\}$. For related prescribed-cycle results, see [Badalov's paper](https://ndownloader.figshare.com/files/72173605) and the [earlier topic discussion](https://github.com/lean4human/L4H-20261227-155324-4F6A-WhiteCycleAndNoBlackCycleInCubicGraphsWithNowhereZeroFourFlow/issues/2).

Run each Rust file with Rust 1.95, edition 2021 and overflow checks enabled. The accompanying Lean checks were elaborated with Lean 4.35.0 and the topic's Mathlib revision and replayed with the kernel checker. The Lean files verify their displayed auxiliary propositions and the specific integer witness. The full finite family replay is in Rust.

~~~sh
rustc +1.95.0 --edition=2021 -C overflow-checks=yes -D warnings -O FourTripods.rs -o four-tripods
./four-tripods
rustc +1.95.0 --edition=2021 -C overflow-checks=yes -D warnings -O check-matching-witness.rs -o check-matching-witness
./check-matching-witness
~~~

Codex GPT-6 research agents derived the matching criterion, constructed its separating witness, and checked the finite exterior family. The coordinator independently enumerated the witness matchings, replayed the outgoing files and checked the argument against the admitted integer-flow semantics. Original contributions are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## Full Lean certificate for the separating example

[OddOnlyWhite.lean](OddOnlyWhite.lean) verifies both integer flows, the exact list of all perfect matchings containing the marked edge, and the complementary cycle partitions, including the location of the endpoints. It also checks that every cut with at least two vertices on each side has size at least four. The verification checks one representative per cut by omitting vertex 11 from the chosen side. Lean 4.35.0 at the pinned Mathlib revision passed with warnings treated as errors and the kernel checker replayed the module. This formalizes the properties of the concrete witness.
