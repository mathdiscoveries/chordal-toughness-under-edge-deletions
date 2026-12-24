# Where the Lean proof departs from the written proof

The two algorithms, the coNP upper bound and recognition of the restricted class
are unconditional. The hardness and lower bounds use `KatonaVarga`, the cited
coNP-completeness of recognizing 1-tough graphs among 6-regular bipartite graphs.
The following correspondences describe which steps of [proof.md](proof.md)
supply the conclusions of [target.md](target.md).

## Scope of the checks

The submitted `comparator.json` selects ten theorems in `theorem_names` and
zero definitions. The 51 definition entries are checks in the **local specification
audit** (`receipt.json`, `kernel_audit.spec_comparator_definitions_checked`).
They give no additional submitted comparison credit. The 1,094 axiom queries
in `Verify.lean` cover 35 named specification definitions and structures, the ten
compared proofs and 1,049 other declarations in the library imported by
`Solution.lean`. Generated helpers can lack standalone queries.

## Vertices of an elimination order replace the clique tree

Section 1 of the written proof counts components by the nodes of a rooted clique tree. Lean relabels the
graph so that the vertex order is a perfect elimination order: the later neighbours `up v` of every vertex
`v` are pairwise adjacent.

* **Component formula.** `comps_eq_card_counted` (`Bonus.lean`) replaces Lemma A. The number of components of
  `G - S` is the number of vertices `v ∉ S` with `up v ⊆ S`. These are the last vertices of the components.
* **Existence of the order.** `exists_simplicial` (`Chordal.lean`) proves Dirac's theorem in the form needed:
  every nonempty vertex set of a chordal graph contains a vertex whose neighbours in the set are pairwise
  adjacent. `chordal_of_rank` is the converse, so the greedy elimination in `AlgoElim.lean` also decides
  whether a graph is chordal.

## The bonuses are indexed by vertices

Lemma B gives one bonus to each node of the clique tree, and each bonus needs one closure problem for every
vertex of the node outside `P`. In Lean the bonus of a vertex `i` outside `P` and `N` needs two closure
problems on the vertices before `i` that are joined to `i` through vertices up to `i`: one with `i` kept and
one with `i` deleted. A vertex of `P` has bonus `0`, and a vertex of `N` outside `P` has bonus `p`.
`opt_eq_clo` (`Bonus.lean`) proves for a perfect elimination order and disjoint `P` and `N` that the best
value of `p · c(G - S) - q · |S|` over the sets `S` that contain `P` and avoid `N` is one closure problem with
these bonuses as rewards. The proof is an induction on the first `m` vertices.

The closure problems are solved by minimum cuts, as in the written proof. Arcs of capacity `big` enforce the
forced memberships. This capacity is finite and exceeds the cost of every allowed set. The minimum cut
algorithm is proved in `Residual.lean`.

## Two chosen vertices replace the decoupling

Section 2 forces at least two components by Lemma C: it splits the graph at a tree edge and solves an inner
and an outer problem. Lean chooses two vertices `x < y`, forces them out of `S`, and forces `up x` and `up y`
into `S`. Both are then counted, so `G - S` has at least two components. Conversely every cut of `G` has two
counted vertices. So the maximum over these pairs is the maximum over the cuts.

## Local connectivity replaces the rank over GF(2)

Lemmas D1 and D2 compute the extra components after deleting `D` as `|A|` minus a rank over GF(2). Lean uses
the number `phi G D A = c(J - A) - c(J)`, where `J` is the subgraph of `G` induced on the ends of `D`, and
computes it by counting components.

* Let the vertex order be a perfect elimination order of `G`, let `A ⊆ D ⊆ E(G)`, and let all ends of `D` lie
  outside `S`. The proof in `Deletion.lean` shows that deleting `A` from `G - S` creates exactly `phi G D A`
  new components when every common neighbour outside `S` of the two ends of an edge in `A` is an end of `D`.
  If the ends of an edge of `A` stay joined in `G - S` after the deletion, a path between them contains a
  common neighbour of the two ends. That neighbour lies in `J`, and the argument repeats on the two shorter
  pieces of the path.
* No cycle space and no monotonicity of the rank are needed.

## `3^|F|` branches

Lean uses the variant of the remark after Lemma D3, without the choice `σ` of ends. There are `3^|F|` pairs
`A ⊆ D ⊆ F`, and `3^|F| ≤ 2^(3|F|)`. A pair gives one branch when `phi G D A ≥ 1`, and one branch for every
choice of two vertices `x < y` when `phi G D A = 0`.

In `Deletion.lean`, `branch_cut` gives the lower bound in Lemma D3. Let the vertex
order be a perfect elimination order of `G` and let `F ⊆ E(G)`. Every set `S`
feasible for a branch with the pair `A ⊆ D ⊆ F` is a cut of `G - F` whose scaled
value after all deletions is at least `obj G p q S + p · phi G D A`. If `S`
maximizes the inner objective `obj G p q` over the feasible sets of the branch,
this lower bound is the branch score. Further deletions can create extra components. For example,
take a triangle, let `F = D` consist of all three edges, put two of them in `A`
and take `p = q = 1`. All vertices survive. Removing `A` gives two components,
whereas removing `F` gives three. The branch scores two and the cut scores three.
The theorem `optCut_del` equates the maximum over branches with the cut optimum.
Together these results yield equality for a maximizing finite branch and a set `S`
that maximizes its inner objective.

The machine keeps a counter below `3^|F|` and reads the pair off the base-3 digits of
the counter. `solvesWithin_loop` (`Machine.lean`) proves that such a loop takes a number of steps linear in
the number of rounds and polynomial in the input length, which gives the factor `2^(3|F|)` and not a power of
it.

## All ratios of the grid are tried

Observation 0 finds `τ(G - F)` by binary search. Lean evaluates the scaled maximum at every pair `(p, q)` with
`0 ≤ p ≤ n` and `1 ≤ q ≤ n` and takes the least ratio with a nonnegative value (`tau_eq_grid`). This costs a
polynomial factor only.

## Machine steps

The written proof counts arithmetic operations. Lean counts the steps of a Turing machine with finitely many
stacks and proves every subroutine to be polynomial-time on such a machine, including the elimination order,
the minimum cuts, the arithmetic, and the reading and writing of the bit strings.

## The verifiers and the reduction

The written Lemmas E1 and E2 cover degrees `r ≥ 2` and `r ≥ 4`, respectively.
The reduction uses only `r = 6`. At that degree `gadget_inC` in `Gadget.lean`
proves both toughness equalities directly, including every single clique-edge
deletion. The broader degree ranges and the degree-one boundary are outside
the formal result. For the fixed negative instance, `B0_tau` uses at least six
components after the two designated vertices are removed. The exact count
of six in the written example is unnecessary for the strict bound `τ < 1`.

* The verifier for the complement of PRESERVE has no separate case for complete graphs. It accepts if the
  graph is not chordal, if `F` is not a set of edges, or if the certificate is a cut of `G - F` with ratio
  below `τ(G)`. Every cut is below `τ(G) = ∞`.
* The reduction has the instances of the cited theorem, the 6-regular bipartite graphs, as its only inputs, so
  it tests connectivity only. It takes as `X` the vertices joined to the first vertex by a walk of even
  length. The graph with no vertices has infinite toughness and is sent to the yes-instance from `K_{6,6}`.
* For the last sentence of part (3), Lean simulates the assumed machine for the polynomial number of steps of
  its time bound (`polyTime_of_solvesWithin` in `Machine.lean`) and reads from its output whether
  `τ(G - F) = 1`, which is `τ(G)` on the class `C`.
