# Toughness of chordal graphs under edge deletions: proof

> This package omits the external scripts described here.

The statement and all definitions are those of `target.md`. Throughout,
`G` is chordal with vertex set `V`, `|V| = n`, and `F ⊆ E(G)`, `f = |F|`.
For `t ≥ 0` and a graph `H` define

    M_H(t) = max { t·c(H − S) − |S| : S a cut of H },   (max ∅ = −∞).

**Observation 0.** Let `H` be a graph with `|V(H)| ≤ n`; this holds for
`H = G − F`, the only graph to which the observation is applied. `M_H` is
nondecreasing in `t`. If `H` has a cut, then
`M_H(t) ≥ 0` iff `τ(H) ≤ t`, and `sc(H) = M_H(1)`. Every cut `S` has
`1 ≤ |S| + c(H − S)`, `|S| ≤ |V(H)| ≤ n`, and
`2 ≤ c(H − S) ≤ |V(H)| ≤ n`, so
`τ(H) ∈ Q_n = {a/b : 0 ≤ a ≤ n, 1 ≤ b ≤ n}`, a set of at most `(n+1)n`
values. So `τ(H) = min{t ∈ Q_n : M_H(t) ≥ 0}`, which a binary search over
sorted `Q_n` finds with `O(log n)` evaluations of `M_H`. If `M_H(n) = −∞`,
then `H` has no cut, so `τ(H) = ∞` and `sc(H) = −∞`.

Part (1) therefore reduces to evaluating `M_{G−F}(t)` for a given
`t = p/q ∈ Q_n` (in lowest terms, so `q ≤ n`) in time `4^f n^{O(1)}`, and
to recovering a maximizing cut. All quantities below are integer multiples
of `1/q`. We multiply them by `q` and work with integers of absolute value
at most `2n^2 + 2n`.

---

## 1. Clique trees, private sets, and the component formula (a)

Let `K_1, …, K_m` be the maximal cliques of `G` (`m ≤ n`, computable in
polynomial time from a perfect elimination ordering). A *clique tree* is a
tree `T` on `{1,…,m}` such that for every vertex `v` the nodes whose
cliques contain `v` form a subtree `T(v)`. A chordal graph has one. If `G`
is connected it is a maximum-weight spanning tree of the clique
intersection graph with weights `|K_i ∩ K_k|`. If `G` is disconnected, join
clique trees of its components by arbitrary tree edges; the property is
unaffected, because the cliques on the two sides share no vertex.

Root `T` at a node `ρ`. For `i ≠ ρ` with parent `π(i)`, put
`S_i = K_i ∩ K_{π(i)}`, and put `S_ρ = ∅`. Let `E_i = K_i \ S_i`. Let `T_i`
be the subtree of descendants of `i`, including `i`, and let
`V_i = ⋃_{k ∈ T_i} E_k`. For a vertex `v`, `top(v)` is the root of the
subtree `T(v)`.

**Facts.**

- (F1) `v ∈ E_i` iff `top(v) = i`. Hence the `E_i` partition `V`, and
  `E_i ≠ ∅`: a maximal clique is not contained in its parent's clique.
- (F2) `V_j = {v : top(v) ∈ T_j}`. If `v ∈ V_j`, then `T(v) ⊆ T_j`.
- (F3) `S_j ∩ V_j = ∅`: a vertex of `S_j` lies in `K_{π(j)}`, so its top
  is a proper ancestor of `j`.
- (F4) If `ab ∈ E(G)` with `a ∈ V_j` and `b ∉ V_j`, then `b ∈ S_j`.
  - Some clique `K_k` contains both `a` and `b`, and `k ∈ T(a) ⊆ T_j`.
  - `T(b)` contains `k ∈ T_j` and `top(b) ∉ T_j`, so it contains both `j`
    and `π(j)`. Thus `b ∈ S_j`.
- (F5) For `k ∈ T_j`, `S_k ⊆ V_j ∪ S_j` and `E_k ⊆ V_j`.
  - A vertex `v ∈ S_k` with `top(v) ∉ T_j` has `T(v)` containing `k` and a
    node outside `T_j`, so it contains `j` and `π(j)`. Hence `v ∈ S_j`.
- (F6) For `k ∉ T_j`, `S_k ∪ E_k ⊆ V \ V_j`, by (F2), since `T(v) ⊆ T_j`
  for every `v ∈ V_j`.

Call node `i` *counted* by `S ⊆ V` if `S_i ⊆ S` and `E_i ⊄ S`.

**Lemma A (component formula).** For every `S ⊆ V`, `c(G − S)` is the
number of nodes counted by `S`.

*Proof.* For a component `C` of `G − S`, let `T_C = ⋃_{v ∈ C} T(v)`.

`T_C` is connected, because adjacent vertices share a clique. Distinct
components give disjoint `T_C`, since a common node's clique would contain
adjacent vertices of both.

Let `i` be the root of `T_C`, and pick `v ∈ C` with `i ∈ T(v)`. Then
`top(v)` is an ancestor of `i` lying in `T_C`, so `top(v) = i` and
`v ∈ E_i \ S`. Suppose some `u ∈ S_i` survived. Then `u` is adjacent to
`v` (both lie in `K_i`), so `u ∈ C` and `π(i) ∈ T(u) ⊆ T_C`, which
contradicts the choice of `i`. So `i` is counted, and `C ↦ i` is
injective.

Conversely, let `i` be counted and pick `v ∈ E_i \ S`, with component `C`.
Suppose the root of `T_C` is not `i`. Then some `w ∈ C` has `T(w) ⊄ T_i`.
Walk along a path `v = v_0, v_1, …, v_l = w` inside `C`. Since
`T(v_0) ⊆ T_i`, there is a first index `s` with `T(v_s) ⊄ T_i`. The
subtree `T(v_s)` meets `T(v_{s−1}) ⊆ T_i`, so it contains both `i` and
`π(i)`. Then `v_s ∈ S_i ⊆ S`, a contradiction. So `i` is the image of
`C`. ∎

---

## 2. The bonus decomposition and one closure problem (b)

Fix `t = p/q ≥ 0`, and fix disjoint sets `P` (forced into `S`) and `N`
(forced out of `S`). A set `U` is *feasible* if `P ⊆ U` and `U ∩ N = ∅`.
We compute

    Opt(P, N) = max { t·c(G − S) − |S| : S feasible }.

For a node `j` and `A ⊆ S_j`, define

    G_j(A) = max over feasible U ⊆ V_j of
             t·#{k ∈ T_j : S_k ⊆ A ∪ U, E_k ⊄ U} − |U|.

Here "feasible `U ⊆ V_j`" means `P ∩ V_j ⊆ U ⊆ V_j \ N`, and we set
`max ∅ = −∞`. By (F5), the condition `[S_k ⊆ A ∪ U]` only ever involves
`A` and `U`. By Lemma A, and because `S_ρ = ∅` and `V_ρ = V`, we get
`Opt(P, N) = G_ρ(∅)`.

**Bonuses.** Process the nodes bottom-up. For a node `j`, assume the
numbers `b_k` are already defined for every `k ∈ T_j \ {j}`. Set

    Φ_j(A, U) = Σ_{k ∈ T_j \ {j}} b_k [S_k ⊆ A ∪ U] − |U|,
    H_j(A)    = max over feasible U ⊆ V_j of Φ_j(A, U),
    Q_j       = max over feasible U ⊆ V_j with E_j ⊄ U of Φ_j(S_j, U),
    b_j       = max(0, t + Q_j − H_j(S_j))     (b_j = 0 if Q_j = −∞).

Since `Q_j ≤ H_j(S_j)`, we have `0 ≤ b_j ≤ t`. There are two extreme
cases:

- If `E_j ⊆ P`, then `Q_j = −∞` and `b_j = 0`.
- If `E_j ∩ N ≠ ∅`, then every feasible `U` misses part of `E_j`, so
  `Q_j = H_j(S_j)` and `b_j = t`.

**Lemma B (flattening).** For every node `j` and every `A ⊆ S_j`,

    G_j(A) = max over feasible U ⊆ V_j of Σ_{k ∈ T_j} b_k [S_k ⊆ A ∪ U] − |U|
           = b_j [A = S_j] + H_j(A).

*Proof.* The second equality holds because `S_j ∩ V_j = ∅` (F3), so
`[S_j ⊆ A ∪ U] = [A = S_j]`. We prove the first by induction on `|T_j|`.

Write `U = Y ∪ ⋃_c U_c` over the children `c` of `j`, with `Y = U ∩ E_j`
and `U_c = U ∩ V_c`. Feasibility splits into one condition per part.

Take `k ∈ T_c`. Then `S_k ⊆ V_c ∪ S_c` by (F5), and
`S_c ⊆ K_j = S_j ∪ E_j`. On `S_j ∪ E_j` the set `A ∪ U` equals `A ∪ Y`.
Hence

    [S_k ⊆ A ∪ U] = [S_k ⊆ A_c ∪ U_c],   with A_c = (A ∪ Y) ∩ S_c,

and `[E_k ⊄ U] = [E_k ⊄ U_c]`. The counting function separates, so

    G_j(A) = max_Y ( t [A = S_j][E_j ⊄ Y] − |Y| + Σ_c G_c(A_c) ).

Apply the induction hypothesis to each `G_c(A_c)` and merge the maxima
again (same separation, read backwards):

    G_j(A) = max_U ( t [A = S_j][E_j ⊄ U] + Φ_j(A, U) ).

- If `A ≠ S_j`, this is `H_j(A)`.
- If `A = S_j`, it is `max(H_j(S_j), t + Q_j) = H_j(S_j) + b_j`. ∎

So `Opt(P, N) = b_ρ + H_ρ(∅)`. Each quantity `H_j(S_j)`, `H_ρ(∅)` and
`Q_j` is a maximum, over `U` with `P' ⊆ U ⊆ V' \ N`, of
`Σ β_k [R_k ⊆ U] − |U|`, where every reward `β_k ≥ 0`. The pieces are:

- `R_k = S_k ∩ V_j`;
- rewards with `R_k ∩ N ≠ ∅` are dropped;
- `P` is folded into a constant;
- for `Q_j`, take the maximum over `w ∈ E_j \ P` of the same problem with
  `w` also forced out.

This is the *selection* (maximum-weight closure) problem of Picard (1976).
After scaling by `q`, its maximum is exactly `Σ qβ_k` minus the capacity of
a minimum s–t cut in the following network. Here `R_k` and `U` are written
without their vertices in `P'`, whose scaled constant `−q|P'|` is added
afterwards:

- arcs `s → k` with capacity `qβ_k`;
- arcs `k → v` with capacity `∞` for `v ∈ R_k`;
- arcs `v → t'` with capacity `q`.

A finite cut picks a set of rewards `K'` and must then pay `q` for every
vertex of `⋃_{k ∈ K'} R_k`. Its value is `Σ_{k ∉ K'} qβ_k + q|U|`. So the
minimum cut equals `Σ qβ_k − q·max_U (Σ β_k [R_k ⊆ U] − |U|)`, and that
maximum needs `β_k ≥ 0`, which is where `b_k ≥ 0` is used. Dividing
`Σ qβ_k` minus the minimum cut by `q` gives the unscaled maximum. For
example, one reward `β = 3/2` with `R = {v}` and `q = 2` has minimum cut
`min(3, 2) = 2`, scaled maximum `3 − 2 = 1` and unscaled maximum `1/2`.

For each `j` we solve `1 + |E_j \ P|` such problems. Since
`Σ_j |E_j| = n`, one evaluation of `Opt(P, N)` takes `O(n)` min-cut
computations on networks with `O(n)` nodes and `O(n^2)` arcs.

**Lemma C (two-component witness).** `c(G − S) ≥ 2` iff there is a node
`j ≠ ρ` with all of the following:

- `S_j ⊆ S`;
- some `x ∈ V_j \ S`;
- some `y ∈ V \ (V_j ∪ S_j ∪ S)`.

*Proof.* (⇐) By (F4), every path from `x ∈ V_j` to `y ∉ V_j` leaves `V_j`
through a vertex of `S_j ⊆ S`. So `x` and `y` lie in different components.

(⇒) By Lemma A there are two counted nodes `i ≠ i'`. Let `j` be one of
them that is not an ancestor of the other; say the other is `i'`. Then
`j ≠ ρ`, `S_j ⊆ S`, and some `x ∈ E_j \ S ⊆ V_j \ S` exists.

Since `i' ∉ T_j`, (F6) gives `E_{i'} ⊆ V \ V_j`. Pick
`y ∈ E_{i'} \ S`. Then `y ∉ S_j`, because `S_j ⊆ S`. ∎

**Decoupling.** Define

    Opt≥2(P, N) = max { t·c(G − S) − |S| : S feasible, c(G − S) ≥ 2 }.

Fix `j ≠ ρ` with `S_j ∩ N = ∅`, and let `S ⊇ S_j`. By (F5) and (F6):

- the number of counted nodes in `T_j` depends only on `S ∩ V_j`;
- the number outside `T_j` depends only on `S \ V_j`.

The objective therefore splits as a sum of an inner and an outer term. Let
`W_j = V \ V_j`. The inner and outer maxima are

    In_j  = max_{x ∈ V_j \ P} Opt((P ∩ V_j) ∪ W_j, (N ∩ V_j) ∪ {x})
            + (n − |V_j|),
    Out_j = max_{y ∈ W_j \ (S_j ∪ P)} Opt((P \ V_j) ∪ S_j ∪ V_j,
                                          (N \ V_j) ∪ {y}) + |V_j|.

These work for the following reasons:

- In `In_j`, every vertex outside `V_j` is deleted. So no node outside
  `T_j` is counted, and the term `+(n − |V_j|)` returns their deletion
  cost.
- In `Out_j`, all of `V_j` is deleted, so no node of `T_j` is counted.

By Lemma C,

    Opt≥2(P, N) = max_{j ≠ ρ, S_j ∩ N = ∅} (In_j + Out_j),

which takes `O(n^2)` evaluations of `Opt`. A maximizer is recovered as
follows:

- record the maximizing `(j, x, y)`;
- recover an optimal `S` for each of the two `Opt` problems by
  self-reduction: fix vertices one at a time into `P` or `N`, keeping the
  optimum value;
- return `(S_in ∩ V_j) ∪ (S_out \ V_j)`.

---

## 3. Deleting the edges of F (d)

**Lemma D1 (cycle space).** Let `H` be chordal and `D ⊆ E(H)`. Then

    c(H − D) − c(H) = |D| − rank_{GF(2)} { τ ∩ D : τ a triangle of H },

where `τ ∩ D ∈ GF(2)^D` is the indicator vector of the edges of `τ` that
lie in `D`.

*Proof.* `c(H − D) − c(H)` equals the dimension of the space of edge cuts
of `H` supported in `D`. To see this, let `∂ : GF(2)^{V(H)} → GF(2)^{E(H)}`
be the linear map `(∂z)_{uv} = z_u + z_v`. The edge cuts of `H` are the
vectors `∂z`. The cut `∂z` is supported in `D` iff `z_u = z_v` for every
edge `uv` of `H − D`, that is, iff `z` is constant on each component of
`H − D`. These `z` form a space `Z` of dimension `c(H − D)`. The kernel of
`∂` consists exactly of the vectors constant on each component of `H`. It
has dimension `c(H)` and lies in `Z`, because every component of `H` is a
union of components of `H − D`. By rank–nullity, `∂(Z)`, the space of edge
cuts supported in `D`, has dimension `c(H − D) − c(H)`.

The cut space is the orthogonal complement of the cycle space. So this
dimension is `|D| − dim π_D(cycle space)`, where `π_D` is the coordinate
projection onto `D`.

In a chordal graph every cycle of length at least 4 has a chord, which
splits it into two shorter cycles whose GF(2)-sum is the original. So
triangles span the cycle space, and `π_D(cycle space)` is spanned by the
vectors `τ ∩ D`. ∎

**Lemma D2 (edge deletions).** Let `S ⊆ V`, and let `D ⊆ F` be a set of
edges both of whose ends lie outside `S`. For `e = uv ∈ D` put

    W_e = { w ∈ N_G(u) ∩ N_G(v) : uw ∉ D and vw ∉ D },
    A_D(S) = { e ∈ D : W_e ⊆ S },
    φ_D(A) = |A| − rank_{GF(2)} { ρ ∩ A : ρ ∈ L_D },

where `L_D` is the set of vectors `τ ∩ D` over triangles `τ` of `G` with at
least two edges in `D`. Then

    c((G − S) − D) = c(G − S) + φ_D(A_D(S)).

`φ_D` is nondecreasing in `A`.

*Proof.* Apply Lemma D1 to the chordal graph `H = G − S`. The triangles of
`H` that carry an edge of `D` are of two kinds:

- *At least two `D`-edges.* All three vertices are ends of `D`-edges, so
  the triangle survives. These give exactly the rows `L_D`.
- *Exactly one `D`-edge `e = uv`.* The third vertex `w` lies in `W_e`, the
  triangle survives iff `w ∉ S`, and its row is the unit vector `1_e`.

So the row space is spanned by `L_D` together with `{1_e : e ∉ A_D(S)}`.
Quotienting out the coordinates in `D \ A_D(S)`, its rank is
`|D \ A_D(S)| + rank{ρ ∩ A_D(S) : ρ ∈ L_D}`. Lemma D1 then gives the
formula.

`φ_D(A)` is the dimension of `{z ∈ GF(2)^A : z ⊥ ρ ∩ A for every ρ ∈ L_D}`,
which can only grow as `A` grows. ∎

If `D = D(S)` is the set of edges of `F` with both ends outside `S`, then
every other edge of `F` already lost an endpoint. So

    c(G − F − S) = c(G − S) + φ_{D(S)}(A_{D(S)}(S)).          (★)

**The branches.** A branch is a triple `β = (D, σ, A)`, where:

- `D ⊆ F`;
- `σ` picks one endpoint of each edge of `F \ D`;
- `A ⊆ D`.

It imposes `P_β = σ ∪ ⋃_{e ∈ A} W_e` and `N_β = V(D)`, the ends of the
edges in `D`. Let `φ_β = φ_D(A)` and define

    val(β) = p·φ_β + q·Opt(P_β, N_β)     if φ_β ≥ 1,
    val(β) = p·φ_β + q·Opt≥2(P_β, N_β)   if φ_β = 0.

Here `t = p/q`, `p ≥ 0` and `q > 0`. The optima in Section 2 are unscaled.
An infeasible branch has value `−∞`.

Call `S` *admissible* for `β` if `P_β ⊆ S`, `S ∩ N_β = ∅` and, when
`φ_β = 0`, also `c(G − S) ≥ 2`. These are the sets over which the inner
optimum `Opt` or `Opt≥2` in `val(β)` is taken. So `val(β)/q` is the maximum
of `t(c(G − S) + φ_β) − |S|` over all `S` admissible for `β`.

**Lemma D3.** `max_β val(β) = q·M_{G−F}(t)`. For every branch of finite
value, an admissible set `S` maximizing its inner objective is a cut of
`G − F` with

    t·c(G − F − S) − |S| ≥ val(β)/q.

For a maximizing branch of finite value this is equality, since the
left side is at most `M_{G−F}(t)`.

*Proof.* *Lower bound.* Let `S` be admissible for `β`. Then:

- `σ ⊆ S` and `V(D) ∩ S = ∅` give `D(S) = D`;
- `W_e ⊆ S` for `e ∈ A` gives `A ⊆ A_D(S)`.

By (★) and monotonicity, `c(G − F − S) ≥ c(G − S) + φ_β`.

- If `φ_β ≥ 1`, then `D ≠ ∅`, so `S ≠ V` and `c(G − S) ≥ 1`. Hence
  `c(G − F − S) ≥ 2`, and `S` is a cut of `G − F`.
- If `φ_β = 0`, then `c(G − S) ≥ 2` because `S` is admissible. So `S` is a
  cut of `G`, hence of `G − F`, because deleting edges does not decrease
  `c`.

Since `t ≥ 0`, in both cases
`t·c(G − F − S) − |S| ≥ t(c(G − S) + φ_β) − |S|`.

*Upper bound.* Let `S*` be a cut of `G − F`. Choose:

- `D = D(S*)`;
- `σ` as an endpoint in `S*` of each edge of `F \ D`;
- `A = A_D(S*)`.

Then `S*` is feasible for this branch, and by (★)
`c(G − F − S*) = c(G − S*) + φ_β`.

- If `φ_β ≥ 1`, then `val(β) ≥ q(t·c(G − F − S*) − |S*|)`.
- If `φ_β = 0`, then `c(G − S*) = c(G − F − S*) ≥ 2`, so `S*` is admissible
  in `Opt≥2` and the same inequality holds. ∎

*Remark (the endpoint choice σ is optional).* Drop `σ`, keep `N = V(D)`
and `P = ⋃_{e∈A} W_e`, and range over all `D ⊆ F`. Lemma D3 still holds:

- every feasible `S` has `D ⊆ D(S)`;
- `G − F − S` is a spanning subgraph of `(G − S) − D`, so
  `c(G − F − S) ≥ c((G − S) − D) = c(G − S) + φ_D(A_D(S))` by Lemma D2,
  which is stated for any such `D`;
- the exact branch `D = D(S*)` is still present.

This gives `3^f` branches instead of `4^f`. The finite tests confirm that
the variant without `σ` returns the same values (Section 7).

**Counting.** The number of branches is
`Σ_{D ⊆ F} 2^{|F \ D|} 2^{|D|} = 4^f ≤ 2^{3f}`. Each branch needs:

- the sets `W_e`;
- the at most `O(n^3)` rows of `L_D`;
- a GF(2) rank on `f` coordinates;
- one `Opt` or one `Opt≥2`.

All of this is polynomial in `n`.

## 4. Proof of (1)

1. Compute `M_{G−F}(1) = sc(G − F)` by Lemma D3.
2. Binary search over `Q_n` for `τ(G − F)`, as in Observation 0.
3. If the toughness is finite, at `t = τ(G − F)` take a maximizing branch and recover a set `S` that
   attains its value, using the self-reduction for `Opt` or the witness
   recovery for `Opt≥2`.

By Lemma D3, `t·c(G − F − S) − |S| ≥ M_{G−F}(t) ≥ 0`. A strictly positive
value would give a cut of ratio below `τ`, so equality holds. Hence
`|S| = τ·c(G − F − S)`, and `S` is an optimal cut.

When `τ = 0`, this reads `S = ∅` and `G − F` is disconnected.

The total time is `4^f · O(log n) · n^{O(1)} ⊆ 2^{3|F|} n^{O(1)}`.

**Edge cases.**

- **No vertices.** The clique tree is empty, `M = −∞`, `τ = ∞`,
  `sc = −∞`, and no cut is returned.
- **One-node tree.** When `G` is complete there is no `j ≠ ρ`, so
  `Opt≥2 = −∞`. Only branches with `φ_β ≥ 1` contribute, and these are
  exactly the cuts that `F` creates.
- **`G − F` complete.** A finite branch would produce a cut, so
  all values are `−∞`, `τ = ∞`, and `sc = −∞`.
- **`G − F` disconnected.** `S = ∅` is a cut with value `0` at `t = 0`, so
  `τ = 0`.
- **`F = E(G)`.** Covered by the general argument.
- **`t = 0`.** All bonuses vanish, and the bounds above only used
  `t ≥ 0`.

**Arithmetic.** For `t = p/q ∈ Q_n`, every scaled quantity is an integer.
Each reward `qb_k` lies in `[0, p] ⊆ [0, n]`. Every flow value, objective
value and comparison is an integer of absolute value at most `2n^2 + 2n`.
The binary search only manipulates the candidates `a/b` with
`a, b ≤ n`.

## 5. Proof of (2)

- **`τ(G)`, an optimal cut, and `sc(G)`.** Take `F = ∅` in (1): one
  branch, polynomial time.
- **Toughness-preserving edges.** For each of the at most `n^2/2` edges,
  run (1) with `F = {e}`, which has 4 branches, and compare with `τ(G)`
  (with `∞ = ∞`).
- **`K_n` with `n ≥ 2`.** `K_n − e` is not complete, so `τ(K_n − e)` is
  finite while `τ(K_n) = ∞`, and the reported set is empty. For `n ≤ 1`
  there are no edges.

## 6. Proof of (3)

**Monotonicity.** `G − F` is a spanning subgraph of `G`. Every cut `S` of
`G` is a cut of `G − F` with `c(G − F − S) ≥ c(G − S)`, so
`τ(G − F) ≤ τ(G)`.

**PRESERVE ∈ coNP.** Chordality is checkable in polynomial time. There are
two cases:

- *`G` complete.* Then `τ(G) = ∞`, and the answer is yes iff `G − F` has
  no cut, iff `F = ∅`.
- *Otherwise.* `τ(G)` is computed in polynomial time by (2). The answer is
  no iff some cut `S` of `G − F` has `|S| < τ(G)·c(G − F − S)`. Such an
  `S` is a polynomially checkable certificate for the complement.

**The construction.** Let `B` be a connected `r`-regular bipartite graph
with sides `X`, `Y`, and `|X| = |Y| = N`. Let `G(B)` be `B` with all edges
inside `X` added. It is split, with clique `X` and independent set `Y`,
hence chordal, and `G(B) − E(X) = B`.

**Lemma E1.** If `r ≥ 2`, then `τ(G(B)) = 1`.

The hypothesis `r ≥ 2` cannot be weakened to `r ≥ 1`. The only connected
1-regular bipartite graph is `B = K_2`, with `N = 1`, and then
`G(B) = K_2` is complete, so `τ(G(B)) = ∞`.

*Proof.* *Size of the sides.* A vertex `x ∈ X` has `r` distinct
neighbours, all in `Y`. So `N = |Y| ≥ r ≥ 2`. Counting edges,
`r|X| = |E(B)| = r|Y|`, so `|X| = |Y| = N`.

*Upper bound.* Delete `S = X`. What remains is `Y`, which is independent
in `G(B)`, so `G(B) − X` consists of `N ≥ 2` isolated vertices. Hence `X`
is a cut of `G(B)` with `|X|/c(G(B) − X) = N/N = 1`, and `τ(G(B)) ≤ 1`.

*Lower bound.* Let `S` be a cut and `R = X \ S`.

- *`R = ∅`.* Then `X ⊆ S`, so `|S| ≥ N`, and the survivors are the
  isolated vertices of `Y \ S`. So `c = |Y \ S| ≤ N ≤ |S|`.
- *`R ≠ ∅`.* Put `X' = X ∩ S` and `I = {y ∈ Y \ S : N_B(y) ⊆ X'}`. The
  set `R` is a nonempty clique of `G(B) − S`. Each surviving `y ∈ Y \ I`
  has a neighbour in `R`. So `R` and these vertices form one component.
  Each `y ∈ I` has no surviving neighbour, because `Y` is independent and
  `N_B(y) ⊆ S`. So it is an isolated vertex. Hence `c = 1 + |I|`, and
  `|I| ≥ 1` because `S` is a cut.

  Each vertex of `I` sends its `r` edges into `X'`. Each vertex of `X'`
  receives at most `r` of them. So `r|I| ≤ r|X'|`, and `|I| ≤ |X'|`
  because `r ≥ 1`. If `|I| = |X'|`, every
  edge at `X'` ends in `I` and every edge at `I` ends in `X'`. Then
  `X' ∪ I` is a nonempty union of components of the connected graph `B`,
  so it is all of `V(B)`. That forces `X' = X`, contradicting `R ≠ ∅`.

  Hence `|S| ≥ |X'| ≥ |I| + 1 = c`. ∎

**Lemma E2.** If `r ≥ 4`, then `τ(G(B) − e) = 1` for every
`e = xx' ∈ E(X)`.

*Proof.* Let `H = G(B) − e`. Since `r ≥ 4 ≥ 2`, Lemma E1 applies to `B`,
and `N ≥ r ≥ 4`.

*Upper bound.* Both ends of `e` lie in `X`, so `H − X = G(B) − X`, which
is `N ≥ 2` isolated vertices. So `X` is a cut of `H` of ratio `1`.

*Lower bound.* Let `S` be a cut of `H` and `R = X \ S`. We show
`|S| ≥ c(H − S)`.

*Case `R = ∅`.* Then `X ⊆ S`, so both ends `x, x'` of `e` lie in `S`.
Deleting `S` removes `e` together with its ends, so `H − S = G(B) − S` as
graphs. Hence `S` is a cut of `G(B)` with the same component count, and
Lemma E1 gives `|S| ≥ c(G(B) − S) = c(H − S)`.

*Case `R ≠ ∅` and `R ≠ {x, x'}`.* Then `R` induces a connected subgraph
of `H − S`:

- if `R` misses `x` or `x'`, then `R` is a nonempty clique of `H`, since
  `e` is the only edge of `G(B)[X]` absent from `H`;
- if `R` contains both `x` and `x'`, then `|R| ≥ 3`, and any third vertex
  `z ∈ R` is adjacent in `H` to both `x` and `x'`, and to every other
  vertex of `R`.

The graphs `H − S` and `G(B) − S` differ only in the edge `e` (when both
ends survive), and both ends of `e` then lie in the connected set `R` of
`H − S`. So the two graphs have the same components. Hence `S` is a cut of
`G(B)` with `c(G(B) − S) = c(H − S)`, and Lemma E1 gives
`|S| ≥ c(H − S)`.

*Case `R = {x, x'}`.* Let `Z = S ∩ Y`, so `S = (X \ {x, x'}) ∪ Z` and
`|S| = (N − 2) + |Z|`. Let `I_0` be the set of `y ∈ Y \ Z` with no
neighbour in `{x, x'}`. Every surviving vertex of `Y \ I_0` is adjacent to
`x` or to `x'`, and `Y` is independent. So the components of `H − S` are:

- the singletons `{y}` for `y ∈ I_0`;
- the component of `x` and the component of `x'`, which may coincide.

So `c(H − S) ≤ 2 + |I_0|`. The `r` vertices of `N_B(x) ⊆ Y` lie outside
`I_0`, so `|I_0| ≤ N − r`. Therefore

    |S| − c(H − S) ≥ (N − 2 + |Z|) − 2 − (N − r) = r − 4 + |Z| ≥ 0,

using `r ≥ 4`. In all three cases `|S| ≥ c(H − S)`, so `τ(H) ≥ 1`, and
with the upper bound `τ(H) = 1`. ∎

*Where the hypotheses are used.* Lemma E1 is invoked with `r ≥ 2` in every
case: inside Lemma E2 (where `r ≥ 4`), for the instances `G(B)` produced
by the reduction (where `r = 6`), and for `G(B_0)` (where `r = 6`). Lemma
E2 is invoked only with `r = 6`. The reduction never uses `r < 6`.

**Reduction.** Katona and Varga (arXiv:1910.08752, *Strengthening some
complexity results on toughness of graphs*) proved:

> For any integer r ≥ 6, recognizing 1-tough r-regular bipartite graphs is
> coNP-complete.

(This sentence is quoted from the abstract at
https://arxiv.org/abs/1910.08752, checked on 2026-12-23. The same abstract
states the result again as "the problem of recognizing 1-tough r-regular
bipartite graphs" being coNP-complete for `r ≥ 6`.)

We use `r = 6`. Given `B`, test in polynomial time whether it is
6-regular, bipartite and connected.

- *Connected 6-regular bipartite `B`.* The bipartition `(X, Y)` is unique
  up to swapping sides, and `|X| = |Y| = N ≥ 6`. Output `(G(B), X, E(X))`.
- *Any other input.* It is not a 1-tough 6-regular bipartite graph,
  because a disconnected graph has toughness `0`. Output the fixed
  no-instance `(G(B_0), X_0, E(X_0))` described below.

The graph with no vertices is the one degenerate input. It is mapped to
`(G(K_{6,6}), X, E(X))` or to the fixed no-instance, according to whether
the source problem's convention counts it as 1-tough.

`G(K_{6,6})` is a yes-instance, because `τ(K_{6,6}) = 1 = τ(G(K_{6,6}))`.

**The image lies in C.** Every output is split, with `F = E(K)` for the
clique `K = X`. Lemmas E1 and E2 with `r = 6 ≥ 4` give `τ(G) = 1` and
`τ(G − e) = 1` for every `e ∈ F`.

**Correctness.** `G(B) − F = B`, and `S = X` shows `τ(B) ≤ 1`. Hence

    τ(G(B) − F) = τ(G(B)) = 1   iff   τ(B) ≥ 1   iff   B is 1-tough.

**The fixed no-instance `B_0`.** Take six disjoint copies of
`K_{6,6} − p_0q_0`. In copy `c`, the vertices are `p_{c,0..5}` and
`q_{c,0..5}`. Add a vertex `u` adjacent to every `q_{c,0}`, and a vertex
`w` adjacent to every `p_{c,0}`. Then:

- `B_0` has 74 vertices, sides `{p} ∪ {u}` and `{q} ∪ {w}` of 37 each,
  and 222 edges;
- it is bipartite and 6-regular;
- it is connected, since each copy is connected and `u` meets all copies;
- `B_0 − {u, w}` has 6 components, so `τ(B_0) ≤ 2/6 < 1`.

By Lemmas E1 and E2, `(G(B_0), X_0, E(X_0))` lies in C and is a
no-instance.

**Membership in C is decidable in polynomial time.** Given `(G, K, F)`:

- check that `K` is a clique and `V \ K` is independent;
- check that `F` is the set of edges inside `K`;
- compute `τ(G)` and every `τ(G − e)` for `e ∈ F` by (2), and compare
  with `1`.

`G` is split, hence chordal, once the first check passes, so (2) applies.
A complete `G` is never in C, because then `τ(G) = ∞ ≠ 1`. This covers
the degenerate triples, such as `K = ∅` (then `F = ∅`), and complete `G`
with `F` nonempty.

The restricted language is `{(G, K, F) ∈ C : τ(G − F) = τ(G)}`. It is in
coNP: a string outside C is rejected in polynomial time, and for a triple
in C a cut `S` of `G − F` with `|S| < c(G − F − S)` certifies a
no-answer. With the reduction above, PRESERVE restricted to C is
coNP-complete.

**Consequence.** Suppose an algorithm computed `τ(G − F)` for chordal `G`
in time `poly(|F|)·n^{O(1)}`, at least on the instances in C. Since
`|F| ≤ n^2`, it would decide PRESERVE on C in polynomial time. Then
`coNP ⊆ P`, so `P = coNP`. On every instance in C, each single edge of
`F` can be deleted without changing the toughness. ∎

---

## 7. Computational evidence

The external script is standalone: it uses no network, reads no other file, and
exits 0 only when every check passes. It takes about 15 s. The longer
runs are in the external script. That script imports the external script and
writes one record per task to `logs/<task>.json`.

Correctness was compared in exact rationals against brute force over all
`2^n` vertex subsets. A run counts as correct when:

- `τ(G − F)` agrees;
- `sc(G − F)` agrees;
- the returned cut is one of the brute-force optimal cuts.

The chordal graph counts per `n` (`1, 1, 2, 4, 10, 27, 94, 393, 2119, 14524` for `n = 0..9`) agree with OEIS A058862.

**Checks inside the external script.**

| check | scope | result |
|---|---|---|
| (1) exhaustive | all chordal graphs on ≤ 5 vertices with \|F\| ≤ 2, and on 6 vertices with \|F\| ≤ 1 | 1,324 instances, 0 mismatches |
| (1) random | 36 random chordal graphs on 7–11 vertices, \|F\| ≤ 3 | 0 mismatches |
| edge cases | empty graph, `K_1`, `K_5`, `K_n − e`, `F = E(G)`, disconnected `G`, a one-node clique tree with `G − F` noncomplete | all pass |
| Lemma A, Lemma C | every `S`, all chordal graphs on ≤ 6 vertices | 7,083 checks each, 0 failures |
| Lemma D2 | `c(G − F − S) = c(G − S) + φ_{D(S)}(A(S))`, every `S`, ≤ 5 vertices, 1 ≤ \|F\| ≤ 3 | 32,348 checks, 0 failures |
| Lemma B | `G_j(A) = b_j[A = S_j] + H_j(A)` and `0 ≤ b_j ≤ t`, every node, every `A`, ≤ 5 vertices, `t ∈ {0, 1/3, 1, 5/2}` | 744 checks, 0 failures |
| closure | min-cut closure vs enumeration | 300 random instances, 0 failures |
| `3^{\|F\|}` variant | branches without `σ` vs brute force, ≤ 5 vertices, 1 ≤ \|F\| ≤ 2 | 527 instances, 0 mismatches |
| mutants | each of five steps disabled in turn | every mutant detected |
| Lemma E1 | boundary `r = 1` (`G(K_2) = K_2`, `τ = ∞`); `τ(G(B)) = 1` for `r = 2` (the five cycles `C_{2N}`, `N = 2..6`) and four `r = 3` graphs (one with `N = 3`, one with `N = 4`, two with `N = 5`) | `K_2` and 9 graphs with `r ≥ 2`, pass |
| Lemma E2 | `\|S\| ≥ c(H − S)` for every cut, split by case `R = ∅`, `R ≠ ∅, {x, x'}`, `R = {x, x'}`; `r ≥ 4`, `N ≤ 5` | 3 graphs, all three cases met, pass |
| (3) | `τ(G(B)) = 1 = τ(G(B) − e)`, embedded `r = 4..6` graphs `B` | 49 graphs, 1,161 clique edges, pass |
| `B0` | 74 vertices, 6-regular, bipartite 37 + 37, connected; `c(B0 − {u, w}) = 6` | pass |

**Extended runs (the external script).**

| task | scope | result |
|---|---|---|
| `exh2` | all 2,651 chordal graphs on ≤ 8 vertices, every `F` with \|F\| ≤ 2 | 226,034 instances, 0 mismatches |
| `exh3` | all 532 chordal graphs on ≤ 7 vertices, every `F` with \|F\| = 3 | 66,950 instances, 0 mismatches |
| `rand` | 360 random chordal graphs on 9–14 vertices, \|F\| ≤ 3 | 0 mismatches |
| `dt` | all 4,433 connected noncomplete chordal graphs on ≤ 9 vertices with `τ > 1/2`: `τ(G)`, `τ(G − e)` for every edge, and the count `d_t` of preserving edges | 87,528 edge instances, 0 mismatches |
| `nosig` | the `3^{\|F\|}` variant, all chordal graphs on ≤ 7 vertices, \|F\| ≤ 2 | 26,366 instances, 0 mismatches |
| `mut` | 139 chordal graphs on ≤ 6 vertices, \|F\| ≤ 2 | 3,673 instances; see below |
| `e1` | Lemmas E1 and E2 by brute force on all connected `r`-regular bipartite graphs with `r ≤ N ≤ 6`, `r = 2..5`, and on `K_2` for `r = 1` | see below |
| `gb` | all connected `r`-regular bipartite `B`, `4 ≤ r ≤ 6`, `N ≤ 9` | see below |
| `b0` | `sc(G(B0))` and `sc(G(B0) − e)` for 5 sampled clique edges | see below |

Mutation tests. Each step is disabled in turn, and the mismatches against
brute force are counted over the 3,673 instances. For the bonuses, the
disabled step is the comparison of `t + Q_j` with `H_j(S_j)`: the altered
program sets `b_j = t` whenever `Q_j` is finite and keeps `b_j = 0` when
`Q_j = −∞`.

| disabled step | mismatches |
|---|---|
| D-branching (only `D = F`) | 899 |
| forced deletions `W_e ⊆ S` | 2,865 |
| the `φ ≥ 1` rule (always `Opt≥2`) | 1,618 |
| bonuses (`b_j = t` if `Q_j` is finite, `b_j = 0` if `Q_j = −∞`) | 23 |
| triangle rows (`φ = \|A\|`) | 978 |
| endpoint choice `σ` | 0: it is redundant (Remark in Section 3) |

Lemmas E1 and E2 (`logs/e1.json`, all connected `r`-regular bipartite graphs with `r ≤ N ≤ 6`). For `r = 1` the only graph is
`B = K_2`, and `τ(G(B)) = ∞`, which is why E1 needs `r ≥ 2`. For
`r = 2` (5 graphs), `r = 3` (10), `r = 4` (6) and `r = 5` (2),
`τ(G(B)) = 1` and `min_e τ(G(B) − e) = 1`, and every cut satisfies
`|S| ≥ c` in each case of the E2 split. In the case `R = {x, x'}`, the
minimum of `|S| − c` over cuts was `0` for `r = 2`, between `0` and `2`
for `r = 3`, at least `1` for `r = 4`, and `6` for `r = 5`. So in these
graphs `τ(G(B) − e) = 1` also holds for `r = 2, 3`. Lemma E2 is stated and
proved only for `r ≥ 4`.

Hardness graphs (`logs/gb.json`). The graphs `B` are all connected
`r`-regular bipartite graphs with `N` vertices on each side, enumerated
with `genbg` (nauty) up to colour-preserving isomorphism.

| N | r = 4 | r = 5 | r = 6 |
|---|---|---|---|
| 4 | 1 | – | – |
| 5 | 1 | 1 | – |
| 6 | 4 | 1 | 1 |
| 7 | 16 | 4 | 1 |
| 8 | 193 | 51 | 7 |
| 9 | 3528 | 3529 | 224 |

For all 7,562 graphs `B`, `τ(G(B)) = 1` and `τ(G(B) − e) = 1` for every
one of the 269,701 clique edges `e`. For `N ≤ 7` (30 graphs) this was
checked by brute force. For `N ≥ 8` (7,532 graphs) it was checked with the
algorithm of (1), using that a noncomplete graph has `τ = 1` iff `sc = 0`.
On 7 sampled graphs with `N = 8`, brute force agreed with the algorithm.

The fixed no-instance `B0` (`logs/b0.json`):

- has 74 vertices and 222 edges;
- is 6-regular, bipartite with sides 37 + 37, and connected;
- satisfies `c(B0 − {u, w}) = 6`, so `τ(B0) ≤ 1/3`;
- satisfies `sc(G(B0)) = 0`, so `τ(G(B0)) = 1`, computed with the algorithm of (1);
- satisfies `sc(G(B0) − e) = 0`, so `τ(G(B0) − e) = 1`, for 5 sampled clique edges `e`, given as pairs of positions in `X`: `(0, 1)`, `(5, 30)`, `(36, 2)`, `(10, 11)`, `(20, 33)`. This run took 376 s and is not part of the external script.

Failures in all runs: 0.
