# Toughness of chordal graphs after edge deletions: an FPT algorithm and coNP-hardness of preservation (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

For a finite simple graph `H`, `c(H - S)` is the number of components left after deleting the vertex
set `S`, and `S` is a *cut* when `c(H - S) ≥ 2`. The *toughness* `τ(H)` is the least value of
`|S| / c(H - S)` over all cuts, and infinity when `H` has no cut. The *scattering number* `sc(H)` is the
largest value of `c(H - S) - |S|` over all cuts, and minus infinity when `H` has no cut. A graph is
*chordal* if it has no induced cycle of length at least four. PRESERVE asks, for a chordal graph `G` and
a set `F` of its edges, whether `τ(G - F) = τ(G)`.

## Scope and Verified Claims

The library imported by `Solution.lean` proves **10 of 10** compared theorems in `Results.lean`.
The proofs have no `sorry` or `native_decide` and use only `propext`, `Classical.choice` and
`Quot.sound`. The specification in `Challenge.lean` uses ten `sorry` placeholders.
`comparator.json` selects ten theorems and zero definitions. The 51 definition entries
belong to the local specification audit recorded in `receipt.json` under `kernel_audit`.

Six theorems have one hypothesis from the literature, `KatonaVarga`: items 5 to 10. The other 4 have
no external hypothesis.

1. `chordal_deletion_algorithm`. There are constants C and k and one Turing machine that, for every chordal graph G on n vertices and every set F of edges of G, computes the toughness of G - F, the scattering number of G - F and a cut S of G - F with |S|/c(G - F - S) equal to the toughness (no cut is returned exactly when the toughness is infinite), within C 2^(3|F|) (n + 1)^k steps.
2. `chordal_polynomial`. There are constants C and k and one Turing machine that, for every chordal graph G on n vertices, computes the toughness of G, a cut S of G with |S|/c(G - S) equal to the toughness (no cut is returned exactly when the toughness is infinite, that is, when G is complete), the scattering number of G and the table of the edges e of G with tau(G - e) = tau(G), within C (n + 1)^k steps.
3. `preserve_inCoNP`. PRESERVE is in coNP: the yes-instances are the pairs (G, F) with G chordal, F a set of edges of G and tau(G - F) = tau(G).
4. `inC_polyTime`. Membership of a triple (G, K, F) in the class C is decidable in polynomial time. (G, K, F) is in C when K is a clique of G, the vertices outside K are pairwise non-adjacent, F is the set of all edges of G with both ends in K, tau(G) = 1, and tau(G - e) = 1 for every e in F.
5. `preserve_coNPComplete`. If recognizing 1-tough 6-regular bipartite graphs is coNP-complete (the hypothesis KatonaVarga), then PRESERVE is coNP-complete. Its yes-instances are the pairs (G, F) with G chordal, F a set of edges of G and tau(G - F) = tau(G).
6. `preserve_C_coNPComplete`. If recognizing 1-tough 6-regular bipartite graphs is coNP-complete (the hypothesis KatonaVarga), then it is coNP-complete to decide whether a triple (G, K, F) is in C and has tau(G - F) = tau(G). The class C is described under inC_polyTime.
7. `preserve_C_coNPComplete_promise`. If recognizing 1-tough 6-regular bipartite graphs is coNP-complete (the hypothesis KatonaVarga), then it is coNP-complete to decide tau(G - F) = tau(G) when the instances are exactly the triples (G, K, F) in C. The class C is described under inC_polyTime.
8. `no_polynomial_factor`. If recognizing 1-tough 6-regular bipartite graphs is coNP-complete (the hypothesis KatonaVarga), then the following two do not both hold. (a) For some constants C and k, one Turing machine computes the outputs of part (1) for all pairs (G, F) such that (G, K, F) is in the class C (described under inC_polyTime) for some K, within C (|F| + 1)^k (n + 1)^k steps. (b) Some language of bit strings in coNP is not decidable in polynomial time.
9. `no_polynomial_decision`. If recognizing 1-tough 6-regular bipartite graphs is coNP-complete (the hypothesis KatonaVarga), then the following two do not both hold. (a) For some constants C and k, one Turing machine decides tau(G - F) = tau(G) for all triples (G, K, F) in the class C (described under inC_polyTime), within C (|F| + 1)^k (n + 1)^k steps. (b) Some language of bit strings in coNP is not decidable in polynomial time.
10. `chordal_toughness_deletion`. If recognizing 1-tough 6-regular bipartite graphs is coNP-complete (the hypothesis KatonaVarga), then all the statements above except no_polynomial_decision hold. This is the whole result in one statement. Only the coNP-completeness clauses and the last clause use the hypothesis.

## Reading of the statements

- Graphs on `n` vertices are `SimpleGraph (Fin n)`. A graph is given to a machine as `n` ones, a zero
  and its adjacency matrix; an edge set as the table of its pairs; a vertex set as `n` bits.
- Machines are Mathlib's Turing machines with finitely many stacks (`Turing.FinTM2`), and running times
  count their steps. The target counts arithmetic on rationals with numerators and denominators at most
  `n` as one step; each such operation takes polynomially many machine steps.
- Mathlib has no complexity classes, so P, NP, coNP and NP-hardness are defined here from
  `Turing.TM2ComputableInPolyTime`. "Unless P = coNP" is read as "unless every language of bit strings
  in coNP is decidable in polynomial time".
- `KatonaVarga` is the theorem of Katona and Varga that recognizing 1-tough 6-regular bipartite graphs
  is coNP-complete. It is not proved here. See `BARRIERS.md`.

## Layout

- `Challenge.lean`, `Solution.lean`, `comparator.json`: statements, proofs and configuration for the
  comparator.
- `ChordalToughnessUnderEdgeDeletions/Defs.lean`: the definitions, the same as in `Challenge.lean`.
- `Results.lean`: the 10 compared theorems.
- `Main.lean`: edge deletion, components, toughness, scattering number, machines, NP and coNP.
- `Shared.lean`: the scaled objective, elimination orders, closure problems, bonuses and branches.
- `Chordal.lean`: simplicial vertices, elimination orders and relabelling.
- `Bonus.lean`: components counted by their last vertices, and the bonus decomposition.
- `Deletion.lean`: the branches over the deleted edges, and the toughness from the scaled maxima.
- `Algo.lean`, `AlgoReach.lean`, `AlgoElim.lean`, `AlgoClosure.lean`: the chordality test, elimination
  orders, component counts and closure problems by minimum cuts, all in polynomial time.
- `Solver.lean` and its `Solver*.lean` parts: the algorithms of parts (1) and (2).
- `Verifier.lean`: the coNP verifiers and the recognition of `C`.
- `Gadget.lean`, `Reduce.lean`, `ReduceSide.lean`: the graphs of the reduction, the reduction and its
  consequences.
- `Machine.lean`, `Codec.lean`: loops and simulations of machines, and reading and writing bit strings.
- `Stack.lean`, `Tree.lean`, `Feasible.lean`, `Arith.lean`, `Residual.lean`, `Cuts.lean`,
  `Simulate.lean`: polynomial-time functions, minimum cuts and simulation, built on Mathlib's Turing
  machines.
- `Verify.lean`, `Sanity.lean`: printed axioms, and tests of the definitions.

`Stack.lean`, `Tree.lean`, `Feasible.lean`, `Arith.lean`, `Residual.lean` and `Cuts.lean` are adapted
from the package `DynamicFlows` by the same author (*Polynomial-time minimum cuts over all time with
one capacity change*). `Simulate.lean` is adapted from the package `TwoSidesColouringNumbersDeepen3` by
the same author. `sources/lean-proof.md` lists where the Lean proof departs from the written proof.

## Prior Work and Antecedents

- **Gyula Y. Katona and Kitti Varga**, *"Strengthening some complexity results on toughness of graphs"* (`https://arxiv.org/abs/1910.08752`) — Theorem 1.12 (see also Theorem 1.10), published as Theorem 10 in Discussiones Mathematicae Graph Theory 43 (2023), 401–419, doi:10.7151/dmgt.2372. For every fixed integer r >= 6, recognizing 1-tough r-regular bipartite graphs is coNP-complete. With r = 6 this is the hypothesis KatonaVarga.
- **Clément Dallard, Blas Fernández, Gyula Y. Katona, Martin Milanič and Kitti Varga**, *"On minimally tough chordal graphs"* (`https://arxiv.org/abs/2210.00383`) — Theorem 3.2, conditions 1 and 2. Characterizes when a single edge can be deleted without lowering a known toughness t. It gives no time bound for the optimization and no criterion for deleting several edges together.
- **Gyula Y. Katona and Kitti Varga**, *"Minimal toughness in special graph classes"* (`https://arxiv.org/abs/1802.00055`) — Theorem 4.2 and Lemma 4.3. Recognizes t-tough split graphs in polynomial time for each fixed positive rational t, and states that the complexity of the toughness of chordal graphs is open.
- **Lilian Markenzon and Christina F. E. M. Waga**, *"Linear time determination of the scattering number for strictly chordal graphs"* (`https://arxiv.org/abs/2101.02095`) — Theorem 12. The scattering number of a strictly chordal graph in linear time, with no edge deleted.
- **Hajo Broersma, Jiří Fiala, Petr A. Golovach, Tomáš Kaiser, Daniël Paulusma and Andrzej Proskurowski**, *"Linear-time algorithms for scattering number and Hamilton-connectivity of interval graphs"* (`https://arxiv.org/abs/1301.5953`) — Corollary 1. The scattering number and a scattering set of an interval graph in linear time, with no edge deleted.
- **Gyula Y. Katona and Humara Khan**, *"Minimally tough chordal graphs with toughness at most 1/2"* (`https://arxiv.org/abs/2209.00376`) — Theorem 10. Classifies the minimally t-tough chordal graphs with t <= 1/2. It does not reach the toughness-one instances of part (3).
- **J. Pascal Gollin, Martin Milanič and Laura Ogrin**, *"Minimal toughness in subclasses of weakly chordal graphs"* (`https://arxiv.org/abs/2603.05100`) — Theorem 1.1. Minimal toughness of P4-free graphs, a condition on every single edge, with no optimization after a joint deletion.
- **Douglas Bauer, Hajo Broersma and Edward Schmeichel**, *"Toughness in Graphs - A Survey"* (`https://doi.org/10.1007/s00373-006-0649-0`) — Page 18, Theorem 82 and the discussion before Theorem 83. The survey credits Woeginger with the use of submodular minimization for computing split graph toughness.
- **Gerhard J. Woeginger**, *"The toughness of split graphs"* (`https://doi.org/10.1016/S0012-365X(98)00156-3`) — Abstract. The toughness of a split graph in polynomial time, with no edge deleted.
- **Douglas Bauer, S. Louis Hakimi and Edward Schmeichel**, *"Recognizing tough graphs is NP-hard"* (`https://doi.org/10.1016/0166-218X(90)90001-S`) — Abstract; Discrete Applied Mathematics 28 (1990), 191-195. Recognizing t-tough graphs is NP-hard for every fixed positive rational t, on general inputs.
- **Jean-Claude Picard**, *"Maximal closure of a graph and applications to combinatorial problems"* (`https://doi.org/10.1287/mnsc.22.11.1268`) — Abstract; Management Science 22 (1976). The maximum-weight closure problem used by the algorithm of part (1).
- **D. R. Fulkerson and O. A. Gross**, *"Incidence matrices and interval graphs"* (`https://doi.org/10.2140/pjm.1965.15.835`) — Section 7 and Theorem 7.1; Pacific Journal of Mathematics 15 (1965). Every chordal (rigid circuit) graph has a simplicial vertex, with a citation of Dirac.
- **G. A. Dirac**, *"On rigid circuit graphs"* (`https://doi.org/10.1007/BF02992776`) — Abhandlungen aus dem Mathematischen Seminar der Universität Hamburg 25 (1961). Cited through Fulkerson and Gross, Section 7, for the existence of a simplicial vertex; the original text was not read.
- **Dieter Kratsch, Jenő Lehel and Haiko Müller**, *"Toughness, hamiltonicity and split graphs"* (`https://doi.org/10.1016/0012-365X(95)00190-8`) — End of Section 2 and Theorems 4.2 and 4.3, prose of the unofficial transcription. Recognizing one-toughness on bipartite graphs is coNP-complete. The example completes one side and the split graph test removes clique edges to construct a matching instance. Neither recognition problem takes a prescribed deletion set as input.
- **Fengwei Li, Xiaoyan Zhang and Hajo Broersma**, *"A polynomial algorithm for weighted scattering number in interval graphs"* (`https://doi.org/10.1016/j.dam.2019.01.004`) — Theorem 2.3. An O(n^4) algorithm for the weighted scattering number of interval graphs, with no edge deleted.
- **Vitorino**, *"Computing and Bounding the Scattering Number of Graphs"* (`https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/dd30b741-670e-4b44-b805-8f6552aa2559/content`) — Theorem 3.11; thesis, University of Waterloo (2026). The maximum of c(H - S) - |S| over nonempty S in time O(f(tw(H)) n). Chordal graphs have unbounded treewidth.
- **Li, Zhang and Zhang**, *"Vulnerability parameters of split graphs"* (`https://doi.org/10.1080/00207160701365721`) — Abstract. The scattering number of a split graph, with no edge deleted.
- **Lilian Markenzon and Christina F. E. M. Waga**, *"Toughness and Hamiltonicity of strictly chordal graphs"* (`https://doi.org/10.1111/itor.12319`) — Abstract and the restatement in Theorem 4 of arXiv:2101.02095. The toughness of a strictly chordal graph in linear time, with no edge deleted.
- **Hajo Broersma**, *"How tough is toughness?"* (`https://research.utwente.nl/files/6412568/362-1405-1-PB.pdf`) — Computational complexity discussion, chordal graphs. Lists the complexity of the toughness of chordal graphs as open.
- **Ali Uyar**, *"Fifty-Nine Open Problems from the Left to Solve Catalogue: Proofs of Special Cases, Counterexamples and Certified Computations"* (`https://doi.org/10.5281/zenodo.24765187`) — Section 2, pp. 5–6 (2026). Uyar reports exact toughness computations by separator dynamic programming and tests single deletions on random clique trees. The account gives no polynomial bound for the solver or parameterized bound for prescribed joint deletions.
- **Yi Yu**, *"Kriesell's conjecture holds when the vertices of degree larger than three lie on one edge"* (`https://doi.org/10.5281/zenodo.24907387`) — Lemma 5 and the proof of Theorem 2 (2026). Yu uses a tight set leaving an edge as a bridge to study degree restrictions in minimally one-tough graphs. The conclusions concern single edges.
- **Tim Kemp**, *"An algorithmic approach to a conjecture of Chvátal on toughness and hamiltonicity of graphs"* (`https://essay.utwente.nl/fileshare/file/82685/Kemp-MA-EEMCS.pdf`) — Master’s thesis, University of Twente (2020), Sections 4.4–4.5, equation (4.1) and Algorithm 4.2. Kemp enumerates subsets of a smaller graph to estimate toughness in a repeated-copy construction. The enumeration is exponential in the order of the smaller graph.

## Novelty

The algorithm of part (1) for every chordal graph and every deleted edge set, and the coNP-hardness of
PRESERVE under the single-edge promise of part (3), were not found in the searches logged, which do
not exclude an earlier source that they missed. The hardness rests on the cited theorem of Katona and
Varga.

## Verification

```sh
lake exe cache get
lake build ChordalToughnessUnderEdgeDeletions Solution
lake env lean ChordalToughnessUnderEdgeDeletions/Verify.lean
```

Companion page: https://mathdiscoveries.org/results/chordal-toughness-under-edge-deletions

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
