# Formalization Status (`ChordalToughnessUnderEdgeDeletions`)

**Remaining barriers: 1, a cited theorem. It is a hypothesis of 6 of the 10 compared theorems. The
other 4 have no external hypothesis.**

`Challenge.lean` is the specification and contains ten proof placeholders.
`Solution.lean` imports the proved library, with all ten proofs in `Results.lean`.
The proved library uses neither `sorry` nor `native_decide`. The 1,094 axiom queries in
`Verify.lean` include all ten proofs and report only `propext`, `Classical.choice` and `Quot.sound`.

`comparator.json` selects ten theorems and zero definitions. The local specification audit
in the `kernel_audit` section of `receipt.json` separately checked 51 definition entries.

| # | Compared theorem | Status | Hypothesis |
|---|---|---|---|
| 1 | `chordal_deletion_algorithm` | proved | none |
| 2 | `chordal_polynomial` | proved | none |
| 3 | `preserve_inCoNP` | proved | none |
| 4 | `inC_polyTime` | proved | none |
| 5 | `preserve_coNPComplete` | proved under the hypothesis | `KatonaVarga` |
| 6 | `preserve_C_coNPComplete` | proved under the hypothesis | `KatonaVarga` |
| 7 | `preserve_C_coNPComplete_promise` | proved under the hypothesis | `KatonaVarga` |
| 8 | `no_polynomial_factor` | proved under the hypothesis | `KatonaVarga` |
| 9 | `no_polynomial_decision` | proved under the hypothesis | `KatonaVarga` |
| 10 | `chordal_toughness_deletion` | proved under the hypothesis | `KatonaVarga` |

`chordal_toughness_deletion` uses the hypothesis for its coNP-completeness clauses and its last clause
only. Items 1 to 4 state its other clauses without the hypothesis.

## The cited hypothesis `KatonaVarga`

- **Class:** `external_literature_not_in_mathlib`.
- **Statement:** recognizing 1-tough 6-regular bipartite graphs is coNP-complete under
  polynomial-time many-one reductions. The instances are the 6-regular bipartite graphs, given by the
  same bit strings as all graphs here, and the yes-instances are those with `1 ≤ τ`.
- **Citation:** Theorem 1.12 (see also Theorem 1.10), with `r = 6`, in G. Y. Katona and K. Varga, *Strengthening
  some complexity results on toughness of graphs*,
  [arXiv:1910.08752](https://arxiv.org/abs/1910.08752). The published statement is
  [Theorem 10](https://doi.org/10.7151/dmgt.2372), Discussiones Mathematicae Graph Theory 43 (2023), 401–419.
- **Why it is not proved here:** Mathlib has no complexity classes and no coNP-complete problem. A
  proof needs the Cook–Levin theorem for Mathlib's Turing machines and the chain of reductions of the
  paper.
- **What is proved here:** the whole passage from the cited theorem to the coNP-completeness of PRESERVE
  (`Gadget.lean`, `Reduce.lean`, `Verifier.lean`): the graphs of the reduction lie in `C`, the reduction
  runs in polynomial time and is correct on every 6-regular bipartite graph, and the verifiers for coNP
  are correct.

## Outside the compared statements

- The target counts arithmetic on bounded rationals as one step. The Lean statements count steps of
  Mathlib's Turing machines, which is the stronger bound.
- "P = coNP" is read as one inclusion: every language of bit strings in coNP is decidable in
  polynomial time.
