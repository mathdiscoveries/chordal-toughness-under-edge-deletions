/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChordalToughnessUnderEdgeDeletions.Verifier
public import ChordalToughnessUnderEdgeDeletions.Reduce

/-! # The results

The statements of `Challenge.lean`, proved from the algorithms, the verifiers and the
reduction. -/
@[expose] public section
namespace ChordalToughnessUnderEdgeDeletions

/-! ## Part (1): deleting edges from a chordal graph -/

/-- Part (1). One machine computes, for every chordal graph `G` on `n` vertices and every set `F`
of edges of `G`, the toughness `τ(G - F)`, the scattering number `sc(G - F)` and an optimal cut of
`G - F` (`none` exactly when `τ(G - F)` is infinite), within `C · 2^(3|F|) · (n + 1)^k` steps. -/
theorem chordal_deletion_algorithm : ∃ C k : ℕ, SolvesWithin encDel
    (fun x => Chordal x.graph ∧ (x.F : Set (Sym2 (Fin x.n))) ⊆ x.graph.edgeSet)
    (fun x y => ∃ S, OptimalCut (del x.graph x.F) S ∧
      y = tauCode (tau (del x.graph x.F)) ++ scCode (sc (del x.graph x.F)) ++ cutCode S)
    (fun x => C * 2 ^ (3 * x.F.card) * (x.n + 1) ^ k) :=
  chordal_deletion_algorithm_of

/-! ## Part (2): chordal graphs in polynomial time -/

/-- Part (2). One machine computes, for every chordal graph `G` on `n` vertices, `τ(G)`, an
optimal cut of `G` (`none` exactly when `τ(G)` is infinite), `sc(G)`, and the table of the edges
`uv` of `G` with `τ(G - uv) = τ(G)`, within `C · (n + 1)^k` steps. -/
theorem chordal_polynomial : ∃ C k : ℕ, SolvesWithin encGraph (fun Γ => Chordal Γ.graph)
    (fun Γ y => ∃ S, OptimalCut Γ.graph S ∧
      y = tauCode (tau Γ.graph) ++ cutCode S ++ scCode (sc Γ.graph) ++
        rows fun u v => Γ.graph.Adj u v ∧ tau (del Γ.graph {s(u, v)}) = tau Γ.graph)
    (fun Γ => C * (Γ.n + 1) ^ k) :=
  chordal_polynomial_of

/-! ## Part (3): PRESERVE -/

/-- PRESERVE is in coNP. -/
theorem preserve_inCoNP : InCoNP encDel Preserve :=
  preserve_inCoNP_of

/-- Membership in `C` is decidable in polynomial time. -/
theorem inC_polyTime : PolyTimeDecidable encTriple fun x => InC x.graph x.K x.F :=
  inC_polyTime_of

/-- With the cited theorem, PRESERVE is coNP-complete. -/
theorem preserve_coNPComplete (h : KatonaVarga) : IsCoNPComplete encDel Preserve :=
  ⟨preserve_inCoNP_of, preserve_npHard h⟩

/-- With the cited theorem, PRESERVE restricted to `C` is coNP-complete, as the language of the
triples `(G, K, F)` in `C` with `τ(G - F) = τ(G)`. -/
theorem preserve_C_coNPComplete (h : KatonaVarga) :
    IsCoNPComplete encTriple fun x =>
      InC x.graph x.K x.F ∧ tau (del x.graph x.F) = tau x.graph :=
  ⟨preserveC_inCoNP, preserveC_npHard h⟩

/-- With the cited theorem, PRESERVE restricted to `C` is coNP-complete, as the problem whose
instances are the triples in `C`. -/
theorem preserve_C_coNPComplete_promise (h : KatonaVarga) :
    IsCoNPComplete encC fun x => tau (del x.1.graph x.1.F) = tau x.1.graph :=
  ⟨preserveCP_inCoNP, preserveCP_npHard h⟩

/-- The last sentence of part (3). With the cited theorem, the following two cannot both hold:
one machine computes the outputs of part (1), for the pairs `(G, F)` with `(G, K, F)` in `C` for
some `K`, within `C · (|F| + 1)^k · (n + 1)^k` steps; and some problem in coNP is not decidable in
polynomial time (P ≠ coNP). -/
theorem no_polynomial_factor (h : KatonaVarga) :
    ¬ ((∃ C k : ℕ, SolvesWithin encDel (fun x => ∃ K, InC x.graph K x.F)
      (fun x y => ∃ S, OptimalCut (del x.graph x.F) S ∧
        y = tauCode (tau (del x.graph x.F)) ++ scCode (sc (del x.graph x.F)) ++ cutCode S)
      (fun x => C * (x.F.card + 1) ^ k * (x.n + 1) ^ k)) ∧
    ¬ ∀ L : List Bool → Prop, InCoNP (fun w => w) L → PolyTimeDecidable (fun w => w) L) :=
  no_polynomial_factor_of h

/-- The same with a weaker machine: given a triple in `C`, it only answers whether
`τ(G - F) = τ(G)`, with the one bit `y`, within `C · (|F| + 1)^k · (n + 1)^k` steps. -/
theorem no_polynomial_decision (h : KatonaVarga) :
    ¬ ((∃ C k : ℕ, SolvesWithin encTriple (fun x => InC x.graph x.K x.F)
      (fun x y => ∃ b : Bool, y = [b] ∧ (b = true ↔ tau (del x.graph x.F) = tau x.graph))
      (fun x => C * (x.F.card + 1) ^ k * (x.n + 1) ^ k)) ∧
    ¬ ∀ L : List Bool → Prop, InCoNP (fun w => w) L → PolyTimeDecidable (fun w => w) L) :=
  no_polynomial_decision_of h

/-! ## The whole result -/

/-- The whole result in one statement. The cited theorem `h` is needed only for the
coNP-completeness clauses and the last clause. The theorems above state the other clauses
without it. -/
theorem chordal_toughness_deletion (h : KatonaVarga) :
    -- (1)
    (∃ C k : ℕ, SolvesWithin encDel
      (fun x => Chordal x.graph ∧ (x.F : Set (Sym2 (Fin x.n))) ⊆ x.graph.edgeSet)
      (fun x y => ∃ S, OptimalCut (del x.graph x.F) S ∧
        y = tauCode (tau (del x.graph x.F)) ++ scCode (sc (del x.graph x.F)) ++ cutCode S)
      (fun x => C * 2 ^ (3 * x.F.card) * (x.n + 1) ^ k)) ∧
    -- (2)
    (∃ C k : ℕ, SolvesWithin encGraph (fun Γ => Chordal Γ.graph)
      (fun Γ y => ∃ S, OptimalCut Γ.graph S ∧
        y = tauCode (tau Γ.graph) ++ cutCode S ++ scCode (sc Γ.graph) ++
          rows fun u v => Γ.graph.Adj u v ∧ tau (del Γ.graph {s(u, v)}) = tau Γ.graph)
      (fun Γ => C * (Γ.n + 1) ^ k)) ∧
    -- (3)
    InCoNP encDel Preserve ∧
    IsCoNPComplete encDel Preserve ∧
    PolyTimeDecidable encTriple (fun x => InC x.graph x.K x.F) ∧
    IsCoNPComplete encTriple
      (fun x => InC x.graph x.K x.F ∧ tau (del x.graph x.F) = tau x.graph) ∧
    IsCoNPComplete encC (fun x => tau (del x.1.graph x.1.F) = tau x.1.graph) ∧
    -- the last sentence of (3)
    ¬ ((∃ C k : ℕ, SolvesWithin encDel (fun x => ∃ K, InC x.graph K x.F)
      (fun x y => ∃ S, OptimalCut (del x.graph x.F) S ∧
        y = tauCode (tau (del x.graph x.F)) ++ scCode (sc (del x.graph x.F)) ++ cutCode S)
      (fun x => C * (x.F.card + 1) ^ k * (x.n + 1) ^ k)) ∧
      ¬ ∀ L : List Bool → Prop,
        InCoNP (fun w => w) L → PolyTimeDecidable (fun w => w) L) :=
  ⟨chordal_deletion_algorithm_of, chordal_polynomial_of, preserve_inCoNP_of,
    ⟨preserve_inCoNP_of, preserve_npHard h⟩, inC_polyTime_of,
    ⟨preserveC_inCoNP, preserveC_npHard h⟩, ⟨preserveCP_inCoNP, preserveCP_npHard h⟩,
    no_polynomial_factor_of h⟩

end ChordalToughnessUnderEdgeDeletions
