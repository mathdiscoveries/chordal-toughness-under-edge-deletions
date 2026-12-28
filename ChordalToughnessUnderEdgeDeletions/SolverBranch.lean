/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChordalToughnessUnderEdgeDeletions.SolverCode
public import ChordalToughnessUnderEdgeDeletions.Deletion

/-! # The coded branches are the branches

The tables of `D` and `A` give the number `phi` and the two forced sets of a branch. So every coded
branch is a branch of `F`, and every branch of `F` has a code below `3 ^ |F|`. -/
@[expose] public section
noncomputable section
namespace ChordalToughnessUnderEdgeDeletions.Solver
variable {n : ℕ} {G : SimpleGraph (Fin n)} {F D A : Finset (Sym2 (Fin n))}

/-! ## Tables and bits -/

theorem vec_eq_mask (S : Finset (Fin n)) {g : ℕ → Bool}
    (h : ∀ v : Fin n, g v = true ↔ v ∈ S) : vec n g = mask S := by
  unfold vec mask
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < n := by simpa using h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact h ⟨i, hi⟩

theorem ent_adjTable (G : SimpleGraph (Fin n)) (u v : Fin n) :
    ent (adjTable G) u v = true ↔ G.Adj u v := Algo.adj_adjTable G u v

theorem ent_pairs (F : Finset (Sym2 (Fin n))) (u v : Fin n) :
    ent (pairTable F) u v = true ↔ s(u, v) ∈ F := by
  simp only [ent, pairTable, Algo.getD_finRange_map, decide_eq_true_eq]

theorem isEnd_iff (D : Finset (Sym2 (Fin n))) (v : Fin n) :
    isEnd n (pairTable D) v = true ↔ v ∈ ends D := by
  classical
  unfold isEnd ends
  rw [List.any_eq_true, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, h⟩
    exact ⟨Finset.mem_univ _, _, (ent_pairs D v ⟨w, List.mem_range.1 hw⟩).1 h,
      Sym2.mem_mk_left _ _⟩
  · rintro ⟨-, e, he, hv⟩
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hv
    exact ⟨w, List.mem_range.2 w.2, (ent_pairs D v w).2 he⟩

theorem delT_eq (G : SimpleGraph (Fin n)) (A : Finset (Sym2 (Fin n))) :
    delT n (adjTable G) (pairTable A) = adjTable (del G A) := by
  classical
  unfold delT tab adjTable
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < n := by simpa using h1
  simp only [List.getElem_map, List.getElem_range]
  refine List.ext_getElem (by simp) fun j h3 h4 => ?_
  have hj : j < n := by simpa using h3
  simp only [List.getElem_map, List.getElem_range]
  have e1 := ent_adjTable G ⟨i, hi⟩ ⟨j, hj⟩
  have e2 := ent_pairs A ⟨i, hi⟩ ⟨j, hj⟩
  unfold adjTable at e1
  rw [Bool.eq_iff_iff, Bool.and_eq_true, e1, Bool.not_eq_true', ← Bool.not_eq_true, e2]
  simp [del, SimpleGraph.deleteEdges_adj]

theorem phiT_eq {c : ℕ} (h1 : tabD (Unary.mk n, adjTable G, pairTable F) c = pairTable D)
    (h2 : tabA (Unary.mk n, adjTable G, pairTable F) c = pairTable A) :
    phiT (Unary.mk n, adjTable G, pairTable F) c = phi G D A := by
  classical
  have h3 : (vec n fun v => !isEnd n (pairTable D) v) = mask (ends D)ᶜ :=
    vec_eq_mask _ fun v => by
      rw [Bool.not_eq_true', ← Bool.not_eq_true, isEnd_iff, Finset.mem_compl]
  unfold phiT phi
  rw [h1, h2]
  change compsAlg (Unary.mk n, delT n (adjTable G) (pairTable A), vec n _) -
    compsAlg (Unary.mk n, adjTable G, vec n _) = _
  rw [h3, delT_eq, compsAlg_spec, compsAlg_spec]

/-! ## The forced sets -/

/-- The chosen vertices as numbers. -/
def low (pr : Option (Fin n × Fin n)) : Option (ℕ × ℕ) :=
  pr.map fun e => ((e.1 : ℕ), (e.2 : ℕ))

theorem inW_iff (v : Fin n) :
    inW n (adjTable G) (pairTable D) (pairTable A) v = true ↔ v ∈ A.biUnion (wset G D) := by
  classical
  have key : ∀ a : Fin n, (ent (adjTable G) a v && !ent (pairTable D) a v) = true ↔
      G.Adj a v ∧ s(a, v) ∉ D := fun a => by
    rw [Bool.and_eq_true, ent_adjTable, Bool.not_eq_true', ← Bool.not_eq_true, ent_pairs]
  unfold inW
  rw [List.any_eq_true, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨a, b⟩, hab, h⟩
    obtain ⟨ha, hb⟩ := mem_pairs.1 hab
    simp only [Bool.and_eq_true] at h
    refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), (ent_pairs A ⟨a, ha⟩ ⟨b, hb⟩).1 h.1, ?_⟩
    rw [wset, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun u hu => ?_⟩
    rcases Sym2.mem_iff.1 hu with rfl | rfl
    · exact (key ⟨a, ha⟩).1 (by simpa only [Bool.and_eq_true] using h.2.1)
    · exact (key ⟨b, hb⟩).1 (by simpa only [Bool.and_eq_true] using h.2.2)
  · rintro ⟨e, he, h⟩
    induction e using Sym2.ind with
    | _ a b =>
      have h := (Finset.mem_filter.1 h).2
      refine ⟨((a : ℕ), (b : ℕ)), mem_pairs.2 ⟨a.2, b.2⟩, ?_⟩
      rw [Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨(ent_pairs A a b).2 he, (key a).2 (h a (Sym2.mem_mk_left _ _)),
        (key b).2 (h b (Sym2.mem_mk_right _ _))⟩

theorem inUp_iff (pr : Option (Fin n × Fin n)) (v : Fin n) :
    inUp (adjTable G) (low pr) v = true ↔
      ∃ e, pr = some e ∧ (v ∈ up G e.1 ∨ v ∈ up G e.2) := by
  classical
  cases pr with
  | none => simp [inUp, low]
  | some e => simp [inUp, low, up, ent_adjTable]

theorem inV_eq {c : ℕ} (h1 : tabD (Unary.mk n, adjTable G, pairTable F) c = pairTable D)
    (h2 : tabA (Unary.mk n, adjTable G, pairTable F) c = pairTable A)
    (pr : Option (Fin n × Fin n)) :
    inV (Unary.mk n, adjTable G, pairTable F) (c, low pr) = mask (forcedIn G D A pr) := by
  classical
  unfold inV
  rw [h1, h2]
  refine vec_eq_mask _ fun v => ?_
  change (inW n (adjTable G) (pairTable D) (pairTable A) v ||
    inUp (adjTable G) (low pr) v) = true ↔ _
  rw [Bool.or_eq_true, inW_iff, inUp_iff, forcedIn.eq_def, Finset.mem_union]
  refine or_congr Iff.rfl ?_
  cases pr with
  | none => simp
  | some e => simp

theorem outV_eq {c : ℕ} (h1 : tabD (Unary.mk n, adjTable G, pairTable F) c = pairTable D)
    (pr : Option (Fin n × Fin n)) :
    outV (Unary.mk n, adjTable G, pairTable F) (c, low pr) = mask (forcedOut D pr) := by
  classical
  unfold outV
  rw [h1]
  refine vec_eq_mask _ fun v => ?_
  change (isEnd n (pairTable D) v || (low pr).toList.any _) = true ↔ _
  rw [Bool.or_eq_true, isEnd_iff, forcedOut.eq_def, Finset.mem_union]
  refine or_congr Iff.rfl ?_
  cases pr with
  | none => simp [low]
  | some e => simp [low, Fin.ext_iff]

/-! ## Branches and codes -/

/-- The branches of a code: none chosen when `phi ≥ 1`, and two chosen vertices otherwise. -/
theorem mem_cands {c : ℕ} {w : Wit} :
    w ∈ cands (Unary.mk n, adjTable G, pairTable F) c ↔
      ∃ pr : Option (Fin n × Fin n), w = (c, low pr) ∧
        match pr with
        | none => 1 ≤ phiT (Unary.mk n, adjTable G, pairTable F) c
        | some e => phiT (Unary.mk n, adjTable G, pairTable F) c = 0 ∧ e.1 < e.2 := by
  unfold cands
  by_cases h : 1 ≤ phiT (Unary.mk n, adjTable G, pairTable F) c
  · rw [ite_eq_left h, List.mem_singleton]
    constructor
    · exact fun hw => ⟨none, hw, h⟩
    · rintro ⟨_ | e, hw, h'⟩
      · exact hw
      · have h' := h'.1
        omega
  · rw [ite_eq_right h, List.mem_map]
    constructor
    · rintro ⟨⟨a, b⟩, he, rfl⟩
      obtain ⟨h1, h2⟩ := List.mem_filter.1 he
      obtain ⟨ha, hb⟩ := mem_pairs.1 h1
      exact ⟨some (⟨a, ha⟩, ⟨b, hb⟩), rfl, by omega, by simpa using h2⟩
    · rintro ⟨_ | e, hw, h'⟩
      · exact absurd h' h
      · refine ⟨((e.1 : ℕ), (e.2 : ℕ)), List.mem_filter.2 ⟨mem_pairs.2 ⟨e.1.2, e.2.2⟩, ?_⟩,
          hw.symm⟩
        exact decide_eq_true h'.2

theorem mem_branches {b : Finset (Sym2 (Fin n)) × Finset (Sym2 (Fin n)) × Option (Fin n × Fin n)} :
    b ∈ branches G F ↔ ValidBranch G F b.1 b.2.1 b.2.2 := by
  classical
  unfold branches
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  simp only [Finset.mem_product, Finset.mem_powerset, Finset.mem_univ, and_true]
  exact ⟨h.2.1, h.1.trans h.2.1⟩

/-- Every coded branch is a branch of `F`. -/
theorem wit_sound {c : ℕ} {w : Wit}
    (hw : w ∈ cands (Unary.mk n, adjTable G, pairTable F) c) :
    ∃ b ∈ branches G F,
      inV (Unary.mk n, adjTable G, pairTable F) w = mask (forcedIn G b.1 b.2.1 b.2.2) ∧
      outV (Unary.mk n, adjTable G, pairTable F) w = mask (forcedOut b.1 b.2.2) ∧
      phiT (Unary.mk n, adjTable G, pairTable F) w.1 = phi G b.1 b.2.1 := by
  obtain ⟨D, A, hAD, hDF, h1, h2⟩ := code_sound G F c
  obtain ⟨pr, rfl, hp⟩ := mem_cands.1 hw
  refine ⟨(D, A, pr), mem_branches.2 ⟨hAD, hDF, ?_⟩, inV_eq h1 h2 pr, outV_eq h1 pr,
    phiT_eq h1 h2⟩
  rw [phiT_eq h1 h2] at hp
  cases pr <;> exact hp

/-- Every branch of `F` has a code below `3 ^ |F|`. -/
theorem wit_complete (hF : (F : Set (Sym2 (Fin n))) ⊆ G.edgeSet)
    {b : Finset (Sym2 (Fin n)) × Finset (Sym2 (Fin n)) × Option (Fin n × Fin n)}
    (hb : b ∈ branches G F) :
    ∃ c < 3 ^ F.card, ∃ w ∈ cands (Unary.mk n, adjTable G, pairTable F) c,
      inV (Unary.mk n, adjTable G, pairTable F) w = mask (forcedIn G b.1 b.2.1 b.2.2) ∧
      outV (Unary.mk n, adjTable G, pairTable F) w = mask (forcedOut b.1 b.2.2) ∧
      phiT (Unary.mk n, adjTable G, pairTable F) w.1 = phi G b.1 b.2.1 := by
  obtain ⟨D, A, pr⟩ := b
  obtain ⟨hAD, hDF, hp⟩ := mem_branches.1 hb
  obtain ⟨c, hc, h1, h2⟩ := code_complete hF hAD hDF
  refine ⟨c, hc, (c, low pr), mem_cands.2 ⟨pr, rfl, ?_⟩, inV_eq h1 h2 pr, outV_eq h1 pr,
    phiT_eq h1 h2⟩
  rw [phiT_eq h1 h2]
  cases pr <;> exact hp

end ChordalToughnessUnderEdgeDeletions.Solver
