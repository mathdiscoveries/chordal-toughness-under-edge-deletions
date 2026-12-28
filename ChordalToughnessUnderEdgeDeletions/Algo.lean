/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChordalToughnessUnderEdgeDeletions.Chordal
public import ChordalToughnessUnderEdgeDeletions.Bonus
public import ChordalToughnessUnderEdgeDeletions.Cuts
public import ChordalToughnessUnderEdgeDeletions.AlgoReach
public import ChordalToughnessUnderEdgeDeletions.AlgoClosure
public import ChordalToughnessUnderEdgeDeletions.AlgoElim

/-! # Polynomial-time algorithms on adjacency tables

The chordality test by greedy elimination of simplicial vertices, a perfect elimination order of a
chordal graph, the number of components of `H - S`, and the best objective `opt` of a graph whose
vertex order is a perfect elimination order (the bonus recursion, each closure problem solved by a
minimum cut). The number of vertices is given in unary. -/
@[expose] public section
namespace ChordalToughnessUnderEdgeDeletions

/-- The chordality test: repeatedly delete a simplicial vertex. -/
def chordalB (x : Unary × List (List Bool)) : Bool :=
  decide ((Algo.elim x.1.val x.2).length = x.1.val)

theorem chordalB_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    chordalB (Unary.mk n, adjTable G) = true ↔ Chordal G := by
  rw [chordalB, decide_eq_true_iff]
  exact Algo.length_elim_iff G

theorem chordalB_polyTime : PolyTime chordalB := by
  have h : PolyTime fun x : Unary × List (List Bool) => Algo.elim x.1.val x.2 :=
    Algo.elim_polyTime PolyTime.id'.fst PolyTime.id'.snd
  unfold chordalB
  exact h.length.decide_eq PolyTime.id'.fst.val

/-- A perfect elimination order: the `i`-th entry is the vertex placed at position `i`. -/
def peoOrder (x : Unary × List (List Bool)) : List ℕ := Algo.elim x.1.val x.2

theorem peoOrder_spec {n : ℕ} {G : SimpleGraph (Fin n)} (hG : Chordal G) :
    ∃ σ : Fin n ≃ Fin n,
      peoOrder (Unary.mk n, adjTable G) =
        (List.finRange n).map (fun i => ((σ.symm i : Fin n) : ℕ)) ∧
      IsPEO (G.map σ.toEmbedding) := Algo.elim_spec hG

theorem peoOrder_polyTime : PolyTime peoOrder :=
  Algo.elim_polyTime PolyTime.id'.fst PolyTime.id'.snd

namespace Algo

/-- The complement of a list of bits. -/
def outside (n : ℕ) (S : List Bool) : List Bool := (List.range n).map fun v => !S.getD v false

/-- `v` is outside `S` and is the least vertex of its component of `H - S`. -/
def isLeast (n : ℕ) (A : List (List Bool)) (S : List Bool) (v : ℕ) : Bool :=
  !S.getD v false && (reachSet n A (outside n S) v).all fun u => decide (v ≤ u)

theorem isLeast_iff {n : ℕ} (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) :
    isLeast n (adjTable H) (mask S) v = true ↔
      ∃ hv : v ∈ {v | v ∉ S}, ∀ x : Fin n, ∀ hx : x ∈ {v | v ∉ S},
        (H.induce {v | v ∉ S}).Reachable ⟨v, hv⟩ ⟨x, hx⟩ → v ≤ x := by
  have hM : ∀ u : Fin n, (outside n (mask S)).getD u false = true ↔ u ∈ {v | v ∉ S} := by
    intro u
    rw [outside, getD_range_map _ _ u.2, Set.mem_ofPred_eq, ← getD_mask S u]
    simp
  have h0 : (!(mask S).getD v false) = true ↔ v ∈ {v | v ∉ S} := by
    rw [Set.mem_ofPred_eq, ← getD_mask S v]; simp
  rw [isLeast, Bool.and_eq_true, h0, List.all_eq_true]
  constructor
  · rintro ⟨hv, h⟩
    refine ⟨hv, fun x hx hr => ?_⟩
    have := h x ((mem_reachSet H {v | v ∉ S} _ hM v hv x).2 ⟨hx, hr⟩)
    exact Fin.le_def.2 (of_decide_eq_true this)
  · rintro ⟨hv, h⟩
    refine ⟨hv, fun u hu => decide_eq_true ?_⟩
    have hun := lt_of_mem_reachSet v.2 u hu
    obtain ⟨hx, hr⟩ := (mem_reachSet H {v | v ∉ S} _ hM v hv ⟨u, hun⟩).1 hu
    exact Fin.le_def.1 (h _ hx hr)

/-- The components are counted by their least vertices. -/
theorem comps_eq_card {n : ℕ} (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    comps H S = Nat.card {v : Fin n // ∃ hv : v ∈ {v | v ∉ S}, ∀ x : Fin n,
      ∀ hx : x ∈ {v | v ∉ S},
        (H.induce {v | v ∉ S}).Reachable ⟨v, hv⟩ ⟨x, hx⟩ → v ≤ x} := by
  classical
  refine (Nat.card_eq_of_bijective
    (fun v => (H.induce {v | v ∉ S}).connectedComponentMk ⟨v.1, v.2.fst⟩) ⟨?_, ?_⟩).symm
  · rintro ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩ h
    have h1 := SimpleGraph.ConnectedComponent.exact h
    exact Subtype.ext (le_antisymm (ha' b hb h1) (hb' a ha h1.symm))
  · intro c
    obtain ⟨⟨x, hx⟩, rfl⟩ := c.exists_rep
    have hne : (Finset.univ.filter fun y : Fin n => ∃ hy : y ∈ {v | v ∉ S},
        (H.induce {v | v ∉ S}).Reachable ⟨x, hx⟩ ⟨y, hy⟩).Nonempty :=
      ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx, .refl _⟩⟩
    obtain ⟨hm, hr⟩ := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
    refine ⟨⟨Finset.min' _ hne, hm, fun z hz hz' => ?_⟩, ?_⟩
    · exact Finset.min'_le _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hz, hr.trans hz'⟩)
    · exact SimpleGraph.ConnectedComponent.sound hr.symm

end Algo

/-- The number of components of `H - S`. -/
def compsAlg (x : Unary × List (List Bool) × List Bool) : ℕ :=
  ((List.range x.1.val).filter (Algo.isLeast x.1.val x.2.1 x.2.2)).length

theorem compsAlg_spec {n : ℕ} (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    compsAlg (Unary.mk n, adjTable H, mask S) = comps H S := by
  classical
  rw [Algo.comps_eq_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact Algo.length_filter_range n _ _ (Algo.isLeast_iff H S)

theorem compsAlg_polyTime : PolyTime compsAlg := by
  have h1 : PolyTime fun p : (Unary × List (List Bool) × List Bool) × ℕ =>
      Algo.outside p.1.1.val p.1.2.2 := by
    unfold Algo.outside; fun_prop
  have h2 : PolyTime fun p : (Unary × List (List Bool) × List Bool) × ℕ =>
      Algo.reachSet p.1.1.val p.1.2.1 (Algo.outside p.1.1.val p.1.2.2) p.2 :=
    Algo.reachSet_polyTime (n := fun p : (Unary × List (List Bool) × List Bool) × ℕ => p.1.1)
      (by fun_prop) (by fun_prop) h1 (by fun_prop)
  have h3 : PolyTime fun p : (Unary × List (List Bool) × List Bool) × ℕ =>
      Algo.isLeast p.1.1.val p.1.2.1 p.1.2.2 p.2 := by
    unfold Algo.isLeast
    exact PolyTime.and (by fun_prop) (PolyTime.all (p := fun (p : (Unary × List (List Bool) ×
      List Bool) × ℕ) u => decide (p.2 ≤ u)) (hl := h2) (hp := by fun_prop))
  exact (PolyTime.filter (p := fun x : Unary × List (List Bool) × List Bool =>
    Algo.isLeast x.1.val x.2.1 x.2.2) (hl := by fun_prop) (hp := h3)).length

namespace Algo

/-- The bits of the strict descendants of `i`. -/
def descMask (n : ℕ) (A : List (List Bool)) (i : ℕ) : List Bool :=
  (List.range n).map fun v => decide (v < i) &&
    (reachSet n A ((List.range n).map fun u => decide (u ≤ i)) i).contains v

/-- The later neighbours inside the set with bits `D`. -/
def upTable (n : ℕ) (A : List (List Bool)) (D : List Bool) : List (List Bool) :=
  (List.range n).map fun k => (List.range n).map fun v =>
    decide (k < v) && (adj A k v && D.getD v false)

/-- The vertices of `D` that do not have `i` as a later neighbour. -/
def apart (n : ℕ) (A : List (List Bool)) (D : List Bool) (i : ℕ) : List Bool :=
  (List.range n).map fun k => D.getD k false && !(decide (k < i) && adj A k i)

/-- The bonus of vertex `i`, given the list `b` of the earlier bonuses. -/
def bonusOf (n : ℕ) (A : List (List Bool)) (p q : ℕ) (P N : List Bool) (b : List ℕ) (i : ℕ) : ℕ :=
  if P.getD i false = true then 0 else if N.getD i false = true then p else
    ((p : ℤ) + cloRun n (descMask n A i) (apart n A (descMask n A i) i) b
        (upTable n A (descMask n A i)) q P N -
      max (cloRun n (descMask n A i) (apart n A (descMask n A i) i) b
          (upTable n A (descMask n A i)) q P N)
        (cloRun n (descMask n A i) (descMask n A i) b (upTable n A (descMask n A i)) q P N -
          (q : ℤ))).toNat

/-- Append the value of `F` at every index of `t`. -/
def build (F : List ℕ → ℕ → ℕ) (t : List ℕ) : List ℕ := t.foldl (fun b i => b ++ [F b i]) []

/-- All bonuses in the order of the vertices. -/
def bonusList (n : ℕ) (A : List (List Bool)) (p q : ℕ) (P N : List Bool) : List ℕ :=
  build (bonusOf n A p q P N) (List.range n)

/-- All vertices. -/
def ones (n : ℕ) : List Bool := (List.range n).map fun _ => true

/-! ### The lists describe the sets -/

section
variable {n : ℕ} (G : SimpleGraph (Fin n))

theorem getD_descMask (i v : Fin n) :
    (descMask n (adjTable G) i).getD v false = true ↔ v ∈ desc G i := by
  have hM : ∀ u : Fin n, ((List.range n).map fun u => decide (u ≤ (i : ℕ))).getD u false = true ↔
      u ∈ {w | w ≤ i} := by
    intro u
    rw [getD_range_map _ _ u.2, decide_eq_true_eq, Set.mem_ofPred_eq, Fin.le_def]
  rw [descMask, getD_range_map _ _ v.2, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem,
    mem_reachSet G {w | w ≤ i} _ hM i (le_refl i) v]
  simp only [desc, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h, _, hr⟩
    exact ⟨h, hr.symm⟩
  · rintro ⟨h, hr⟩
    exact ⟨h, h.le, hr.symm⟩

theorem mem_up (k v : Fin n) : v ∈ up G k ↔ k < v ∧ G.Adj k v := by simp [up]

theorem adj_upTable (D : List Bool) (k v : Fin n) :
    adj (upTable n (adjTable G) D) k v = true ↔ v ∈ up G k ∧ D.getD v false = true := by
  rw [adj, upTable, getD_range_map _ _ k.2, getD_range_map _ _ v.2, Bool.and_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, adj_adjTable, mem_up, Fin.lt_def, and_assoc]

theorem getD_apart (D : List Bool) (i k : Fin n) :
    (apart n (adjTable G) D i).getD k false = true ↔ D.getD k false = true ∧ i ∉ up G k := by
  rw [apart, getD_range_map _ _ k.2, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, adj_adjTable, mem_up, Fin.lt_def]

theorem getD_ones (v : Fin n) : (ones n).getD v false = true := by
  rw [ones, getD_range_map _ _ v.2]

theorem bonusOf_eq {P N : Finset (Fin n)} (hPN : Disjoint P N) (p q : ℕ) (b : List ℕ)
    (i : Fin n) : bonusOf n (adjTable G) p q (mask P) (mask N) b i =
      bonusStep G p q P N (fun k => b.getD k 0) i := by
  rw [bonusOf, bonusStep]
  by_cases hP : i ∈ P
  · rw [ite_eq_left ((getD_mask P i).2 hP), ite_eq_left hP]
  rw [ite_eq_right (mt (getD_mask P i).1 hP), ite_eq_right hP]
  by_cases hN : i ∈ N
  · rw [ite_eq_left ((getD_mask N i).2 hN), ite_eq_left hN]
  rw [ite_eq_right (mt (getD_mask N i).1 hN), ite_eq_right hN]
  have hR : ∀ k v : Fin n, adj (upTable n (adjTable G) (descMask n (adjTable G) i)) k v = true ↔
      v ∈ up G k ∩ desc G i := fun k v => by
    rw [adj_upTable, getD_descMask, Finset.mem_inter]
  have h1 : Agree (desc G i) (desc G i) (fun k => b.getD k 0) (fun k => up G k ∩ desc G i) P N
      (descMask n (adjTable G) i) (descMask n (adjTable G) i) b
      (upTable n (adjTable G) (descMask n (adjTable G) i)) (mask P) (mask N) :=
    ⟨getD_descMask G i, getD_descMask G i, fun _ => rfl, hR, getD_mask P, getD_mask N⟩
  have h0 : Agree (desc G i) ((desc G i).filter fun k => i ∉ up G k) (fun k => b.getD k 0)
      (fun k => up G k ∩ desc G i) P N (descMask n (adjTable G) i)
      (apart n (adjTable G) (descMask n (adjTable G) i) i) b
      (upTable n (adjTable G) (descMask n (adjTable G) i)) (mask P) (mask N) :=
    ⟨getD_descMask G i, fun k => by rw [getD_apart, getD_descMask, Finset.mem_filter],
      fun _ => rfl, hR, getD_mask P, getD_mask N⟩
  have e0 := h0.clo_eq q hPN
  have e1 := h1.clo_eq q hPN
  dsimp only
  rw [e0, e1]
  rfl

end

/-! ### The list of bonuses -/

section
variable (F : List ℕ → ℕ → ℕ)

theorem build_append (t : List ℕ) (i : ℕ) :
    build F (t ++ [i]) = build F t ++ [F (build F t) i] := by simp [build]

theorem length_build (t : List ℕ) : (build F t).length = t.length := by
  induction t using List.reverseRecOn with
  | nil => rfl
  | append_singleton t i ih => simp [build_append, ih]

theorem build_le {p : ℕ} (hF : ∀ b i, F b i ≤ p) (t : List ℕ) : ∀ x ∈ build F t, x ≤ p := by
  induction t using List.reverseRecOn with
  | nil => intro x hx; simp [build] at hx
  | append_singleton t i ih =>
    intro x hx
    rw [build_append] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact ih x hx
    · rw [List.mem_singleton] at hx; exact hx ▸ hF _ _

theorem getD_build {k m : ℕ} (h : k < m) :
    (build F (List.range m)).getD k 0 = F (build F (List.range k)) k := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hl : (build F (List.range m)).length = m := by simp [length_build]
    rw [List.range_succ, build_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h1 | rfl
    · rw [← ih h1, List.getD_append _ _ _ _ (by omega)]
    · simp [List.getD_eq_getElem?_getD, hl]

end

theorem bonusOf_le (n : ℕ) (A : List (List Bool)) (p q : ℕ) (P N : List Bool) (b : List ℕ)
    (i : ℕ) : bonusOf n A p q P N b i ≤ p := by
  unfold bonusOf
  split_ifs
  · exact Nat.zero_le _
  · exact le_rfl
  · rw [Int.toNat_le]
    have := le_max_left (cloRun n (descMask n A i) (apart n A (descMask n A i) i) b
      (upTable n A (descMask n A i)) q P N) (cloRun n (descMask n A i) (descMask n A i) b
        (upTable n A (descMask n A i)) q P N - (q : ℤ))
    linarith

/-- The computed bonuses are the bonuses. -/
theorem getD_bonusList {n : ℕ} (G : SimpleGraph (Fin n)) {P N : Finset (Fin n)}
    (hPN : Disjoint P N) (p q : ℕ) (i : Fin n) :
    (bonusList n (adjTable G) p q (mask P) (mask N)).getD i 0 = bonus G p q P N i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [bonus_eq, bonusList, getD_build _ i.2, bonusOf_eq G hPN]
    refine bonusStep_congr G p q P N i fun k hk => ?_
    have hki := lt_of_mem_desc hk
    rw [← ih k hki, bonusList, getD_build _ k.2, getD_build _ (Fin.lt_def.1 hki)]

/-- Some vertex is marked by both lists. -/
def meet (n : ℕ) (P N : List Bool) : Bool :=
  (List.range n).any fun v => P.getD v false && N.getD v false

theorem meet_iff {n : ℕ} (P N : Finset (Fin n)) :
    meet n (mask P) (mask N) = true ↔ ¬ Disjoint P N := by
  rw [Finset.not_disjoint_iff, meet, List.any_eq_true]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [List.mem_range] at hv
    rw [Bool.and_eq_true] at h
    exact ⟨⟨v, hv⟩, (getD_mask P ⟨v, hv⟩).1 h.1, (getD_mask N ⟨v, hv⟩).1 h.2⟩
  · rintro ⟨v, h1, h2⟩
    refine ⟨v, List.mem_range.2 v.2, ?_⟩
    rw [(getD_mask P v).2 h1, (getD_mask N v).2 h2]; rfl

theorem opt_eq_bot {n : ℕ} (G : SimpleGraph (Fin n)) (p q : ℕ) {P N : Finset (Fin n)}
    (h : ¬ Disjoint P N) : opt G p q P N = ⊥ := by
  rw [opt, Finset.filter_eq_empty_iff.2, Finset.sup_empty]
  rintro S - ⟨h1, h2⟩
  exact h (h2.mono_left h1)

end Algo

/-- The best objective `p · c(G - S) - q · |S|` over the sets `S` with `P ⊆ S` and
`S ∩ N = ∅`, for a graph whose vertex order is a perfect elimination order; `none` when no set is
allowed. The arguments are `n`, the adjacency table, `p`, `q` and the bits of `P` and `N`. -/
def optAlg (x : Unary × List (List Bool) × ℕ × ℕ × List Bool × List Bool) : Option ℤ :=
  if Algo.meet x.1.val x.2.2.2.2.1 x.2.2.2.2.2 = true then none else
    some (Algo.cloRun x.1.val (Algo.ones x.1.val) (Algo.ones x.1.val)
      (Algo.bonusList x.1.val x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
      (Algo.upTable x.1.val x.2.1 (Algo.ones x.1.val)) x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)

theorem optAlg_spec {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsPEO G) (p q : ℕ)
    (P N : Finset (Fin n)) :
    (optAlg (Unary.mk n, adjTable G, p, q, mask P, mask N) : WithBot ℤ) = opt G p q P N := by
  by_cases hPN : Disjoint P N
  · rw [opt_eq_clo hG p q hPN]
    have h : Algo.Agree Finset.univ Finset.univ (bonus G p q P N) (up G) P N (Algo.ones n)
        (Algo.ones n) (Algo.bonusList n (adjTable G) p q (mask P) (mask N))
        (Algo.upTable n (adjTable G) (Algo.ones n)) (mask P) (mask N) :=
      ⟨fun v => by simpa using Algo.getD_ones v, fun v => by simpa using Algo.getD_ones v,
        Algo.getD_bonusList G hPN p q,
        fun k v => by rw [Algo.adj_upTable, and_iff_left (Algo.getD_ones v)],
        Algo.getD_mask P, Algo.getD_mask N⟩
    rw [h.clo_eq q hPN]
    exact ite_eq_right fun h1 => (Algo.meet_iff P N).1 h1 hPN
  · rw [Algo.opt_eq_bot G p q hPN]
    exact ite_eq_left ((Algo.meet_iff P N).2 hPN)

section
variable {α : Type*} [Enc α] {n : α → Unary} {A : α → List (List Bool)} {D P N : α → List Bool}
  {p q i : α → ℕ} {b : α → List ℕ}

theorem Algo.descMask_polyTime (hn : PolyTime n) (hA : PolyTime A) (hi : PolyTime i) :
    PolyTime fun a => Algo.descMask (n a).val (A a) (i a) := by
  have h1 : PolyTime fun a => (List.range (n a).val).map fun u => decide (u ≤ i a) := by fun_prop
  have h2 := Algo.reachSet_polyTime hn hA h1 hi
  have h3 : PolyTime fun x : α × ℕ => x.1 := by fun_prop
  exact PolyTime.map (f := fun a v => decide (v < i a) && (Algo.reachSet (n a).val (A a)
    ((List.range (n a).val).map fun u => decide (u ≤ i a)) (i a)).contains v)
    (hl := by fun_prop) (hf := PolyTime.and (by fun_prop)
      ((h2.comp' h3).contains PolyTime.id'.snd))

theorem Algo.upTable_polyTime (hn : PolyTime n) (hA : PolyTime A) (hD : PolyTime D) :
    PolyTime fun a => Algo.upTable (n a).val (A a) (D a) := by
  refine PolyTime.map (f := fun a k => (List.range (n a).val).map fun v =>
    decide (k < v) && (Algo.adj (A a) k v && (D a).getD v false)) (hl := by fun_prop) (hf := ?_)
  exact PolyTime.map (f := fun (x : α × ℕ) v =>
    decide (x.2 < v) && (Algo.adj (A x.1) x.2 v && (D x.1).getD v false)) (hl := by fun_prop)
    (hf := by fun_prop)

theorem Algo.apart_polyTime (hn : PolyTime n) (hA : PolyTime A) (hD : PolyTime D)
    (hi : PolyTime i) :
    PolyTime fun a => Algo.apart (n a).val (A a) (D a) (i a) := by
  exact PolyTime.map (f := fun a k => (D a).getD k false &&
    !(decide (k < i a) && Algo.adj (A a) k (i a))) (hl := by fun_prop) (hf := by fun_prop)

theorem Algo.bonusOf_polyTime (hn : PolyTime n) (hA : PolyTime A) (hp : PolyTime p)
    (hq : PolyTime q) (hP : PolyTime P) (hN : PolyTime N) (hb : PolyTime b) (hi : PolyTime i) :
    PolyTime fun a => Algo.bonusOf (n a).val (A a) (p a) (q a) (P a) (N a) (b a) (i a) := by
  have hD := Algo.descMask_polyTime hn hA hi
  have hR := Algo.upTable_polyTime hn hA hD
  have h0 := Algo.cloRun_polyTime hn hD (Algo.apart_polyTime hn hA hD hi) hb hR hq hP hN
  have h1 := Algo.cloRun_polyTime hn hD hD hb hR hq hP hN
  exact PolyTime.ite (PolyTime.decide_coe (hP.getD hi (PolyTime.const' false)))
    (PolyTime.const' 0) (PolyTime.ite (PolyTime.decide_coe (hN.getD hi (PolyTime.const' false))) hp
      ((hp.intCast.int_add h0).int_sub (h0.int_max (h1.int_sub hq.intCast))).toNat)

theorem Algo.bonusList_polyTime (hn : PolyTime n) (hA : PolyTime A) (hp : PolyTime p)
    (hq : PolyTime q) (hP : PolyTime P) (hN : PolyTime N) :
    PolyTime fun a => Algo.bonusList (n a).val (A a) (p a) (q a) (P a) (N a) := by
  have h1 : PolyTime fun x : α × List ℕ × ℕ => x.1 := by fun_prop
  have h2 : PolyTime fun x : α × List ℕ × ℕ => x.2.1 := by fun_prop
  have h3 : PolyTime fun x : α × List ℕ × ℕ => x.2.2 := by fun_prop
  have hF := Algo.bonusOf_polyTime (hn.comp' h1) (hA.comp' h1) (hp.comp' h1) (hq.comp' h1)
    (hP.comp' h1) (hN.comp' h1) h2 h3
  obtain ⟨r, hr⟩ := hn.size_le
  obtain ⟨s, hs⟩ := hp.size_le
  refine PolyTime.foldl_of_prefix (l := fun a => List.range (n a).val) (i := fun _ => [])
    (g := fun a b i => b ++ [Algo.bonusOf (n a).val (A a) (p a) (q a) (P a) (N a) b i])
    (h2.append (hF.cons (PolyTime.const' []))) (by fun_prop) (PolyTime.const' _)
    (1 + r * (1 + s)) fun a t ht => ?_
  change size (Algo.build (Algo.bonusOf (n a).val (A a) (p a) (q a) (P a) (N a)) t) ≤ _
  have h4 := size_list_le (B := size (p a)) fun x hx => size_nat_mono (Algo.build_le _
    (Algo.bonusOf_le (n a).val (A a) (p a) (q a) (P a) (N a)) t x hx)
  rw [Algo.length_build] at h4
  have h5 := ht.length_le
  rw [List.length_range] at h5
  have h6 := hr a
  rw [size_unary] at h6
  refine h4.trans ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
  exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) (Nat.add_le_add_left (hs a) _)) _

end

theorem optAlg_polyTime : PolyTime optAlg := by
  have hn : PolyTime fun x : Unary × List (List Bool) × ℕ × ℕ × List Bool × List Bool =>
      x.1 := PolyTime.id'.fst
  have hA : PolyTime fun x : Unary × List (List Bool) × ℕ × ℕ × List Bool × List Bool =>
      x.2.1 := PolyTime.id'.snd.fst
  have hp : PolyTime fun x : Unary × List (List Bool) × ℕ × ℕ × List Bool × List Bool =>
      x.2.2.1 := PolyTime.id'.snd.snd.fst
  have hq : PolyTime fun x : Unary × List (List Bool) × ℕ × ℕ × List Bool × List Bool =>
      x.2.2.2.1 := PolyTime.id'.snd.snd.snd.fst
  have hP : PolyTime fun x : Unary × List (List Bool) × ℕ × ℕ × List Bool × List Bool =>
      x.2.2.2.2.1 := PolyTime.id'.snd.snd.snd.snd.fst
  have hN : PolyTime fun x : Unary × List (List Bool) × ℕ × ℕ × List Bool × List Bool =>
      x.2.2.2.2.2 := PolyTime.id'.snd.snd.snd.snd.snd
  have h1 : PolyTime fun x : Unary × List (List Bool) × ℕ × ℕ × List Bool × List Bool =>
      Algo.ones x.1.val :=
    PolyTime.map (f := fun _ _ => true) (hl := hn.range) (hf := PolyTime.const' true)
  have hM : PolyTime fun x : Unary × List (List Bool) × ℕ × ℕ × List Bool × List Bool =>
      Algo.meet x.1.val x.2.2.2.2.1 x.2.2.2.2.2 :=
    PolyTime.any (p := fun (x : Unary × List (List Bool) × ℕ × ℕ × List Bool × List Bool) v =>
      x.2.2.2.2.1.getD v false && x.2.2.2.2.2.getD v false)
      (hl := hn.range) (hp := by fun_prop)
  exact PolyTime.ite (PolyTime.decide_coe hM) (PolyTime.const' none)
    (Algo.cloRun_polyTime hn h1 h1 (Algo.bonusList_polyTime hn hA hp hq hP hN)
      (Algo.upTable_polyTime hn hA h1) hq hP hN).some'

end ChordalToughnessUnderEdgeDeletions
