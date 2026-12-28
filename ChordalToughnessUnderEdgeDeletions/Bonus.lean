/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChordalToughnessUnderEdgeDeletions.Shared

/-! # The bonus decomposition

For a graph whose vertex order is a perfect elimination order, the components left by deleting `S`
are counted by their last vertices: `c(G - S)` is the number of vertices `v ∉ S` whose later
neighbours all lie in `S`. For disjoint forced sets, the best value of `p · c(G - S) - q · |S|` is
then one closure problem with the bonuses as rewards. -/
@[expose] public section
namespace ChordalToughnessUnderEdgeDeletions

open Classical

variable {n : ℕ}

/-! ## Increasing paths

In a perfect elimination order, the vertices joined to `j` inside a set `A` that contains no later
neighbour of `j` are those with an increasing path to `j` inside `A`. -/

private theorem mem_up {G : SimpleGraph (Fin n)} {v u : Fin n} :
    u ∈ up G v ↔ v < u ∧ G.Adj v u := by
  simp [up]

/-- `v` is joined to `j` by an increasing path whose vertices after `v` are in `A`. -/
private def Inc (G : SimpleGraph (Fin n)) (A : Set (Fin n)) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen fun a b => a < b ∧ G.Adj a b ∧ b ∈ A

/-- In a perfect elimination order, if `v` has an increasing path to `j`, then every neighbour of
`v` beyond `j` is a neighbour of `j`. -/
private theorem Inc.adj_top {G : SimpleGraph (Fin n)} (hG : IsPEO G) {j u v : Fin n} (hu : j < u)
    (h : Inc G {w | w ≤ j} v j) : G.Adj v u → G.Adj j u := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact id
  | @head a c h1 _ ih =>
    intro hvu
    have hcu : c < u := lt_of_le_of_lt h1.2.2 hu
    exact ih (hG a c u h1.1 (h1.1.trans hcu) hcu.ne h1.2.1 hvu)

/-- The vertices of `A` with an increasing path to `j` are closed under adjacency in `A`. -/
private theorem Inc.closed {G : SimpleGraph (Fin n)} (hG : IsPEO G) {A : Set (Fin n)} {j v : Fin n}
    (hj : j ∈ A) (hr : ∀ u ∈ A, j < u → ¬ G.Adj j u) (h : Inc G A v j) :
    v ∈ A → ∀ w ∈ A, G.Adj v w → Inc G A w j := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro _ w hw hvw
    rcases lt_trichotomy w j with h | h | h
    · exact Relation.ReflTransGen.single ⟨h, hvw.symm, hj⟩
    · exact absurd h hvw.ne'
    · exact absurd hvw (hr w hw h)
  | @head a c h1 h2 ih =>
    intro ha w hw haw
    rcases lt_trichotomy w a with h | h | h
    · exact Relation.ReflTransGen.head ⟨h, haw.symm, ha⟩ (Relation.ReflTransGen.head h1 h2)
    · exact absurd h haw.ne'
    · by_cases hcw : c = w
      · subst hcw
        exact h2
      · exact ih h1.2.2 w hw (hG a c w h1.1 h hcw h1.2.1 haw)

private theorem inc_of_walk {G : SimpleGraph (Fin n)} (hG : IsPEO G) {A : Set (Fin n)} {x y : A}
    (w : (G.induce A).Walk x y) (hr : ∀ u ∈ A, y.val < u → ¬ G.Adj y.val u) :
    Inc G A x.val y.val := by
  induction w with
  | nil => exact Relation.ReflTransGen.refl
  | @cons a c y h _ ih =>
    exact Inc.closed hG y.2 hr (ih hr) c.2 a.1 a.2 (SimpleGraph.Adj.symm h)

private theorem Inc.reachable {G : SimpleGraph (Fin n)} {A : Set (Fin n)} {v j : Fin n}
    (hj : j ∈ A) (h : Inc G A v j) :
    ∀ hv : v ∈ A, (G.induce A).Reachable ⟨v, hv⟩ ⟨j, hj⟩ := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ => SimpleGraph.Reachable.refl _
  | @head a c h1 _ ih =>
    intro ha
    have h2 : (G.induce A).Adj ⟨a, ha⟩ ⟨c, h1.2.2⟩ := h1.2.1
    exact h2.reachable.trans (ih h1.2.2)

/-- Every vertex outside `S` has an increasing path outside `S` to a counted vertex. -/
private theorem exists_counted (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) :
    v ∉ S → ∃ j, j ∉ S ∧ up G j ⊆ S ∧ Inc G {w | w ∉ S} v j := by
  induction v using WellFoundedGT.induction with
  | ind v ih =>
    intro hv
    by_cases h : up G v ⊆ S
    · exact ⟨v, hv, h, Relation.ReflTransGen.refl⟩
    · obtain ⟨u, hu, huS⟩ := Finset.not_subset.1 h
      obtain ⟨h1, h2⟩ := mem_up.1 hu
      obtain ⟨j, hj, hjS, hi⟩ := ih u h1 huS
      exact ⟨j, hj, hjS, Relation.ReflTransGen.head ⟨h1, h2, huS⟩ hi⟩

/-- The components of `G - S` are counted by their last vertices. -/
theorem comps_eq_card_counted {G : SimpleGraph (Fin n)} (hG : IsPEO G) (S : Finset (Fin n)) :
    comps G S = (Finset.univ.filter fun v => v ∉ S ∧ up G v ⊆ S).card := by
  let f : {v // v ∉ S ∧ up G v ⊆ S} → (G.induce {v | v ∉ S}).ConnectedComponent :=
    fun v => (G.induce {v | v ∉ S}).connectedComponentMk ⟨v.1, v.2.1⟩
  have hroot : ∀ j, up G j ⊆ S → ∀ u ∈ {v | v ∉ S}, j < u → ¬ G.Adj j u :=
    fun j hj u hu hlt hadj => hu (hj (mem_up.2 ⟨hlt, hadj⟩))
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨u, hu, huS⟩ ⟨v, hv, hvS⟩ huv
      obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact huv
      have h : Inc G {v | v ∉ S} u v := inc_of_walk hG w (hroot v hvS)
      rcases Relation.ReflTransGen.cases_head h with h | ⟨c, h, _⟩
      · exact Subtype.ext h
      · exact absurd (huS (mem_up.2 ⟨h.1, h.2.1⟩)) h.2.2
    · intro c
      induction c using SimpleGraph.ConnectedComponent.ind with
      | _ v =>
        obtain ⟨j, hj, hjS, hi⟩ := exists_counted G S v.1 v.2
        exact ⟨⟨j, hj, hjS⟩, SimpleGraph.ConnectedComponent.sound
          (hi.reachable (A := {v | v ∉ S}) hj v.2).symm⟩
  unfold comps
  rw [← Nat.card_eq_of_bijective f hf]
  exact Nat.subtype_card _ fun v => by simp

/-- The strict descendants of `i` come before `i`. -/
theorem lt_of_mem_desc {G : SimpleGraph (Fin n)} {i v : Fin n} (h : v ∈ desc G i) : v < i := by
  obtain ⟨h1, -⟩ := (Finset.mem_filter.1 h).2
  exact h1

/-- The strict descendants of `i` are the smaller vertices with an increasing path to `i`. -/
private theorem mem_desc {G : SimpleGraph (Fin n)} (hG : IsPEO G) {i v : Fin n} :
    v ∈ desc G i ↔ v < i ∧ Inc G {w | w ≤ i} v i := by
  simp only [desc, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h, ⟨w⟩⟩
    exact ⟨h, inc_of_walk hG w fun u hu hlt => absurd hlt (not_lt.2 hu)⟩
  · rintro ⟨h, hi⟩
    exact ⟨h, hi.reachable (le_refl i) h.le⟩

private theorem desc_closed {G : SimpleGraph (Fin n)} (hG : IsPEO G) {i v u : Fin n}
    (hv : v ∈ desc G i) (hu : u ∈ up G v) (hi : u < i) : u ∈ desc G i := by
  obtain ⟨h1, h2⟩ := (mem_desc hG).1 hv
  exact (mem_desc hG).2 ⟨hi, h2.closed hG (le_refl i)
    (fun u hu hlt => absurd hlt (not_lt.2 hu)) h1.le u hi.le (mem_up.1 hu).2⟩

private theorem mem_up_of_desc {G : SimpleGraph (Fin n)} (hG : IsPEO G) {i v u : Fin n}
    (hv : v ∈ desc G i) (hu : u ∈ up G v) (hi : i < u) : u ∈ up G i :=
  mem_up.2 ⟨hi, ((mem_desc hG).1 hv).2.adj_top hG hi (mem_up.1 hu).2⟩

private theorem not_desc_of_up {G : SimpleGraph (Fin n)} (hG : IsPEO G) {i v u : Fin n}
    (hi : v < i) (hv : v ∉ desc G i) (hu : u ∈ up G v) : u ∉ desc G i ∧ u ≠ i := by
  obtain ⟨h1, h2⟩ := mem_up.1 hu
  constructor
  · intro h
    obtain ⟨h3, h4⟩ := (mem_desc hG).1 h
    exact hv ((mem_desc hG).2 ⟨hi, Relation.ReflTransGen.head ⟨h1, h2, h3.le⟩ h4⟩)
  · rintro rfl
    exact hv ((mem_desc hG).2 ⟨hi, Relation.ReflTransGen.single ⟨h1, h2, le_refl u⟩⟩)

private theorem clo_congr {W K : Finset (Fin n)} {β β' : Fin n → ℕ} (h : ∀ k ∈ K, β k = β' k)
    (R : Fin n → Finset (Fin n)) (q : ℕ) (P N : Finset (Fin n)) :
    clo W K β R q P N = clo W K β' R q P N := by
  unfold clo
  refine Finset.sup_congr rfl fun U _ => ?_
  rw [Finset.sum_congr rfl fun k hk => by rw [h k (Finset.mem_filter.1 hk).1]]

/-- A bonus depends only on the bonuses of the strict descendants. -/
theorem bonusStep_congr (G : SimpleGraph (Fin n)) (p q : ℕ) (P N : Finset (Fin n))
    {b b' : Fin n → ℕ} (i : Fin n) (h : ∀ k ∈ desc G i, b k = b' k) :
    bonusStep G p q P N b i = bonusStep G p q P N b' i := by
  unfold bonusStep
  simp only
  rw [clo_congr (K := (desc G i).filter fun k => i ∉ up G k)
      (fun k hk => h k (Finset.mem_filter.1 hk).1),
    clo_congr (K := desc G i) h]

private theorem foldl_update_of_notMem (g : (Fin n → ℕ) → Fin n → ℕ) (l : List (Fin n)) :
    ∀ (b : Fin n → ℕ) (k : Fin n), k ∉ l →
      l.foldl (fun b i => Function.update b i (g b i)) b k = b k := by
  induction l with
  | nil => exact fun _ _ _ => rfl
  | cons a l ih =>
    intro b k hk
    rw [List.mem_cons, not_or] at hk
    rw [List.foldl_cons, ih _ _ hk.2, Function.update_of_ne hk.1]

private theorem foldl_update_eq (g : (Fin n → ℕ) → Fin n → ℕ)
    (hg : ∀ b b' i, (∀ k < i, b k = b' k) → g b i = g b' i) (l : List (Fin n)) :
    l.Pairwise (· < ·) → ∀ (b : Fin n → ℕ), ∀ i ∈ l,
      l.foldl (fun b i => Function.update b i (g b i)) b i =
        g (l.foldl (fun b i => Function.update b i (g b i)) b) i := by
  induction l with
  | nil => exact fun _ _ _ h => absurd h List.not_mem_nil
  | cons a l ih =>
    intro hl b i hi
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hl
    rcases List.mem_cons.1 hi with rfl | hi
    · have h3 : i ∉ l := fun h => lt_irrefl _ (h1 i h)
      rw [hg _ b i fun k hk => foldl_update_of_notMem g (i :: l) b k fun h => ?_]
      · rw [List.foldl_cons, foldl_update_of_notMem g l _ i h3, Function.update_self]
      · rcases List.mem_cons.1 h with rfl | h
        · exact lt_irrefl _ hk
        · exact lt_asymm hk (h1 k h)
    · rw [List.foldl_cons]
      exact ih h2 _ i hi

/-- The bonuses satisfy their defining recursion. -/
theorem bonus_eq (G : SimpleGraph (Fin n)) (p q : ℕ) (P N : Finset (Fin n)) (i : Fin n) :
    bonus G p q P N i = bonusStep G p q P N (bonus G p q P N) i := by
  exact foldl_update_eq (bonusStep G p q P N)
    (fun b b' i h => bonusStep_congr G p q P N i fun k hk => h k (lt_of_mem_desc hk))
    (List.finRange n) (List.sortedLT_finRange n).pairwise _ i (List.mem_finRange i)

/-! ## Maxima over the allowed sets -/

/-- The allowed subsets of `A`: those containing `P ∩ A` and disjoint from `N`. -/
private noncomputable def Al (P N A : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  A.powerset.filter fun U => P ∩ A ⊆ U ∧ Disjoint U N

private theorem mem_al {P N A U : Finset (Fin n)} :
    U ∈ Al P N A ↔ U ⊆ A ∧ P ∩ A ⊆ U ∧ Disjoint U N := by
  simp [Al]

private theorem al_nonempty {P N : Finset (Fin n)} (h : Disjoint P N) (A : Finset (Fin n)) :
    (Al P N A).Nonempty :=
  ⟨P ∩ A, mem_al.2 ⟨Finset.inter_subset_right, subset_rfl,
    Finset.disjoint_of_subset_left Finset.inter_subset_left h⟩⟩

/-- The largest value of `φ` on the allowed subsets of `A`. -/
private noncomputable def mx (P N A : Finset (Fin n)) (φ : Finset (Fin n) → ℤ) : ℤ :=
  if h : (Al P N A).Nonempty then (Al P N A).sup' h φ else 0

private theorem le_mx {P N A U : Finset (Fin n)} (φ : Finset (Fin n) → ℤ) (hU : U ∈ Al P N A) :
    φ U ≤ mx P N A φ := by
  unfold mx
  rw [dite_eq_left ⟨U, hU⟩]
  exact Finset.le_sup' φ hU

private theorem exists_mx {P N : Finset (Fin n)} (h : Disjoint P N) (A : Finset (Fin n))
    (φ : Finset (Fin n) → ℤ) : ∃ U ∈ Al P N A, mx P N A φ = φ U := by
  unfold mx
  rw [dite_eq_left (al_nonempty h A)]
  exact Finset.exists_mem_eq_sup' _ φ

private theorem mx_le {P N : Finset (Fin n)} (h : Disjoint P N) {A : Finset (Fin n)}
    {φ : Finset (Fin n) → ℤ} {c : ℤ} (hc : ∀ U ∈ Al P N A, φ U ≤ c) : mx P N A φ ≤ c := by
  obtain ⟨U, hU, he⟩ := exists_mx h A φ
  exact he ▸ hc U hU

private theorem sup_eq_mx {P N : Finset (Fin n)} (h : Disjoint P N) (A : Finset (Fin n))
    (φ : Finset (Fin n) → ℤ) :
    ((Al P N A).sup fun U => ((φ U : ℤ) : WithBot ℤ)) = ((mx P N A φ : ℤ) : WithBot ℤ) := by
  refine le_antisymm (Finset.sup_le fun U hU => WithBot.coe_le_coe.2 (le_mx φ hU)) ?_
  obtain ⟨U, hU, he⟩ := exists_mx h A φ
  rw [he]
  exact Finset.le_sup (f := fun U => ((φ U : ℤ) : WithBot ℤ)) hU

private theorem mx_congr_add {P N : Finset (Fin n)} (h : Disjoint P N) {A : Finset (Fin n)}
    {φ ψ : Finset (Fin n) → ℤ} (c : ℤ) (hc : ∀ U ∈ Al P N A, φ U = ψ U + c) :
    mx P N A φ = mx P N A ψ + c := by
  refine le_antisymm (mx_le h fun U hU => ?_) ?_
  · rw [hc U hU]
    have := le_mx ψ hU
    omega
  · obtain ⟨U, hU, he⟩ := exists_mx h A ψ
    rw [he, ← hc U hU]
    exact le_mx φ hU

/-- The maximum of a sum of two functions of independent parts is the sum of the maxima. -/
private theorem mx_union {P N : Finset (Fin n)} (h : Disjoint P N) {D E : Finset (Fin n)}
    (hDE : Disjoint D E) {φ φ₁ φ₂ : Finset (Fin n) → ℤ}
    (hφ : ∀ U ∈ Al P N (D ∪ E), φ U = φ₁ (U ∩ D) + φ₂ (U ∩ E)) :
    mx P N (D ∪ E) φ = mx P N D φ₁ + mx P N E φ₂ := by
  refine le_antisymm (mx_le h fun U hU => ?_) ?_
  · obtain ⟨-, h2, h3⟩ := mem_al.1 hU
    have key : ∀ B ⊆ D ∪ E, U ∩ B ∈ Al P N B := fun B hB =>
      mem_al.2 ⟨Finset.inter_subset_right, fun x hx => Finset.mem_inter.2
        ⟨h2 (Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hx).1, hB (Finset.mem_inter.1 hx).2⟩),
          (Finset.mem_inter.1 hx).2⟩,
        Finset.disjoint_of_subset_left Finset.inter_subset_left h3⟩
    rw [hφ U hU]
    exact add_le_add (le_mx φ₁ (key D Finset.subset_union_left))
      (le_mx φ₂ (key E Finset.subset_union_right))
  · obtain ⟨U, hU, he⟩ := exists_mx h D φ₁
    obtain ⟨V, hV, he'⟩ := exists_mx h E φ₂
    obtain ⟨u1, u2, u3⟩ := mem_al.1 hU
    obtain ⟨v1, v2, v3⟩ := mem_al.1 hV
    have hUV : U ∪ V ∈ Al P N (D ∪ E) := by
      refine mem_al.2 ⟨Finset.union_subset_union u1 v1, ?_, Finset.disjoint_union_left.2 ⟨u3, v3⟩⟩
      rw [Finset.inter_union_distrib_left]
      exact Finset.union_subset_union u2 v2
    have e1 : (U ∪ V) ∩ D = U := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 u1,
        Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_of_subset_left v1 hDE.symm),
        Finset.union_empty]
    have e2 : (U ∪ V) ∩ E = V := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 v1,
        Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_of_subset_left u1 hDE),
        Finset.empty_union]
    have := le_mx φ hUV
    rwa [hφ _ hUV, e1, e2, ← he, ← he'] at this

private theorem al_insert {P N A : Finset (Fin n)} {j : Fin n} (hj : j ∉ A)
    {U : Finset (Fin n)} (hU : U ∈ Al P N (insert j A)) :
    (j ∉ P ∧ U ∈ Al P N A) ∨ (j ∉ N ∧ ∃ V ∈ Al P N A, U = insert j V) := by
  obtain ⟨h1, h2, h3⟩ := mem_al.1 hU
  by_cases hjU : j ∈ U
  · refine Or.inr ⟨Finset.disjoint_left.1 h3 hjU, U.erase j, mem_al.2 ⟨?_, ?_, ?_⟩,
      (Finset.insert_erase hjU).symm⟩
    · intro x hx
      obtain ⟨h4, h5⟩ := Finset.mem_erase.1 hx
      exact (Finset.mem_insert.1 (h1 h5)).resolve_left h4
    · intro x hx
      obtain ⟨h4, h5⟩ := Finset.mem_inter.1 hx
      exact Finset.mem_erase.2 ⟨fun e => hj (e ▸ h5),
        h2 (Finset.mem_inter.2 ⟨h4, Finset.mem_insert_of_mem h5⟩)⟩
    · exact Finset.disjoint_of_subset_left (Finset.erase_subset _ _) h3
  · refine Or.inl ⟨fun hP => hjU (h2 (Finset.mem_inter.2 ⟨hP, Finset.mem_insert_self _ _⟩)),
      mem_al.2 ⟨fun x hx => (Finset.mem_insert.1 (h1 hx)).resolve_left fun e => hjU (e ▸ hx),
        fun x hx => ?_, h3⟩⟩
    obtain ⟨h4, h5⟩ := Finset.mem_inter.1 hx
    exact h2 (Finset.mem_inter.2 ⟨h4, Finset.mem_insert_of_mem h5⟩)

private theorem al_of_out {P N A : Finset (Fin n)} {j : Fin n} (hP : j ∉ P)
    {U : Finset (Fin n)} (hU : U ∈ Al P N A) : U ∈ Al P N (insert j A) := by
  obtain ⟨h1, h2, h3⟩ := mem_al.1 hU
  refine mem_al.2 ⟨h1.trans (Finset.subset_insert _ _), fun x hx => ?_, h3⟩
  obtain ⟨h4, h5⟩ := Finset.mem_inter.1 hx
  exact h2 (Finset.mem_inter.2
    ⟨h4, (Finset.mem_insert.1 h5).resolve_left fun e => hP (e ▸ h4)⟩)

private theorem al_of_in {P N A : Finset (Fin n)} {j : Fin n} (hN : j ∉ N)
    {U : Finset (Fin n)} (hU : U ∈ Al P N A) : insert j U ∈ Al P N (insert j A) := by
  obtain ⟨h1, h2, h3⟩ := mem_al.1 hU
  refine mem_al.2 ⟨Finset.insert_subset_insert _ h1, fun x hx => ?_,
    Finset.disjoint_insert_left.2 ⟨hN, h3⟩⟩
  obtain ⟨h4, h5⟩ := Finset.mem_inter.1 hx
  rcases Finset.mem_insert.1 h5 with h | h
  · exact h ▸ Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (h2 (Finset.mem_inter.2 ⟨h4, h⟩))

/-- One more vertex: it stays out of the set or goes into it. -/
private theorem mx_insert {P N A : Finset (Fin n)} (h : Disjoint P N) {j : Fin n} (hj : j ∉ A)
    (φ : Finset (Fin n) → ℤ) : mx P N (insert j A) φ =
      if j ∈ P then mx P N A fun U => φ (insert j U) else
        if j ∈ N then mx P N A φ else max (mx P N A φ) (mx P N A fun U => φ (insert j U)) := by
  have hin : j ∉ N → (mx P N A fun U => φ (insert j U)) ≤ mx P N (insert j A) φ :=
    fun hN => mx_le h fun U hU => le_mx φ (al_of_in hN hU)
  have hout : j ∉ P → mx P N A φ ≤ mx P N (insert j A) φ :=
    fun hP => mx_le h fun U hU => le_mx φ (al_of_out hP hU)
  split_ifs with hP hN
  · refine le_antisymm (mx_le h fun U hU => ?_) (hin (Finset.disjoint_left.1 h hP))
    rcases al_insert hj hU with ⟨h1, -⟩ | ⟨-, V, hV, rfl⟩
    · exact absurd hP h1
    · exact le_mx (fun U => φ (insert j U)) hV
  · refine le_antisymm (mx_le h fun U hU => ?_) (hout hP)
    rcases al_insert hj hU with ⟨-, h1⟩ | ⟨h1, -⟩
    · exact le_mx φ h1
    · exact absurd hN h1
  · refine le_antisymm (mx_le h fun U hU => ?_) (max_le (hout hP) (hin hN))
    rcases al_insert hj hU with ⟨-, h1⟩ | ⟨-, V, hV, rfl⟩
    · exact le_max_of_le_left (le_mx φ h1)
    · exact le_max_of_le_right (le_mx (fun U => φ (insert j U)) hV)

/-! ## The two objectives, vertex by vertex -/

/-- The share of `v` in the objective. -/
private noncomputable def tm (G : SimpleGraph (Fin n)) (p q : ℕ) (S : Finset (Fin n))
    (v : Fin n) : ℤ :=
  (if v ∉ S ∧ up G v ⊆ S then (p : ℤ) else 0) - if v ∈ S then (q : ℤ) else 0

/-- The share of `v` in the closure problem. -/
private noncomputable def ct (G : SimpleGraph (Fin n)) (b : Fin n → ℕ) (q : ℕ)
    (S : Finset (Fin n)) (v : Fin n) : ℤ :=
  (if up G v ⊆ S then (b v : ℤ) else 0) - if v ∈ S then (q : ℤ) else 0

/-- The first `m` vertices. -/
private def pre (n m : ℕ) : Finset (Fin n) := Finset.univ.filter fun v => v.val < m

private theorem mem_pre {m : ℕ} {v : Fin n} : v ∈ pre n m ↔ v.val < m := by
  simp [pre]

private theorem pre_succ {m : ℕ} (hm : m < n) : pre n (m + 1) = insert ⟨m, hm⟩ (pre n m) := by
  ext v
  rw [Finset.mem_insert, mem_pre, mem_pre, Fin.ext_iff]
  simp only
  omega

/-- The closure objective inside `D`, as in `clo`. -/
private noncomputable def inner (G : SimpleGraph (Fin n)) (b : Fin n → ℕ) (q : ℕ)
    (D K U : Finset (Fin n)) : ℤ :=
  (∑ k ∈ K.filter fun k => up G k ∩ D ⊆ U, (b k : ℤ)) - (q : ℤ) * U.card

private theorem clo_eq_mx {P N : Finset (Fin n)} (h : Disjoint P N) (G : SimpleGraph (Fin n))
    (b : Fin n → ℕ) (q : ℕ) (D K : Finset (Fin n)) :
    clo D K b (fun k => up G k ∩ D) q P N =
      ((mx P N D (inner G b q D K) : ℤ) : WithBot ℤ) :=
  sup_eq_mx h D (inner G b q D K)

private theorem sum_ct (G : SimpleGraph (Fin n)) (b : Fin n → ℕ) (q : ℕ)
    {D K U : Finset (Fin n)} (hK : K ⊆ D) (hU : U ⊆ D) :
    inner G b q D K U = ∑ v ∈ D,
      ((if v ∈ K ∧ up G v ∩ D ⊆ U then (b v : ℤ) else 0) - if v ∈ U then (q : ℤ) else 0) := by
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const]
  have h1 : (D.filter fun v => v ∈ K ∧ up G v ∩ D ⊆ U) = K.filter fun k => up G k ∩ D ⊆ U := by
    ext v
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hK h.1, h⟩⟩
  have h2 : (D.filter fun v => v ∈ U) = U := by
    ext v
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hU h, h⟩⟩
  rw [h1, h2, nsmul_eq_mul, mul_comm]
  rfl

/-- The closure problem on the vertices before `j` splits into the strict descendants of `j` and
the other vertices, and only the first part depends on whether `j` is chosen. -/
private theorem mx_split {G : SimpleGraph (Fin n)} (hG : IsPEO G) (b : Fin n → ℕ) (q : ℕ)
    {P N : Finset (Fin n)} (hPN : Disjoint P N) (j : Fin n) {K Y Z : Finset (Fin n)}
    (hY : ∀ z ∈ Y, j ≤ z) (hZ : ∀ z ∈ Z, j ≤ z) (hYZ : ∀ u, j < u → (u ∈ Y ↔ u ∈ Z))
    (hK : K ⊆ desc G j) (hKY : ∀ v ∈ desc G j, v ∈ K ↔ (j ∈ up G v → j ∈ Y))
    (hj : up G j ⊆ Y) :
    (mx P N (pre n j) fun U => ∑ v ∈ pre n j, ct G b q (U ∪ Y) v) =
      mx P N (desc G j) (inner G b q (desc G j) K) +
        mx P N (pre n j \ desc G j) fun U => ∑ v ∈ pre n j \ desc G j, ct G b q (U ∪ Z) v := by
  have hD : desc G j ⊆ pre n j := fun v hv => mem_pre.2 (lt_of_mem_desc hv)
  have hdis : Disjoint (desc G j) (pre n j \ desc G j) := Finset.disjoint_sdiff
  have hun : desc G j ∪ (pre n j \ desc G j) = pre n j := Finset.union_sdiff_of_subset hD
  have hmain := mx_union hPN hdis
    (φ := fun U => ∑ v ∈ desc G j ∪ (pre n j \ desc G j), ct G b q (U ∪ Y) v)
    (φ₁ := inner G b q (desc G j) K)
    (φ₂ := fun U => ∑ v ∈ pre n j \ desc G j, ct G b q (U ∪ Z) v) ?_
  · rwa [hun] at hmain
  intro U hU
  have hUs : U ⊆ pre n j := hun ▸ (mem_al.1 hU).1
  have hYn : ∀ v, v < j → v ∉ Y := fun v hv h => absurd hv (not_lt.2 (hY v h))
  have hZn : ∀ v, v < j → v ∉ Z := fun v hv h => absurd hv (not_lt.2 (hZ v h))
  rw [Finset.sum_union hdis, sum_ct G b q hK Finset.inter_subset_right]
  congr 1
  · refine Finset.sum_congr rfl fun v hv => ?_
    have hvj := lt_of_mem_desc hv
    unfold ct
    congr 1
    · refine if_congr ?_ rfl rfl
      constructor
      · intro h
        refine ⟨(hKY v hv).2 fun h1 => ?_, fun u hu => ?_⟩
        · refine (Finset.mem_union.1 (h h1)).resolve_left fun h2 => ?_
          exact lt_irrefl _ (mem_pre.1 (hUs h2))
        · obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hu
          exact Finset.mem_inter.2 ⟨(Finset.mem_union.1 (h h1)).resolve_right
            (hYn u (lt_of_mem_desc h2)), h2⟩
      · rintro ⟨h1, h2⟩ u hu
        rcases lt_trichotomy u j with h | h | h
        · exact Finset.mem_union_left _ (Finset.mem_inter.1
            (h2 (Finset.mem_inter.2 ⟨hu, desc_closed hG hv hu h⟩))).1
        · subst h
          exact Finset.mem_union_right _ ((hKY v hv).1 h1 hu)
        · exact Finset.mem_union_right _ (hj (mem_up_of_desc hG hv hu h))
    · refine if_congr ?_ rfl rfl
      rw [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun h => ⟨h.resolve_right (hYn v hvj), hv⟩, fun h => Or.inl h.1⟩
  · refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨hv1, hv2⟩ := Finset.mem_sdiff.1 hv
    have hvj : v < j := mem_pre.1 hv1
    unfold ct
    congr 1
    · refine if_congr ?_ rfl rfl
      have key : ∀ u ∈ up G v, (u ∈ U ∪ Y ↔ u ∈ U ∩ (pre n j \ desc G j) ∪ Z) := by
        intro u hu
        obtain ⟨h1, h2⟩ := not_desc_of_up hG hvj hv2 hu
        rw [Finset.mem_union, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        rcases lt_or_gt_of_ne h2 with h | h
        · exact ⟨fun h3 => Or.inl ⟨h3.resolve_right (hYn u h), mem_pre.2 h, h1⟩,
            fun h3 => Or.inl (h3.resolve_right (hZn u h)).1⟩
        · have h4 : u ∉ U := fun h3 => lt_asymm h (mem_pre.1 (hUs h3))
          rw [hYZ u h]
          exact ⟨fun h3 => Or.inr (h3.resolve_left h4),
            fun h3 => Or.inr (h3.resolve_left fun h5 => h4 h5.1)⟩
      exact ⟨fun h u hu => (key u hu).1 (h hu), fun h u hu => (key u hu).2 (h hu)⟩
    · refine if_congr ?_ rfl rfl
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_inter]
      exact ⟨fun h => Or.inl ⟨h.resolve_right (hYn v hvj), hv⟩,
        fun h => Or.inl (h.resolve_right (hZn v hvj)).1⟩

/-- The maxima of the two problems on the first `m` vertices agree, whatever is chosen among the
other vertices. -/
private theorem mx_prefix {G : SimpleGraph (Fin n)} (hG : IsPEO G) (p q : ℕ)
    {P N : Finset (Fin n)} (hPN : Disjoint P N) (m : ℕ) : m ≤ n → ∀ Z : Finset (Fin n),
      (∀ z ∈ Z, m ≤ z.val) →
      (mx P N (pre n m) fun U => ∑ v ∈ pre n m, tm G p q (U ∪ Z) v) =
        mx P N (pre n m) fun U => ∑ v ∈ pre n m, ct G (bonus G p q P N) q (U ∪ Z) v := by
  induction m with
  | zero =>
    intro _ Z _
    have h : pre n 0 = ∅ := by
      ext v
      simp [pre]
    simp only [h, Finset.sum_empty]
  | succ m ih =>
    intro hm Z hZ
    set b := bonus G p q P N with hb
    let j : Fin n := ⟨m, hm⟩
    have hjp : j ∉ pre n m := fun h => lt_irrefl _ (mem_pre.1 h)
    have hjZ : j ∉ Z := fun h => absurd (hZ j h) (Nat.not_succ_le_self m)
    have hZ1 : ∀ z ∈ Z, m ≤ z.val := fun z hz => Nat.le_of_succ_le (hZ z hz)
    have hZ2 : ∀ z ∈ insert j Z, m ≤ z.val := by
      intro z hz
      rcases Finset.mem_insert.1 hz with h | h
      · exact h ▸ le_rfl
      · exact hZ1 z h
    have ih1 := ih (Nat.le_of_succ_le hm) Z hZ1
    have ih2 := ih (Nat.le_of_succ_le hm) (insert j Z) hZ2
    have hUj : ∀ U ∈ Al P N (pre n m), j ∉ U := fun U hU h => hjp ((mem_al.1 hU).1 h)
    have hup : ∀ U ∈ Al P N (pre n m), ∀ Y, (up G j ⊆ U ∪ Y ↔ up G j ⊆ Y) := by
      intro U hU Y
      refine ⟨fun h u hu => (Finset.mem_union.1 (h hu)).resolve_left fun h1 => ?_,
        fun h => h.trans Finset.subset_union_right⟩
      exact lt_asymm (mem_pre.1 ((mem_al.1 hU).1 h1)) (mem_up.1 hu).1
    have hupj : up G j ⊆ insert j Z ↔ up G j ⊆ Z := by
      refine ⟨fun h u hu => (Finset.mem_insert.1 (h hu)).resolve_left fun h1 => ?_,
        fun h => h.trans (Finset.subset_insert _ _)⟩
      exact lt_irrefl _ (h1 ▸ (mem_up.1 hu).1)
    have hins : ∀ U : Finset (Fin n), insert j U ∪ Z = U ∪ insert j Z := fun U => by
      rw [Finset.insert_union, Finset.union_insert]
    have t1 : (mx P N (pre n m) fun U => ∑ v ∈ insert j (pre n m), tm G p q (U ∪ Z) v) =
        (mx P N (pre n m) fun U => ∑ v ∈ pre n m, tm G p q (U ∪ Z) v) +
          if up G j ⊆ Z then (p : ℤ) else 0 := by
      refine mx_congr_add hPN _ fun U hU => ?_
      have h1 : j ∉ U ∪ Z := fun h => (Finset.mem_union.1 h).elim (hUj U hU) hjZ
      rw [Finset.sum_insert hjp, add_comm]
      congr 1
      simp only [tm, h1, not_false_eq_true, true_and, hup U hU, ite_false, sub_zero]
    have t2 : (mx P N (pre n m) fun U => ∑ v ∈ insert j (pre n m), tm G p q (insert j U ∪ Z) v) =
        (mx P N (pre n m) fun U => ∑ v ∈ pre n m, tm G p q (U ∪ insert j Z) v) + -(q : ℤ) := by
      refine mx_congr_add hPN _ fun U hU => ?_
      have h1 : j ∈ U ∪ insert j Z := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      rw [hins, Finset.sum_insert hjp, add_comm]
      congr 1
      simp only [tm, h1, not_true_eq_false, false_and, ite_false, ite_true, zero_sub]
    have c1 : (mx P N (pre n m) fun U => ∑ v ∈ insert j (pre n m), ct G b q (U ∪ Z) v) =
        (mx P N (pre n m) fun U => ∑ v ∈ pre n m, ct G b q (U ∪ Z) v) +
          if up G j ⊆ Z then (b j : ℤ) else 0 := by
      refine mx_congr_add hPN _ fun U hU => ?_
      have h1 : j ∉ U ∪ Z := fun h => (Finset.mem_union.1 h).elim (hUj U hU) hjZ
      rw [Finset.sum_insert hjp, add_comm]
      congr 1
      simp only [ct, h1, hup U hU, ite_false, sub_zero]
    have c2 : (mx P N (pre n m) fun U => ∑ v ∈ insert j (pre n m), ct G b q (insert j U ∪ Z) v) =
        (mx P N (pre n m) fun U => ∑ v ∈ pre n m, ct G b q (U ∪ insert j Z) v) +
          ((if up G j ⊆ Z then (b j : ℤ) else 0) - q) := by
      refine mx_congr_add hPN _ fun U hU => ?_
      have h1 : j ∈ U ∪ insert j Z := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      rw [hins, Finset.sum_insert hjp, add_comm]
      congr 1
      simp only [ct, h1, hup U hU, hupj, ite_true]
    rw [pre_succ hm, mx_insert hPN hjp, mx_insert hPN hjp, t1, t2, c1, c2, ih1, ih2]
    have hbj : b j = bonusStep G p q P N b j := bonus_eq G p q P N j
    by_cases hP : j ∈ P
    · have h0 : b j = 0 := by rw [hbj, bonusStep, ite_eq_left hP]
      simp only [hP, ite_true, h0, Nat.cast_zero, ite_self, zero_sub]
    by_cases hN : j ∈ N
    · have h0 : b j = p := by rw [hbj, bonusStep, ite_eq_right hP, ite_eq_left hN]
      simp only [hP, hN, ite_true, ite_false, h0]
    simp only [hP, hN, ite_false]
    by_cases hu : up G j ⊆ Z
    · have s1 := mx_split hG b q hPN j (K := (desc G j).filter fun k => j ∉ up G k) (Y := Z)
        (Z := Z) hZ1 hZ1 (fun _ _ => Iff.rfl) (Finset.filter_subset _ _)
        (fun v hv => by simp only [Finset.mem_filter, hv, true_and, hjZ, imp_false]) hu
      have s2 := mx_split hG b q hPN j (K := desc G j) (Y := insert j Z) (Z := Z) hZ2 hZ1
        (fun u hu => by simp only [Finset.mem_insert, hu.ne', false_or]) subset_rfl
        (fun v hv => iff_of_true hv fun _ => Finset.mem_insert_self _ _) (hupj.2 hu)
      have h0 := hbj
      rw [bonusStep, ite_eq_right hP, ite_eq_right hN] at h0
      simp only [clo_eq_mx hPN, WithBot.unbotD_coe] at h0
      change (mx P N (pre n m) fun U => ∑ v ∈ pre n m, ct G b q (U ∪ Z) v) = _ at s1
      change (mx P N (pre n m) fun U => ∑ v ∈ pre n m, ct G b q (U ∪ insert j Z) v) = _ at s2
      rw [s1, s2]
      simp only [hu, ite_true]
      omega
    · simp only [hu, ite_false, zero_sub]

private theorem obj_eq_sum {G : SimpleGraph (Fin n)} (hG : IsPEO G) (p q : ℕ)
    (S : Finset (Fin n)) : obj G p q S = ∑ v, tm G p q S v := by
  unfold obj tm
  rw [comps_eq_card_counted hG, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    Finset.sum_const, Finset.sum_const, Finset.filter_univ_mem, nsmul_eq_mul, nsmul_eq_mul,
    mul_comm (p : ℤ), mul_comm (q : ℤ)]

/-- The bonus decomposition: for a perfect elimination order and disjoint forced sets, the best
objective is the closure problem with the bonuses as rewards and the later neighbourhoods as
required sets. -/
theorem opt_eq_clo {G : SimpleGraph (Fin n)} (hG : IsPEO G) (p q : ℕ) {P N : Finset (Fin n)}
    (hPN : Disjoint P N) :
    opt G p q P N = clo Finset.univ Finset.univ (bonus G p q P N) (up G) q P N := by
  have hpre : pre n n = Finset.univ := by
    ext v
    simp [pre]
  have h := mx_prefix hG p q hPN n le_rfl ∅ (fun z hz => absurd hz (Finset.notMem_empty z))
  simp only [hpre, Finset.union_empty] at h
  have h1 : opt G p q P N = ((mx P N Finset.univ fun U => ∑ v, tm G p q U v : ℤ) : WithBot ℤ) := by
    rw [← sup_eq_mx hPN]
    unfold opt
    refine Finset.sup_congr ?_ fun U _ => by rw [obj_eq_sum hG]
    ext U
    simp [mem_al]
  have h2 : clo Finset.univ Finset.univ (bonus G p q P N) (up G) q P N =
      ((mx P N Finset.univ (inner G (bonus G p q P N) q Finset.univ Finset.univ) : ℤ) :
        WithBot ℤ) := by
    rw [← clo_eq_mx hPN]
    simp only [Finset.inter_univ]
  rw [h1, h2, h]
  congr 1
  rw [← add_zero (mx P N Finset.univ (inner G (bonus G p q P N) q Finset.univ Finset.univ))]
  refine mx_congr_add hPN 0 fun U _ => ?_
  rw [sum_ct G _ q subset_rfl (Finset.subset_univ U), add_zero]
  simp only [Finset.mem_univ, true_and, Finset.inter_univ]
  rfl

end ChordalToughnessUnderEdgeDeletions
