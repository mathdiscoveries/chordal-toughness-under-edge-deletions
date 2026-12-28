/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChordalToughnessUnderEdgeDeletions.Shared
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-! # Chordal graphs: simplicial vertices, elimination orders and relabelling

Dirac's theorem in the form used by the algorithm: every nonempty vertex set of a chordal graph
contains a vertex whose neighbours inside the set are pairwise adjacent. Conversely a graph with a
perfect elimination order is chordal. Relabelling the vertices by a permutation changes no
component count, toughness or scattering number. -/
@[expose] public section
namespace ChordalToughnessUnderEdgeDeletions

variable {n : ℕ}

/-! ## Induced cycles -/

/-- Adjacency in the cycle graph in terms of the values of the vertices. -/
private theorem cycle_adj_iff {m : ℕ} (hm : 3 ≤ m) (u v : Fin m) :
    (SimpleGraph.cycleGraph m).Adj u v ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
      (u.val = 0 ∧ v.val + 1 = m) ∨ (v.val = 0 ∧ u.val + 1 = m) := by
  have key : ∀ a b : Fin m, (a - b).val = 1 ↔ b.val + 1 = a.val ∨ (a.val = 0 ∧ b.val + 1 = m) := by
    intro a b
    have ha := a.isLt
    have hb := b.isLt
    rw [Fin.sub_def]
    simp only
    rcases le_or_gt b.val a.val with h | h
    · rw [show m - b.val + a.val = (a.val - b.val) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  rw [SimpleGraph.cycleGraph_adj', key, key]
  omega

/-- A sequence `p 0, …, p l` with `l ≥ 2` whose only adjacencies are the consecutive ones, closed
by a vertex `v` adjacent to exactly the two ends, is an induced cycle. -/
private theorem not_chordal_of_path {G : SimpleGraph (Fin n)} {l : ℕ} (hl : 2 ≤ l)
    (p : ℕ → Fin n) (v : Fin n)
    (hinj : ∀ i j, i ≤ l → j ≤ l → p i = p j → i = j)
    (hadj : ∀ i j, i ≤ l → j ≤ l → (G.Adj (p i) (p j) ↔ i + 1 = j ∨ j + 1 = i))
    (hv : ∀ i, i ≤ l → p i ≠ v)
    (hva : ∀ i, i ≤ l → (G.Adj v (p i) ↔ i = 0 ∨ i = l)) : ¬ Chordal G := by
  intro hG
  refine (hG (l + 2) (by omega)).false ⟨⟨fun k => if k.val ≤ l then p k.val else v, ?_⟩, ?_⟩
  · intro a b hab
    have ha := a.isLt
    have hb := b.isLt
    simp only at hab
    apply Fin.ext
    split_ifs at hab with h1 h2 h2
    · exact hinj _ _ h1 h2 hab
    · exact absurd hab (hv _ h1)
    · exact absurd hab.symm (hv _ h2)
    · omega
  · intro a b
    have ha := a.isLt
    have hb := b.isLt
    rw [cycle_adj_iff (by omega)]
    change G.Adj (if a.val ≤ l then p a.val else v) (if b.val ≤ l then p b.val else v) ↔ _
    split_ifs with h1 h2 h2
    · rw [hadj _ _ h1 h2]
      omega
    · rw [G.adj_comm, hva _ h1]
      omega
    · rw [hva _ h2]
      omega
    · have : ¬ G.Adj v v := G.irrefl
      simp only [this, false_iff]
      omega

/-- In a chordal graph, two neighbours `x`, `y` of `v` that are joined through a set `C` avoiding
`v` and its neighbours are adjacent. -/
private theorem adj_of_joined {G : SimpleGraph (Fin n)} (hG : Chordal G) {C : Set (Fin n)}
    {v x y : Fin n} (hC : ∀ c ∈ C, c ≠ v ∧ ¬ G.Adj v c) (hx : G.Adj v x) (hy : G.Adj v y)
    (hxy : x ≠ y)
    (hr : (G.induce {w | w ∈ C ∨ w = x ∨ w = y}).Reachable ⟨x, Or.inr (Or.inl rfl)⟩
      ⟨y, Or.inr (Or.inr rfl)⟩) : G.Adj x y := by
  by_contra hna
  set H := G.induce {w | w ∈ C ∨ w = x ∨ w = y} with hH
  set x' : {w | w ∈ C ∨ w = x ∨ w = y} := ⟨x, Or.inr (Or.inl rfl)⟩ with hx'
  set y' : {w | w ∈ C ∨ w = x ∨ w = y} := ⟨y, Or.inr (Or.inr rfl)⟩ with hy'
  obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
  have hne : x' ≠ y' := fun h => hxy (congrArg Subtype.val h)
  have hl : 2 ≤ w.length := by
    rw [hw]
    exact hr.one_lt_dist_of_ne_of_not_adj hne hna
  have hd : ∀ i, i ≤ w.length → H.dist x' (w.getVert i) = i := by
    intro i hi
    have h1 := SimpleGraph.dist_le (w.take i)
    have h2 := SimpleGraph.dist_le (w.drop i)
    have h3 := (w.take i).reachable.dist_triangle_left y'
    rw [SimpleGraph.Walk.take_length] at h1
    rw [SimpleGraph.Walk.drop_length] at h2
    omega
  have hends : ∀ i, i ≤ w.length → i ≠ 0 → i ≠ w.length → (w.getVert i).val ∈ C := by
    intro i hi h0 h1
    rcases (w.getVert i).2 with h | h | h
    · exact h
    · have h2 : w.getVert i = x' := Subtype.ext h
      have h3 := hd i hi
      rw [h2, SimpleGraph.dist_self] at h3
      exact absurd h3.symm h0
    · have h2 : w.getVert i = y' := Subtype.ext h
      have h3 := hd i hi
      rw [h2, ← hw] at h3
      exact absurd h3.symm h1
  have hval : ∀ i, i ≤ w.length → (i = 0 ∧ (w.getVert i).val = x) ∨
      (i = w.length ∧ (w.getVert i).val = y) ∨ (i ≠ 0 ∧ i ≠ w.length ∧ (w.getVert i).val ∈ C) := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0
      exact Or.inl ⟨rfl, by rw [SimpleGraph.Walk.getVert_zero]⟩
    by_cases h1 : i = w.length
    · exact Or.inr (Or.inl ⟨h1, by rw [h1, SimpleGraph.Walk.getVert_length]⟩)
    · exact Or.inr (Or.inr ⟨h0, h1, hends i hi h0 h1⟩)
  refine not_chordal_of_path (G := G) hl (fun i => (w.getVert i).val) v ?_ ?_ ?_ ?_ hG
  · intro i j hi hj hij
    rw [← hd i hi, ← hd j hj, Subtype.ext hij]
  · intro i j hi hj
    constructor
    · intro h
      have h1 : H.Adj (w.getVert i) (w.getVert j) := h
      have h2 := h1.diff_dist_adj (u := x')
      have h3 : i ≠ j := by
        rintro rfl
        exact h1.ne rfl
      rw [hd i hi, hd j hj] at h2
      omega
    · rintro (h | h)
      · subst h
        exact w.adj_getVert_succ (by omega)
      · subst h
        exact (w.adj_getVert_succ (by omega)).symm
  · intro i hi
    rcases hval i hi with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩
    · simpa [h] using hx.ne'
    · simpa [h] using hy.ne'
    · exact (hC _ h).1
  · intro i hi
    rcases hval i hi with ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨h0, h1, h⟩
    · exact iff_of_true (by rw [h]; exact hx) (Or.inl h0)
    · exact iff_of_true (by rw [h]; exact hy) (Or.inr h0)
    · exact iff_of_false (hC _ h).2 (not_or.2 ⟨h0, h1⟩)

/-! ## Dirac's theorem -/

/-- In a chordal graph, if `W` is not contained in the closed neighbourhood of `v ∈ W`, then some
vertex of `W` outside this neighbourhood has pairwise adjacent neighbours in `W`. -/
private theorem exists_simplicial_far {G : SimpleGraph (Fin n)} (hG : Chordal G) :
    ∀ (k : ℕ) (W : Finset (Fin n)), W.card ≤ k → ∀ v ∈ W, (∃ c ∈ W, c ≠ v ∧ ¬ G.Adj v c) →
      ∃ z ∈ W, z ≠ v ∧ ¬ G.Adj v z ∧
        ∀ u ∈ W, ∀ w ∈ W, u ≠ w → G.Adj z u → G.Adj z w → G.Adj u w := by
  classical
  intro k
  induction k with
  | zero =>
    intro W hW v hv
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hW)] at hv
    exact absurd hv (Finset.notMem_empty v)
  | succ k ih =>
    rintro W hW v hv ⟨c₀, hc₀, hcv, hca⟩
    -- the component `C` of `c₀` among the vertices of `W` far from `v`
    let r : Fin n → Fin n → Prop := fun a b => G.Adj a b ∧ b ∈ W ∧ b ≠ v ∧ ¬ G.Adj v b
    let C : Set (Fin n) := {u | Relation.ReflTransGen r c₀ u}
    have hCs : ∀ u ∈ C, u ∈ W ∧ u ≠ v ∧ ¬ G.Adj v u := by
      intro u hu
      rcases Relation.ReflTransGen.cases_tail hu with h | ⟨b, _, h⟩
      · rw [h]
        exact ⟨hc₀, hcv, hca⟩
      · exact h.2
    have hCc : ∀ u ∈ C, ∀ w ∈ W, G.Adj u w → w ∉ C → G.Adj v w := by
      intro u hu w hw huw hwC
      by_contra h
      by_cases hwv : w = v
      · subst hwv
        exact (hCs u hu).2.2 huw.symm
      · exact hwC (Relation.ReflTransGen.tail hu ⟨huw, hw, hwv, h⟩)
    let X : Finset (Fin n) := W.filter fun x => x ∉ C ∧ ∃ u ∈ C, G.Adj u x
    have hXv : ∀ x ∈ X, G.Adj v x := by
      intro x hx
      obtain ⟨h1, h2, u, hu, h3⟩ := Finset.mem_filter.1 hx
      exact hCc u hu x h1 h3 h2
    have hXc : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.Adj x y := by
      intro x hx y hy hxy
      obtain ⟨-, -, a, ha, hax⟩ := Finset.mem_filter.1 hx
      obtain ⟨-, -, b, hb, hby⟩ := Finset.mem_filter.1 hy
      refine adj_of_joined hG (C := C) (fun c hc => (hCs c hc).2) (hXv x hx) (hXv y hy) hxy ?_
      have hreach : ∀ u, ∀ hu : u ∈ C, (G.induce {w | w ∈ C ∨ w = x ∨ w = y}).Reachable
          ⟨c₀, Or.inl Relation.ReflTransGen.refl⟩ ⟨u, Or.inl hu⟩ := by
        intro u hu
        induction hu with
        | refl => exact SimpleGraph.Reachable.refl _
        | tail h1 h2 ih2 =>
          exact ih2.trans (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.2 h2.1))
      have h1 : (G.induce {w | w ∈ C ∨ w = x ∨ w = y}).Adj ⟨a, Or.inl ha⟩
          ⟨x, Or.inr (Or.inl rfl)⟩ := hax
      have h2 : (G.induce {w | w ∈ C ∨ w = x ∨ w = y}).Adj ⟨b, Or.inl hb⟩
          ⟨y, Or.inr (Or.inr rfl)⟩ := hby
      exact h1.reachable.symm.trans (((hreach a ha).symm.trans (hreach b hb)).trans h2.reachable)
    let W' : Finset (Fin n) := W.filter fun x => x ∈ C ∨ x ∈ X
    have hW' : ∀ x, x ∈ W' ↔ x ∈ C ∨ x ∈ X := by
      intro x
      refine Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      rcases h with h | h
      · exact (hCs x h).1
      · exact (Finset.mem_filter.1 h).1
    have hvW' : v ∉ W' := by
      intro h
      rcases (hW' v).1 h with h | h
      · exact (hCs v h).2.1 rfl
      · exact G.irrefl (hXv v h)
    have hcard : W'.card ≤ k := by
      have : W'.card < W.card :=
        Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => hvW' (h hv)⟩
      omega
    -- a vertex of `C` with pairwise adjacent neighbours in `C ∪ X`
    have hz : ∃ z ∈ C, ∀ u ∈ W', ∀ w ∈ W', u ≠ w → G.Adj z u → G.Adj z w → G.Adj u w := by
      by_cases h1 : ∃ x ∈ X, ∃ c ∈ W', c ≠ x ∧ ¬ G.Adj x c
      · obtain ⟨x, hx, h2⟩ := h1
        obtain ⟨z, hz, hzx, hza, hs⟩ := ih W' hcard x ((hW' x).2 (Or.inr hx)) h2
        rcases (hW' z).1 hz with h | h
        · exact ⟨z, h, hs⟩
        · exact absurd (hXc x hx z h hzx.symm) hza
      · push Not at h1
        by_cases h2 : ∃ x ∈ W', ∃ c ∈ W', c ≠ x ∧ ¬ G.Adj x c
        · obtain ⟨x, hx, h3⟩ := h2
          obtain ⟨z, hz, hzx, hza, hs⟩ := ih W' hcard x hx h3
          rcases (hW' z).1 hz with h | h
          · exact ⟨z, h, hs⟩
          · exact absurd (h1 z h x hx hzx.symm).symm hza
        · push Not at h2
          exact ⟨c₀, Relation.ReflTransGen.refl, fun u hu w hw huw _ _ => h2 u hu w hw huw.symm⟩
    obtain ⟨z, hz, hs⟩ := hz
    have hN : ∀ u ∈ W, G.Adj z u → u ∈ W' := by
      intro u hu hzu
      refine (hW' u).2 ?_
      by_cases huC : u ∈ C
      · exact Or.inl huC
      · exact Or.inr (Finset.mem_filter.2 ⟨hu, huC, z, hz, hzu⟩)
    exact ⟨z, (hCs z hz).1, (hCs z hz).2.1, (hCs z hz).2.2, fun u hu w hw huw h1 h2 =>
      hs u (hN u hu h1) w (hN w hw h2) huw h1 h2⟩

/-- Every nonempty vertex set `W` of a chordal graph contains a vertex whose neighbours in `W`
are pairwise adjacent. -/
theorem exists_simplicial {G : SimpleGraph (Fin n)} (hG : Chordal G) (W : Finset (Fin n))
    (hW : W.Nonempty) :
    ∃ v ∈ W, ∀ u ∈ W, ∀ w ∈ W, u ≠ w → G.Adj v u → G.Adj v w → G.Adj u w := by
  by_cases h : ∃ v ∈ W, ∃ c ∈ W, c ≠ v ∧ ¬ G.Adj v c
  · obtain ⟨v, hv, hc⟩ := h
    obtain ⟨z, hz, -, -, hs⟩ := exists_simplicial_far hG W.card W le_rfl v hv hc
    exact ⟨z, hz, hs⟩
  · push Not at h
    obtain ⟨v, hv⟩ := hW
    exact ⟨v, hv, fun u hu w hw huw _ _ => h u hu w hw huw.symm⟩

/-- A graph whose vertices have an injective rank such that the neighbours of higher rank of every
vertex are pairwise adjacent is chordal. -/
theorem chordal_of_rank {G : SimpleGraph (Fin n)} (r : Fin n → ℕ) (hr : Function.Injective r)
    (h : ∀ v u w, r v < r u → r v < r w → u ≠ w → G.Adj v u → G.Adj v w → G.Adj u w) :
    Chordal G := by
  intro m hm
  refine ⟨fun f => ?_⟩
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin m)) (fun i => r (f i))
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hlt : ∀ b, a ≠ b → r (f a) < r (f b) := fun b hb =>
    lt_of_le_of_ne (ha b (Finset.mem_univ b)) fun h => hb (f.injective (hr h))
  have hal := a.isLt
  obtain ⟨u, hu⟩ : ∃ u : Fin m, (u.val = a.val + 1 ∧ a.val + 1 < m) ∨
      (u.val = 0 ∧ a.val + 1 = m) := by
    by_cases h1 : a.val + 1 < m
    · exact ⟨⟨a.val + 1, h1⟩, Or.inl ⟨rfl, h1⟩⟩
    · exact ⟨⟨0, by omega⟩, Or.inr ⟨rfl, by omega⟩⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin m, w.val + 1 = a.val ∨ (a.val = 0 ∧ w.val + 1 = m) := by
    by_cases h1 : a.val = 0
    · exact ⟨⟨m - 1, by omega⟩, Or.inr ⟨h1, by simp only; omega⟩⟩
    · exact ⟨⟨a.val - 1, by omega⟩, Or.inl (by simp only; omega)⟩
  have hau : (SimpleGraph.cycleGraph m).Adj a u := (cycle_adj_iff (by omega) a u).2 (by omega)
  have haw : (SimpleGraph.cycleGraph m).Adj a w := (cycle_adj_iff (by omega) a w).2 (by omega)
  have huw : u ≠ w := fun e => by
    have := congrArg Fin.val e
    omega
  have h1 := h (f a) (f u) (f w) (hlt u hau.ne) (hlt w haw.ne) (fun e => huw (f.injective e))
    (f.map_rel_iff.2 hau) (f.map_rel_iff.2 haw)
  have h2 := (cycle_adj_iff (by omega) u w).1 (f.map_rel_iff.1 h1)
  omega

/-- Relabelling the vertices keeps the number of components. -/
theorem comps_map (G : SimpleGraph (Fin n)) (σ : Fin n ≃ Fin n) (S : Finset (Fin n)) :
    comps (G.map σ.toEmbedding) (S.map σ.toEmbedding) = comps G S := by
  let e : {v | v ∉ S} ≃ {v | v ∉ S.map σ.toEmbedding} :=
    σ.subtypeEquiv fun a => by simp
  let φ : G.induce {v | v ∉ S} ≃g
      (G.map σ.toEmbedding).induce {v | v ∉ S.map σ.toEmbedding} :=
    ⟨e, fun {a b} => SimpleGraph.map_adj_apply (G := G) (f := σ.toEmbedding)⟩
  exact (Nat.card_congr φ.connectedComponentEquiv).symm

private theorem isCut_map (G : SimpleGraph (Fin n)) (σ : Fin n ≃ Fin n) (S : Finset (Fin n)) :
    IsCut (G.map σ.toEmbedding) (S.map σ.toEmbedding) ↔ IsCut G S := by
  unfold IsCut
  rw [comps_map]

private theorem exists_map_eq (σ : Fin n ≃ Fin n) (S : Finset (Fin n)) :
    ∃ T : Finset (Fin n), T.map σ.toEmbedding = S :=
  ⟨S.map σ.symm.toEmbedding, by ext a; simp⟩

/-- Relabelling commutes with deleting edges. -/
theorem del_map (G : SimpleGraph (Fin n)) (σ : Fin n ≃ Fin n) (F : Finset (Sym2 (Fin n))) :
    del (G.map σ.toEmbedding) (F.image (Sym2.map σ)) = (del G F).map σ.toEmbedding := by
  ext a b
  obtain ⟨a, rfl⟩ := σ.surjective a
  obtain ⟨b, rfl⟩ := σ.surjective b
  have h1 : s(σ a, σ b) ∈ F.image (Sym2.map σ) ↔ s(a, b) ∈ F := by
    rw [← Sym2.map_mk]
    exact Finset.mem_image.trans
      ⟨fun ⟨e, he, h⟩ => Sym2.map.injective σ.injective h ▸ he, fun h => ⟨_, h, rfl⟩⟩
  have h2 : ∀ H : SimpleGraph (Fin n), (H.map σ.toEmbedding).Adj (σ a) (σ b) ↔ H.Adj a b :=
    fun H => SimpleGraph.map_adj_apply (G := H) (f := σ.toEmbedding)
  rw [h2]
  simp only [del, SimpleGraph.deleteEdges_adj, Finset.mem_coe, h1, h2]

/-- Relabelling keeps the toughness. -/
theorem tau_map (G : SimpleGraph (Fin n)) (σ : Fin n ≃ Fin n) :
    tau (G.map σ.toEmbedding) = tau G := by
  classical
  refine le_antisymm (Finset.le_inf fun S hS => ?_) (Finset.le_inf fun S hS => ?_)
  · have hS := (Finset.mem_filter.1 hS).2
    have h1 : IsCut (G.map σ.toEmbedding) (S.map σ.toEmbedding) := (isCut_map G σ S).2 hS
    refine (Finset.inf_le (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)).trans ?_
    rw [comps_map, Finset.card_map]
  · have hS := (Finset.mem_filter.1 hS).2
    obtain ⟨T, rfl⟩ := exists_map_eq σ S
    refine (Finset.inf_le (Finset.mem_filter.2
      ⟨Finset.mem_univ _, (isCut_map G σ T).1 hS⟩)).trans ?_
    rw [comps_map, Finset.card_map]

/-- Relabelling keeps the scattering number. -/
theorem sc_map (G : SimpleGraph (Fin n)) (σ : Fin n ≃ Fin n) :
    sc (G.map σ.toEmbedding) = sc G := by
  classical
  refine le_antisymm (Finset.sup_le fun S hS => ?_) (Finset.sup_le fun S hS => ?_)
  · have hS := (Finset.mem_filter.1 hS).2
    obtain ⟨T, rfl⟩ := exists_map_eq σ S
    have h := Finset.le_sup (f := fun S : Finset (Fin n) =>
      (((comps G S : ℤ) - (S.card : ℤ) : ℤ) : WithBot ℤ))
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, (isCut_map G σ T).1 hS⟩)
    rw [comps_map, Finset.card_map]
    exact h
  · have hS := (Finset.mem_filter.1 hS).2
    have h := Finset.le_sup (f := fun S : Finset (Fin n) =>
      (((comps (G.map σ.toEmbedding) S : ℤ) - (S.card : ℤ) : ℤ) : WithBot ℤ))
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, (isCut_map G σ S).2 hS⟩)
    simp only [comps_map, Finset.card_map] at h
    exact h

/-- Relabelling keeps optimal cuts. -/
theorem optimalCut_map (G : SimpleGraph (Fin n)) (σ : Fin n ≃ Fin n)
    (S : Option (Finset (Fin n))) :
    OptimalCut (G.map σ.toEmbedding) (S.map (Finset.map σ.toEmbedding)) ↔ OptimalCut G S := by
  cases S with
  | none => exact iff_of_eq (congrArg (· = ⊤) (tau_map G σ))
  | some T =>
    change IsCut _ _ ∧ _ = _ ↔ IsCut _ _ ∧ _ = _
    rw [isCut_map, tau_map, comps_map, Finset.card_map]

/-- Relabelling keeps the edge sets. -/
theorem image_subset_edgeSet_map (G : SimpleGraph (Fin n)) (σ : Fin n ≃ Fin n)
    (F : Finset (Sym2 (Fin n))) :
    ((F.image (Sym2.map σ) : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) ⊆
      (G.map σ.toEmbedding).edgeSet ↔ (F : Set (Sym2 (Fin n))) ⊆ G.edgeSet := by
  have h2 : ∀ e : Sym2 (Fin n), Sym2.map σ e ∈ (G.map σ.toEmbedding).edgeSet ↔ e ∈ G.edgeSet := by
    intro e
    induction e with
    | _ a b => exact SimpleGraph.map_adj_apply (G := G) (f := σ.toEmbedding)
  constructor
  · intro h e he
    exact (h2 e).1 (h (Finset.mem_coe.2 (Finset.mem_image_of_mem _ he)))
  · intro h e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 he)
    exact (h2 e').2 (h he')

end ChordalToughnessUnderEdgeDeletions
