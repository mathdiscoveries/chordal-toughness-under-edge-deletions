/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChordalToughnessUnderEdgeDeletions.Bonus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Deleting the edges of `F`, the toughness from the scaled maxima, and the witness

When the vertex order is a perfect elimination order of `G` and `F ⊆ E(G)`, the branches over the
edges of `F` turn the best scaled objective over the cuts of `G - F` into best values of `G` under
forced memberships. If some point `(p, q)` of the grid has a nonnegative scaled maximum over the
cuts, the least ratio `p / q` of such a point is the toughness, and a cut reaching the maximum
there is optimal. Otherwise the toughness is infinite and there is no cut. -/
@[expose] public section
namespace ChordalToughnessUnderEdgeDeletions

open Classical

variable {n : ℕ}

/-! ## Components of a spanning subgraph -/

private theorem reach_lift {V : Type*} {K K' : SimpleGraph V}
    (h : ∀ u v, K.Adj u v → K'.Reachable u v) {u v : V} (huv : K.Reachable u v) :
    K'.Reachable u v := by
  obtain ⟨p⟩ := huv
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons ha _ ih => exact (h _ _ ha).trans ih

private theorem card_cc_le {V : Type*} [Finite V] {K K' : SimpleGraph V} (hle : K' ≤ K) :
    Nat.card K.ConnectedComponent ≤ Nat.card K'.ConnectedComponent :=
  Nat.card_le_card_of_surjective _ (SimpleGraph.ConnectedComponent.surjective_map_ofLE hle)

/-- Deleting edges whose ends stay connected keeps the number of components. -/
private theorem card_cc_eq {V : Type*} [Finite V] {K K' : SimpleGraph V} (hle : K' ≤ K)
    (h : ∀ u v, K.Adj u v → K'.Reachable u v) :
    Nat.card K'.ConnectedComponent = Nat.card K.ConnectedComponent := by
  refine Nat.card_eq_of_bijective _
    ⟨fun c d => ?_, SimpleGraph.ConnectedComponent.surjective_map_ofLE hle⟩
  refine SimpleGraph.ConnectedComponent.ind₂ (fun u v huv => ?_) c d
  exact SimpleGraph.ConnectedComponent.sound
    (reach_lift h (SimpleGraph.ConnectedComponent.exact huv))

private theorem reach_split {V : Type*} {K K' : SimpleGraph V} {x y : V}
    (hK : ∀ u v, K.Adj u v → K'.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)) {u v : V}
    (huv : K.Reachable u v) :
    K'.Reachable u v ∨ (K'.Reachable u x ∧ K'.Reachable y v) ∨
      (K'.Reachable u y ∧ K'.Reachable x v) := by
  obtain ⟨p⟩ := huv
  induction p with
  | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
  | cons ha _ ih =>
    rcases hK _ _ ha with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · have r := h.reachable
      rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (r.trans h1)
      · exact Or.inr (Or.inl ⟨r.trans h1, h2⟩)
      · exact Or.inr (Or.inr ⟨r.trans h1, h2⟩)
    · rw [h'] at ih
      rw [h]
      rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h1⟩)
      · exact Or.inl (h1.symm.trans h2)
      · exact Or.inl h2
    · rw [h'] at ih
      rw [h]
      rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h1⟩)
      · exact Or.inl h2
      · exact Or.inl (h1.symm.trans h2)

/-- Deleting one edge whose ends get disconnected gives one more component. -/
private theorem card_cc_succ {V : Type*} [Finite V] {K K' : SimpleGraph V} (hle : K' ≤ K)
    {x y : V} (hxy : K.Adj x y)
    (hK : ∀ u v, K.Adj u v → K'.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x))
    (hr : ¬ K'.Reachable x y) :
    Nat.card K'.ConnectedComponent = Nat.card K.ConnectedComponent + 1 := by
  rw [← Nat.card_congr (Equiv.optionSubtypeNe (K'.connectedComponentMk y)), Finite.card_option]
  congr 1
  refine Nat.card_eq_of_bijective
    (fun d => d.1.map (SimpleGraph.Hom.ofLE hle)) ⟨?_, fun c => ?_⟩
  · rintro ⟨d, hd⟩ ⟨e, he⟩ hde
    induction d using SimpleGraph.ConnectedComponent.ind with | h u =>
    induction e using SimpleGraph.ConnectedComponent.ind with | h v =>
    have huv : K.Reachable u v := SimpleGraph.ConnectedComponent.exact hde
    refine Subtype.ext ?_
    rcases reach_split hK huv with h | ⟨_, h⟩ | ⟨h, _⟩
    · exact SimpleGraph.ConnectedComponent.sound h
    · exact absurd (SimpleGraph.ConnectedComponent.sound h.symm) he
    · exact absurd (SimpleGraph.ConnectedComponent.sound h) hd
  · induction c using SimpleGraph.ConnectedComponent.ind with | h v =>
    by_cases hv : K'.Reachable v y
    · refine ⟨⟨K'.connectedComponentMk x, fun h =>
        hr (SimpleGraph.ConnectedComponent.exact h)⟩, ?_⟩
      exact SimpleGraph.ConnectedComponent.sound (hxy.reachable.trans (hv.symm.mono hle))
    · exact ⟨⟨K'.connectedComponentMk v, fun h =>
        hv (SimpleGraph.ConnectedComponent.exact h)⟩, rfl⟩

/-! ## Components outside a vertex set -/

private theorem del_adj' (H : SimpleGraph (Fin n)) (F : Finset (Sym2 (Fin n))) (u v : Fin n) :
    (del H F).Adj u v ↔ H.Adj u v ∧ s(u, v) ∉ F := by
  simp [del]

private theorem del_mono (H : SimpleGraph (Fin n)) {A F : Finset (Sym2 (Fin n))} (h : A ⊆ F) :
    del H F ≤ del H A := by
  intro u v huv
  rw [del_adj'] at huv ⊢
  exact ⟨huv.1, fun hA => huv.2 (h hA)⟩

private theorem del_le (H : SimpleGraph (Fin n)) (F : Finset (Sym2 (Fin n))) : del H F ≤ H :=
  fun _ _ h => ((del_adj' _ _ _ _).1 h).1

private theorem walk_out {K : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {a b : ({v | v ∉ S} : Set (Fin n))} (p : (K.induce {v | v ∉ S}).Walk a b) :
    ∃ q : K.Walk a.1 b.1, ∀ z ∈ q.support, z ∉ S := by
  induction p with
  | @nil a => exact ⟨.nil, fun z hz => by rw [List.mem_singleton.1 hz]; exact a.2⟩
  | @cons a _ _ h _ ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨.cons h q, fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact a.2
    · exact hq z hz

/-- Two vertices are connected outside `S` when a walk avoiding `S` joins them. -/
private theorem reach_iff (K : SimpleGraph (Fin n)) (S : Finset (Fin n)) {u v : Fin n}
    (hu : u ∉ S) (hv : v ∉ S) :
    (K.induce {v | v ∉ S}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ ↔
      ∃ p : K.Walk u v, ∀ z ∈ p.support, z ∉ S := by
  constructor
  · rintro ⟨p⟩
    exact walk_out p
  · rintro ⟨p, hp⟩
    exact ⟨p.induce {v | v ∉ S} hp⟩

private theorem comps_le {K K' : SimpleGraph (Fin n)} (h : K' ≤ K) (S : Finset (Fin n)) :
    comps K S ≤ comps K' S :=
  card_cc_le fun _ _ huv => h huv

private theorem comps_congr {K K' : SimpleGraph (Fin n)} (hle : K' ≤ K) (S : Finset (Fin n))
    (h : ∀ u v, u ∉ S → v ∉ S → K.Adj u v → ∃ p : K'.Walk u v, ∀ z ∈ p.support, z ∉ S) :
    comps K' S = comps K S :=
  card_cc_eq (fun _ _ huv => hle huv) fun u v huv =>
    (reach_iff K' S u.2 v.2).2 (h u.1 v.1 u.2 v.2 huv)

private theorem comps_succ {K : SimpleGraph (Fin n)} (S : Finset (Fin n)) {x y : Fin n}
    (hx : x ∉ S) (hy : y ∉ S) (hxy : K.Adj x y)
    (h : ¬ ∃ p : (del K {s(x, y)}).Walk x y, ∀ z ∈ p.support, z ∉ S) :
    comps (del K {s(x, y)}) S = comps K S + 1 := by
  refine card_cc_succ (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (fun _ _ huv => del_le _ _ huv) hxy
    (fun u v huv => ?_) fun hr => h ((reach_iff _ S hx hy).1 hr)
  by_cases he : s(u.1, v.1) = s(x, y)
  · right
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
    · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
  · exact Or.inl ((del_adj' _ _ _ _).2 ⟨huv, by simpa using he⟩)

private theorem comps_pos (K : SimpleGraph (Fin n)) {S : Finset (Fin n)} {v : Fin n}
    (hv : v ∉ S) : 1 ≤ comps K S :=
  Nat.card_pos_iff.2 ⟨⟨(K.induce {v | v ∉ S}).connectedComponentMk ⟨v, hv⟩⟩, inferInstance⟩

private theorem exists_notMem_of_comps_pos {K : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (h : 1 ≤ comps K S) : ∃ v, v ∉ S := by
  obtain ⟨⟨c⟩, _⟩ := Nat.card_pos_iff.1 h
  obtain ⟨v, _⟩ := Quot.exists_rep c
  exact ⟨v.1, v.2⟩

private theorem comps_le_n (K : SimpleGraph (Fin n)) (S : Finset (Fin n)) : comps K S ≤ n := by
  have h1 : comps K S ≤ Nat.card {v | v ∉ S} :=
    Nat.card_le_card_of_surjective _ fun c => Quot.exists_rep c
  have h2 : Nat.card {v | v ∉ S} ≤ Nat.card (Fin n) :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  rw [Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin] at h2
  exact h1.trans h2

/-! ## The local lemma -/

/-- Triangle lemma: in a graph with a perfect elimination order, every path of length at least two
with adjacent ends has an inner vertex adjacent to both ends. -/
private theorem exists_common {G : SimpleGraph (Fin n)} (hG : IsPEO G) (k : ℕ) :
    ∀ (l : List (Fin n)) (a b : Fin n), l.length ≤ k → l ≠ [] → (a :: (l ++ [b])).Nodup →
      (a :: (l ++ [b])).IsChain G.Adj → G.Adj a b → ∃ w ∈ l, G.Adj a w ∧ G.Adj w b := by
  induction k with
  | zero =>
    intro l a b hk hl
    exact absurd (List.length_eq_zero_iff.1 (Nat.le_zero.1 hk)) hl
  | succ k ih =>
    intro l a b hk hl hn hc hab
    obtain ⟨m, hm, hmin⟩ : ∃ m ∈ a :: (l ++ [b]), ∀ z ∈ a :: (l ++ [b]), m ≤ z := by
      have hne : (a :: (l ++ [b])).toFinset.Nonempty := ⟨a, by simp⟩
      exact ⟨_, List.mem_toFinset.1 (Finset.min'_mem _ hne),
        fun z hz => Finset.min'_le _ _ (List.mem_toFinset.2 hz)⟩
    have hlt : ∀ z ∈ a :: (l ++ [b]), z ≠ m → m < z :=
      fun z hz h => lt_of_le_of_ne (hmin z hz) h.symm
    have hm' : m = a ∨ m ∈ l ∨ m = b := by simpa using hm
    rcases hm' with rfl | hm' | rfl
    · obtain ⟨c, l', rfl⟩ := List.exists_cons_of_ne_nil hl
      have h1 : G.Adj m c := by
        rw [List.cons_append, List.isChain_cons_cons] at hc
        exact hc.1
      have h2 : c ≠ b := by grind
      exact ⟨c, by simp, h1, hG m c b (hlt c (by simp) h1.ne') (hlt b (by simp) hab.ne') h2
        h1 hab⟩
    · obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hm'
      obtain ⟨L1, a', h1⟩ : ∃ L1 a', a :: l1 = L1 ++ [a'] := by
        rcases List.eq_nil_or_concat (a :: l1) with h | ⟨L, c, h⟩
        · simp at h
        · exact ⟨L, c, by simpa using h⟩
      obtain ⟨b', L2, h2⟩ := List.exists_cons_of_ne_nil (l := l2 ++ [b]) (by simp)
      have e : a :: (l1 ++ m :: l2 ++ [b]) = L1 ++ a' :: m :: b' :: L2 := by
        have : a :: (l1 ++ m :: l2 ++ [b]) = (a :: l1) ++ m :: (l2 ++ [b]) := by simp
        rw [this, h1, h2]
        simp
      have e' : a :: (l1 ++ l2 ++ [b]) = L1 ++ a' :: b' :: L2 := by
        have : a :: (l1 ++ l2 ++ [b]) = (a :: l1) ++ (l2 ++ [b]) := by simp
        rw [this, h1, h2]
        simp
      rw [e] at hc hn hlt
      rw [List.isChain_append_cons_cons, List.isChain_cons_cons] at hc
      obtain ⟨c1, c2, c3, c4⟩ := hc
      have hne : a' ≠ b' := by grind
      have hab' : G.Adj a' b' :=
        hG m a' b' (hlt a' (by simp) c2.ne) (hlt b' (by simp) c3.ne') hne c2.symm c3
      by_cases h0 : l1 ++ l2 = []
      · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h0
        have ha : a = a' := by grind
        have hb : b = b' := by grind
        exact ⟨m, by simp, ha ▸ c2, hb ▸ c3⟩
      · obtain ⟨w, hw, h⟩ := ih (l1 ++ l2) a b (by simp at hk ⊢; omega) h0
          (by
            rw [e']
            exact hn.sublist (((List.sublist_cons_self _ _).cons_cons a').append_left L1))
          (by
            rw [e', List.isChain_append_cons_cons]
            exact ⟨c1, hab', c4⟩) hab
        exact ⟨w, by simp at hw ⊢; tauto, h⟩
    · obtain ⟨l', c, rfl⟩ : ∃ l' c, l = l' ++ [c] := by
        rcases List.eq_nil_or_concat l with h | ⟨L, c, h⟩
        · exact absurd h hl
        · exact ⟨L, c, by simpa using h⟩
      have e : a :: (l' ++ [c] ++ [m]) = (a :: l') ++ c :: m :: [] := by simp
      have h1 : G.Adj c m := by
        rw [e, List.isChain_append_cons_cons] at hc
        exact hc.2.1
      have h2 : a ≠ c := by grind
      exact ⟨c, by simp, hG m a c (hlt a (by simp) hab.ne) (hlt c (by simp) h1.ne) h2
        hab.symm h1.symm, h1⟩

private theorem support_shape {K : SimpleGraph (Fin n)} {u v : Fin n} (p : K.Walk u v)
    (h : 0 < p.length) : ∃ l, p.support = u :: (l ++ [v]) := by
  cases p with
  | nil => simp at h
  | cons h q => exact ⟨q.support.dropLast, by simp⟩

/-- Key lemma: if every common neighbour outside `S` of the ends of an edge of `B` lies outside
`T`, then adjacent vertices outside `T` that are connected in `G - B` outside `S` are connected in
`G - B` outside `T`. -/
private theorem walk_local {G : SimpleGraph (Fin n)} (hG : IsPEO G) {B : Finset (Sym2 (Fin n))}
    {S T : Finset (Fin n)}
    (hB : ∀ u v w, s(u, v) ∈ B → w ∉ S → G.Adj u w → G.Adj v w → w ∉ T) (k : ℕ) :
    ∀ x y, x ∉ T → y ∉ T → G.Adj x y → ∀ p : (del G B).Walk x y, p.length ≤ k →
      (∀ z ∈ p.support, z ∉ S) → ∃ q : (del G B).Walk x y, ∀ z ∈ q.support, z ∉ T := by
  induction k with
  | zero =>
    intro x y _ _ hxy p hp
    exact absurd (SimpleGraph.Walk.eq_of_length_eq_zero (Nat.le_zero.1 hp)) hxy.ne
  | succ k ih =>
    intro x y hx hy hxy p hpk hpS
    by_cases he : s(x, y) ∈ B
    · have hrp := p.bypass_isPath
      have hrk := p.length_bypass_le_length.trans hpk
      have hrS : ∀ z ∈ p.bypass.support, z ∉ S :=
        fun z hz => hpS z (p.support_bypass_subset_support hz)
      generalize p.bypass = r at hrp hrk hrS
      have h0 : r.length ≠ 0 := fun h => hxy.ne (SimpleGraph.Walk.eq_of_length_eq_zero h)
      have h1 : r.length ≠ 1 := fun h =>
        ((del_adj' _ _ _ _).1 (SimpleGraph.Walk.adj_of_length_eq_one h)).2 he
      obtain ⟨l, hl⟩ := support_shape r (Nat.pos_of_ne_zero h0)
      have hlen := r.length_support
      rw [hl] at hlen
      simp only [List.length_cons, List.length_append, List.length_nil] at hlen
      have hn := hrp.support_nodup
      have hc : r.support.IsChain G.Adj := r.isChain_adj_support.imp fun _ _ h => del_le _ _ h
      rw [hl] at hn hc
      obtain ⟨w, hw, hxw, hwy⟩ := exists_common hG l.length l x y le_rfl
        (by rintro rfl; simp at hlen; omega) hn hc hxy
      have hwr : w ∈ r.support := by rw [hl]; simp [hw]
      have hwT : w ∉ T := hB x y w he (hrS w hwr) hxw hwy.symm
      have l1 := SimpleGraph.Walk.length_takeUntil_lt_length hwr hwy.ne
      have l2 := SimpleGraph.Walk.length_dropUntil_lt_length hwr hxw.ne'
      obtain ⟨q1, hq1⟩ := ih x w hx hwT hxw (r.takeUntil w hwr) (by omega)
        fun z hz => hrS z (r.support_takeUntil_subset_support hwr hz)
      obtain ⟨q2, hq2⟩ := ih w y hwT hy hwy (r.dropUntil w hwr) (by omega)
        fun z hz => hrS z (r.support_dropUntil_subset_support hwr hz)
      refine ⟨q1.append q2, fun z hz => ?_⟩
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).1 hz with h | h
      · exact hq1 z h
      · exact hq2 z h
    · refine ⟨.cons ((del_adj' _ _ _ _).2 ⟨hxy, he⟩) .nil, fun z hz => ?_⟩
      have : z = x ∨ z = y := by simpa using hz
      rcases this with rfl | rfl <;> assumption

/-- Local lemma: deleting `A` creates as many new components outside `S` as outside `T`. -/
private theorem comps_local {G : SimpleGraph (Fin n)} (hG : IsPEO G) {S T : Finset (Fin n)}
    (hST : S ⊆ T) (A : Finset (Sym2 (Fin n))) :
    (∀ e ∈ A, e ∈ G.edgeSet) → (∀ e ∈ A, ∀ v ∈ e, v ∉ T) →
    (∀ u v w, s(u, v) ∈ A → w ∉ S → G.Adj u w → G.Adj v w → w ∉ T) →
    comps (del G A) S + comps G T = comps G S + comps (del G A) T := by
  induction A using Finset.induction_on with
  | empty =>
    intro _ _ _
    have : del G ∅ = G := by simp [del]
    rw [this]
  | insert e A he ih =>
    intro h1 h2 h3
    have ih' := ih (fun e h => h1 e (Finset.mem_insert_of_mem h))
      (fun e h => h2 e (Finset.mem_insert_of_mem h))
      fun u v w h => h3 u v w (Finset.mem_insert_of_mem h)
    induction e using Sym2.ind with | h x y =>
    have hxy : G.Adj x y := h1 _ (Finset.mem_insert_self _ _)
    have hx : x ∉ T := h2 _ (Finset.mem_insert_self _ _) x (by simp)
    have hy : y ∉ T := h2 _ (Finset.mem_insert_self _ _) y (by simp)
    have hxy' : (del G A).Adj x y := (del_adj' _ _ _ _).2 ⟨hxy, he⟩
    have hd : del G (insert s(x, y) A) = del (del G A) {s(x, y)} := by
      ext u v
      simp only [del_adj', Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hiff : (∃ p : (del G (insert s(x, y) A)).Walk x y, ∀ z ∈ p.support, z ∉ S) →
        ∃ p : (del G (insert s(x, y) A)).Walk x y, ∀ z ∈ p.support, z ∉ T :=
      fun ⟨p, hp⟩ => walk_local hG h3 p.length x y hx hy hxy p le_rfl hp
    rw [hd] at hiff ⊢
    have hrep : ∀ U : Finset (Fin n),
        (∃ p : (del (del G A) {s(x, y)}).Walk x y, ∀ z ∈ p.support, z ∉ U) →
        comps (del (del G A) {s(x, y)}) U = comps (del G A) U := by
      rintro U ⟨p, hp⟩
      refine comps_congr (del_le _ _) U fun u v _ _ huv => ?_
      by_cases h : s(u, v) = s(x, y)
      · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨p, hp⟩
        · exact ⟨p.reverse, by simpa using hp⟩
      · refine ⟨.cons ((del_adj' _ _ _ _).2 ⟨huv, by simpa using h⟩) .nil, fun z hz => ?_⟩
        have : z = u ∨ z = v := by simpa using hz
        rcases this with rfl | rfl <;> assumption
    by_cases hT : ∃ p : (del (del G A) {s(x, y)}).Walk x y, ∀ z ∈ p.support, z ∉ T
    · have hS : ∃ p : (del (del G A) {s(x, y)}).Walk x y, ∀ z ∈ p.support, z ∉ S := by
        obtain ⟨p, hp⟩ := hT
        exact ⟨p, fun z hz h => hp z hz (hST h)⟩
      rw [hrep S hS, hrep T hT]
      exact ih'
    · rw [comps_succ S (fun h => hx (hST h)) (fun h => hy (hST h)) hxy' (fun h => hT (hiff h)),
        comps_succ T hx hy hxy' hT]
      omega

private theorem mem_ends {D : Finset (Sym2 (Fin n))} {v : Fin n} :
    v ∈ ends D ↔ ∃ e ∈ D, v ∈ e := by
  simp [ends]

/-- Deleting `A` outside `S` creates `phi G D A` new components. -/
private theorem comps_del_eq {G : SimpleGraph (Fin n)} (hG : IsPEO G)
    {D A : Finset (Sym2 (Fin n))} {S : Finset (Fin n)} (hAD : A ⊆ D)
    (hD : ∀ e ∈ D, e ∈ G.edgeSet) (hS : ∀ v ∈ ends D, v ∉ S)
    (hA : ∀ e ∈ A, wset G D e ⊆ S) : comps (del G A) S = comps G S + phi G D A := by
  have h := comps_local hG (S := S) (T := (ends D)ᶜ)
    (fun v hv => Finset.mem_compl.2 fun h => hS v h hv) A (fun e he => hD e (hAD he))
    (fun e he v hv => by
      rw [Finset.mem_compl, not_not]
      exact mem_ends.2 ⟨e, hAD he, hv⟩)
    (fun u v w he hw huw hvw => by
      rw [Finset.mem_compl, not_not]
      have h1 : w ∉ wset G D s(u, v) := fun h => hw (hA _ he h)
      simp only [wset, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff,
        forall_eq_or_imp, forall_eq, huw, hvw, not_and_or, not_not] at h1
      rcases h1 with h1 | h1
      · exact mem_ends.2 ⟨_, h1, by simp⟩
      · exact mem_ends.2 ⟨_, h1, by simp⟩)
  have h2 := comps_le (del_le G A) (ends D)ᶜ
  unfold phi
  omega

/-! ## The branches -/

private theorem le_opt (H : SimpleGraph (Fin n)) (p q : ℕ) {P N S : Finset (Fin n)}
    (h1 : P ⊆ S) (h2 : Disjoint S N) : ((obj H p q S : ℤ) : WithBot ℤ) ≤ opt H p q P N :=
  Finset.le_sup (f := fun S => ((obj H p q S : ℤ) : WithBot ℤ))
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩)

private theorem le_optCut {H : SimpleGraph (Fin n)} (p q : ℕ) {S : Finset (Fin n)}
    (h : IsCut H S) : ((obj H p q S : ℤ) : WithBot ℤ) ≤ optCut H p q :=
  Finset.le_sup (f := fun S => ((obj H p q S : ℤ) : WithBot ℤ))
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

/-- A set allowed by a branch is a cut of `G - F` whose objective is at least its branch
objective. -/
theorem branch_cut {G : SimpleGraph (Fin n)} (hG : IsPEO G) {F : Finset (Sym2 (Fin n))}
    (hF : (F : Set (Sym2 (Fin n))) ⊆ G.edgeSet)
    {b : Finset (Sym2 (Fin n)) × Finset (Sym2 (Fin n)) × Option (Fin n × Fin n)}
    (hb : b ∈ branches G F) {S : Finset (Fin n)} (h1 : forcedIn G b.1 b.2.1 b.2.2 ⊆ S)
    (h2 : Disjoint S (forcedOut b.1 b.2.2)) (p q : ℕ) :
    IsCut (del G F) S ∧ obj G p q S + p * phi G b.1 b.2.1 ≤ obj (del G F) p q S := by
  obtain ⟨D, A, pr⟩ := b
  obtain ⟨hAD, hDF, hpr⟩ := (Finset.mem_filter.1 hb).2
  dsimp only at h1 h2 hAD hDF hpr ⊢
  have hS : ∀ v ∈ ends D, v ∉ S := fun v hv hvS =>
    Finset.disjoint_left.1 h2 hvS (Finset.mem_union_left _ hv)
  have hA : ∀ e ∈ A, wset G D e ⊆ S := fun e he v hv =>
    h1 (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨e, he, hv⟩))
  have h3 := comps_del_eq hG hAD (fun e he => hF (hDF he)) hS hA
  have h4 := comps_le (del_mono G (hAD.trans hDF)) S
  have h5 : comps G S + phi G D A ≤ comps (del G F) S := by omega
  refine ⟨?_, ?_⟩
  · unfold IsCut
    cases pr with
    | none =>
      have hphi : 1 ≤ phi G D A := hpr
      have h6 : 1 ≤ comps (del G A) (ends D)ᶜ := by
        unfold phi at hphi
        omega
      obtain ⟨v, hv⟩ := exists_notMem_of_comps_pos h6
      rw [Finset.mem_compl, not_not] at hv
      have := comps_pos G (hS v hv)
      omega
    | some xy =>
      obtain ⟨x, y⟩ := xy
      have hlt : x < y := hpr.2
      have hin : up G x ∪ up G y ⊆ S := fun v hv => h1 (Finset.mem_union_right _ hv)
      have hout : ∀ v ∈ ({x, y} : Finset (Fin n)), v ∉ S := fun v hv hvS =>
        Finset.disjoint_left.1 h2 hvS (Finset.mem_union_right _ hv)
      have h6 : 1 < comps G S := by
        rw [comps_eq_card_counted hG S]
        refine Finset.one_lt_card.2 ⟨x, ?_, y, ?_, hlt.ne⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hout x (by simp),
            Finset.subset_union_left.trans hin⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hout y (by simp),
            Finset.subset_union_right.trans hin⟩
      omega
  · have h6 : (p : ℤ) * (comps G S + phi G D A : ℕ) ≤ p * (comps (del G F) S : ℕ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast h5) (Int.natCast_nonneg p)
    unfold obj
    push_cast at h6
    linarith

/-- The best scaled objective over the cuts of `G - F` is the best branch value. -/
theorem optCut_del {G : SimpleGraph (Fin n)} (hG : IsPEO G) {F : Finset (Sym2 (Fin n))}
    (hF : (F : Set (Sym2 (Fin n))) ⊆ G.edgeSet) (p q : ℕ) :
    optCut (del G F) p q = (branches G F).sup (branchVal G p q) := by
  refine le_antisymm (Finset.sup_le fun S hS => ?_) (Finset.sup_le fun b hb => ?_)
  · have hcut : 2 ≤ comps (del G F) S := (Finset.mem_filter.1 hS).2
    obtain ⟨D, hD⟩ : ∃ D, D = F.filter fun e => ∀ v ∈ e, v ∉ S := ⟨_, rfl⟩
    obtain ⟨A, hA⟩ : ∃ A, A = D.filter fun e => wset G D e ⊆ S := ⟨_, rfl⟩
    have hDF : D ⊆ F := hD ▸ Finset.filter_subset _ _
    have hAD : A ⊆ D := hA ▸ Finset.filter_subset _ _
    have hmD : ∀ u v, u ∉ S → v ∉ S → s(u, v) ∈ F → s(u, v) ∈ D := by
      intro u v hu hv h
      rw [hD]
      refine Finset.mem_filter.2 ⟨h, fun z hz => ?_⟩
      rcases Sym2.mem_iff.1 hz with rfl | rfl <;> assumption
    have hends : ∀ v ∈ ends D, v ∉ S := by
      intro v hv
      obtain ⟨e, he, hve⟩ := mem_ends.1 hv
      rw [hD] at he
      exact (Finset.mem_filter.1 he).2 v hve
    have hAS : ∀ e ∈ A, wset G D e ⊆ S := by
      intro e he
      rw [hA] at he
      exact (Finset.mem_filter.1 he).2
    have k1 : comps (del G F) S = comps (del G D) S := by
      refine comps_congr (del_mono G hDF) S fun u v hu hv huv => ?_
      rw [del_adj'] at huv
      refine ⟨.cons ((del_adj' _ _ _ _).2 ⟨huv.1, fun h => huv.2 (hmD u v hu hv h)⟩) .nil,
        fun z hz => ?_⟩
      have : z = u ∨ z = v := by simpa using hz
      rcases this with rfl | rfl <;> assumption
    have k2 : comps (del G D) S = comps (del G A) S := by
      refine comps_congr (del_mono G hAD) S fun u v hu hv huv => ?_
      rw [del_adj'] at huv
      by_cases h : s(u, v) ∈ D
      · have h1 : ¬ wset G D s(u, v) ⊆ S := fun h1 =>
          huv.2 (by rw [hA]; exact Finset.mem_filter.2 ⟨h, h1⟩)
        obtain ⟨w, hw, hwS⟩ := Finset.not_subset.1 h1
        have hw' := (Finset.mem_filter.1 hw).2
        have hu' := hw' u (by simp)
        have hv' := hw' v (by simp)
        refine ⟨.cons ((del_adj' _ _ _ _).2 hu')
          (.cons ((del_adj' _ _ _ _).2 hv').symm .nil), fun z hz => ?_⟩
        have : z = u ∨ z = w ∨ z = v := by simpa using hz
        rcases this with rfl | rfl | rfl <;> assumption
      · refine ⟨.cons ((del_adj' _ _ _ _).2 ⟨huv.1, h⟩) .nil, fun z hz => ?_⟩
        have : z = u ∨ z = v := by simpa using hz
        rcases this with rfl | rfl <;> assumption
    have k3 := comps_del_eq hG hAD (fun e he => hF (hDF he)) hends hAS
    have key : comps (del G F) S = comps G S + phi G D A := by omega
    have val : ∀ pr, ValidBranch G F D A pr → forcedIn G D A pr ⊆ S →
        Disjoint S (forcedOut D pr) →
        ((obj (del G F) p q S : ℤ) : WithBot ℤ) ≤ (branches G F).sup (branchVal G p q) := by
      intro pr hv h1 h2
      have hb : (D, A, pr) ∈ branches G F := by
        refine Finset.mem_filter.2 ⟨?_, hv⟩
        simp only [Finset.mem_product, Finset.mem_powerset, Finset.mem_univ, and_true]
        exact ⟨hDF, hAD.trans hDF⟩
      refine le_trans ?_ (Finset.le_sup hb)
      have h4 : obj (del G F) p q S = obj G p q S + (p : ℤ) * phi G D A := by
        unfold obj
        rw [key]
        push_cast
        ring
      rw [h4, WithBot.coe_add]
      exact add_le_add (le_opt G p q h1 h2) le_rfl
    have hin : A.biUnion (wset G D) ⊆ S := Finset.biUnion_subset.2 hAS
    have hout : Disjoint S (ends D) :=
      Finset.disjoint_left.2 fun v hv h => hends v h hv
    by_cases hphi : 1 ≤ phi G D A
    · refine val none ⟨hAD, hDF, hphi⟩ ?_ ?_
      · simpa [forcedIn] using hin
      · simpa [forcedOut] using hout
    · have h2 : 1 < comps G S := by omega
      rw [comps_eq_card_counted hG S] at h2
      obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x, (x ∉ S ∧ up G x ⊆ S) ∧ ∃ y, (y ∉ S ∧ up G y ⊆ S) ∧
          x < y := by
        obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.1 h2
        have hx' := (Finset.mem_filter.1 hx).2
        have hy' := (Finset.mem_filter.1 hy).2
        rcases lt_or_gt_of_ne hne with h | h
        · exact ⟨x, hx', y, hy', h⟩
        · exact ⟨y, hy', x, hx', h⟩
      refine val (some (x, y)) ⟨hAD, hDF, by omega, hxy⟩ ?_ ?_
      · exact Finset.union_subset hin (Finset.union_subset hx.2 hy.2)
      · refine Finset.disjoint_union_right.2 ⟨hout, Finset.disjoint_left.2 fun v hv h => ?_⟩
        have : v = x ∨ v = y := by simpa using h
        rcases this with rfl | rfl
        · exact hx.1 hv
        · exact hy.1 hv
  · unfold branchVal
    rcases Finset.eq_empty_or_nonempty (Finset.univ.filter fun S : Finset (Fin n) =>
      forcedIn G b.1 b.2.1 b.2.2 ⊆ S ∧ Disjoint S (forcedOut b.1 b.2.2)) with h | h
    · unfold opt
      rw [h, Finset.sup_empty, WithBot.bot_add]
      exact bot_le
    · obtain ⟨S, hS, h'⟩ := Finset.exists_mem_eq_sup _ h
        fun S => ((obj G p q S : ℤ) : WithBot ℤ)
      have hS' := (Finset.mem_filter.1 hS).2
      obtain ⟨hc, ho⟩ := branch_cut hG hF hb hS'.1 hS'.2 p q
      unfold opt
      rw [h', ← WithBot.coe_add]
      exact (WithBot.coe_le_coe.2 ho).trans (le_optCut p q hc)

/-! ## Toughness and scattering number -/

private theorem tau_le_of_isCut {H : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hS : IsCut H S) : tau H ≤ ((S.card / comps H S : ℚ) : WithTop ℚ) :=
  Finset.inf_le (f := fun S : Finset (Fin n) => ((S.card / comps H S : ℚ) : WithTop ℚ))
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS⟩)

private theorem ratio_le {H : SimpleGraph (Fin n)} {p q : ℕ} (hq : 0 < q) {S : Finset (Fin n)}
    (hS : IsCut H S) (h : (q : ℤ) * S.card ≤ p * comps H S) :
    (S.card / comps H S : ℚ) ≤ (p : ℚ) / q := by
  have hc : 0 < comps H S := lt_of_lt_of_le two_pos hS
  rw [div_le_div_iff₀ (by exact_mod_cast hc) (by exact_mod_cast hq), mul_comm (S.card : ℚ)]
  exact_mod_cast h

/-- The toughness is the least ratio of the grid with a nonnegative scaled maximum. -/
theorem tau_eq_grid (H : SimpleGraph (Fin n)) :
    tau H = ((grid n).filter fun pq => (0 : WithBot ℤ) ≤ optCut H pq.1 pq.2).inf
      fun pq => (((pq.1 : ℚ) / pq.2 : ℚ) : WithTop ℚ) := by
  refine le_antisymm (Finset.le_inf fun pq hpq => ?_) (Finset.le_inf fun S hS => ?_)
  · obtain ⟨hg, h0⟩ := Finset.mem_filter.1 hpq
    have hq : 0 < pq.2 := (Finset.mem_Icc.1 (Finset.mem_product.1 hg).2).1
    obtain ⟨S, hS, h⟩ := (Finset.le_sup_iff (WithBot.bot_lt_coe (0 : ℤ))).1 h0
    have hS' := (Finset.mem_filter.1 hS).2
    have h' : (0 : ℤ) ≤ obj H pq.1 pq.2 S := WithBot.coe_le_coe.1 h
    unfold obj at h'
    exact (tau_le_of_isCut hS').trans
      (WithTop.coe_le_coe.2 (ratio_le hq hS' (by linarith)))
  · have hS' := (Finset.mem_filter.1 hS).2
    have h2 : 2 ≤ comps H S := hS'
    have h1 := S.card_le_univ
    rw [Fintype.card_fin] at h1
    refine Finset.inf_le (f := fun pq : ℕ × ℕ => (((pq.1 : ℚ) / pq.2 : ℚ) : WithTop ℚ))
      (b := (S.card, comps H S)) (Finset.mem_filter.2 ⟨?_, ?_⟩)
    · exact Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le h1),
        Finset.mem_Icc.2 ⟨by omega, comps_le_n H S⟩⟩
    · have h3 : obj H S.card (comps H S) S = 0 := by
        unfold obj
        ring
      have h4 := le_optCut S.card (comps H S) hS'
      rw [h3] at h4
      exact h4

/-- The scattering number is the scaled maximum at `p = q = 1`. -/
theorem sc_eq_optCut (H : SimpleGraph (Fin n)) : sc H = optCut H 1 1 := by
  unfold sc optCut obj
  refine Finset.sup_congr rfl fun S _ => ?_
  simp

/-- A cut of ratio at most `p / q = τ(H)` is an optimal cut. -/
theorem optimalCut_of {H : SimpleGraph (Fin n)} {p q : ℕ} (hq : 0 < q) {S : Finset (Fin n)}
    (hS : IsCut H S) (h : (q : ℤ) * S.card ≤ p * comps H S)
    (ht : tau H = (((p : ℚ) / q : ℚ) : WithTop ℚ)) : OptimalCut H (some S) := by
  refine ⟨hS, le_antisymm (tau_le_of_isCut hS) ?_⟩
  rw [ht]
  exact WithTop.coe_le_coe.2 (ratio_le hq hS h)

/-- Self-reduction: every vertex goes either into `S` or out of it. -/
theorem opt_insert (H : SimpleGraph (Fin n)) (p q : ℕ) {P N : Finset (Fin n)} {x : Fin n} :
    opt H p q P N = max (opt H p q (insert x P) N) (opt H p q P (insert x N)) := by
  unfold opt
  rw [← Finset.sup_union]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.insert_subset_iff, Finset.disjoint_insert_right]
  tauto

/-- When every vertex is forced, the best objective is the objective of `P`. -/
theorem opt_full (H : SimpleGraph (Fin n)) (p q : ℕ) {P N : Finset (Fin n)} (h : Disjoint P N)
    (hu : ∀ x, x ∈ P ∨ x ∈ N) : opt H p q P N = obj H p q P := by
  have e : (Finset.univ.filter fun S => P ⊆ S ∧ Disjoint S N) = {P} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      refine Finset.Subset.antisymm (fun x hx => ?_) h1
      exact (hu x).resolve_right (Finset.disjoint_left.1 h2 hx)
    · rintro rfl
      exact ⟨Finset.Subset.refl _, h⟩
  unfold opt
  rw [e, Finset.sup_singleton]

/-- Deleting edges does not raise the toughness. -/
theorem tau_del_le (G : SimpleGraph (Fin n)) (F : Finset (Sym2 (Fin n))) :
    tau (del G F) ≤ tau G := by
  refine Finset.le_inf fun S hS => ?_
  have hS' : 2 ≤ comps G S := (Finset.mem_filter.1 hS).2
  have h := comps_le (del_le G F) S
  refine (tau_le_of_isCut (S := S) (hS'.trans h)).trans (WithTop.coe_le_coe.2 ?_)
  have h0 : (0 : ℚ) < comps G S := by exact_mod_cast lt_of_lt_of_le two_pos hS'
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) h0 (by exact_mod_cast h)

end ChordalToughnessUnderEdgeDeletions
