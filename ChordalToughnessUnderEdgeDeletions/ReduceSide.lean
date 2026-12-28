/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChordalToughnessUnderEdgeDeletions.Gadget
public import ChordalToughnessUnderEdgeDeletions.Codec

/-! # The side of vertex `0` and the tables of the reduction

A search in `n` rounds finds the vertices joined to vertex `0` by even walks of length at most `n`
and those joined to it by odd walks of length at most `n`. For a connected bipartite graph the
even ones form a side of the bipartition. The tables of `G(B)` and `E(X)` are written from the
table of `B` and the bits of `X`. -/
@[expose] public section
namespace ChordalToughnessUnderEdgeDeletions

namespace Reduce

variable {n : ℕ}

/-! ## The algorithm on tables -/

/-- Entry `(i, j)` of a table of bits, `false` outside the table. -/
def bit2 (t : List (List Bool)) (i j : ℕ) : Bool := (t.getD i []).getD j false

/-- The `n × n` table with entries `f i j`. -/
def tab (n : ℕ) (f : ℕ → ℕ → Bool) : List (List Bool) :=
  (List.range n).map fun i => (List.range n).map fun j => f i j

/-- The vertices of `a`, and the vertices with a neighbour in `b`. -/
def spreadTo (n : ℕ) (t : List (List Bool)) (a b : List Bool) : List Bool :=
  (List.range n).map fun v =>
    a.getD v false || (List.range n).any fun u => b.getD u false && bit2 t v u

/-- One round of the search: the even list grows by the neighbours of the odd list, and
conversely. -/
def round (n : ℕ) (t : List (List Bool)) (s : List Bool × List Bool) : List Bool × List Bool :=
  (spreadTo n t s.1 s.2, spreadTo n t s.2 s.1)

/-- The start of the search: vertex `0` is joined to itself by the empty walk. -/
def start (n : ℕ) : List Bool × List Bool :=
  ((List.range n).map fun v => decide (v = 0), (List.range n).map fun _ => false)

/-- The search on a decoded graph: `n` rounds. -/
def search (d : Unary × List (List Bool)) : List Bool × List Bool :=
  (round d.1.val d.2)^[d.1.val] (start d.1.val)

/-- Every vertex was found. -/
def reached (n : ℕ) (s : List Bool × List Bool) : Bool :=
  (List.range n).all fun v => s.1.getD v false || s.2.getD v false

/-- Entry `(i, j)` of the table of `E(X)`, from the bits `m` of `X`. -/
def clq (m : List Bool) (i j : ℕ) : Bool :=
  m.getD i false && (m.getD j false && !decide (i = j))

/-- The table of `G(B)`, from the table of `B` and the bits of `X`. -/
def gadgetRows (n : ℕ) (t : List (List Bool)) (m : List Bool) : List (List Bool) :=
  tab n fun i j => bit2 t i j || clq m i j

/-- The table of `E(X)`, from the bits of `X`. -/
def cliqueRows (n : ℕ) (m : List Bool) : List (List Bool) := tab n (clq m)

/-! ## The sets found by the search -/

open Classical in
/-- The vertices joined to vertex `0` by even walks of length at most `k`, and those joined to it by
odd walks of length at most `k`, as found in `k` rounds. -/
noncomputable def par (G : SimpleGraph (Fin n)) : ℕ → Finset (Fin n) × Finset (Fin n)
  | 0 => (Finset.univ.filter fun v => v.val = 0, ∅)
  | k + 1 => ((par G k).1 ∪ Finset.univ.filter fun v => ∃ u ∈ (par G k).2, G.Adj v u,
      (par G k).2 ∪ Finset.univ.filter fun v => ∃ u ∈ (par G k).1, G.Adj v u)

/-- The side of vertex `0`. -/
noncomputable def side (G : SimpleGraph (Fin n)) : Finset (Fin n) := (par G n).1

/-! ### Lists indexed by `Fin n` -/

private theorem getD_fin {β : Type*} (g : Fin n → β) (d : β) {i : ℕ} (h : i < n) :
    ((List.finRange n).map g).getD i d = g ⟨i, h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

private theorem map_range {β : Type*} {f : ℕ → β} {g : Fin n → β}
    (h : ∀ i (hi : i < n), f i = g ⟨i, hi⟩) :
    (List.range n).map f = (List.finRange n).map g := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < n := by simpa using h1
  simpa using h i hi

private theorem getD_mask (S : Finset (Fin n)) {i : ℕ} (h : i < n) :
    (mask S).getD i false = decide ((⟨i, h⟩ : Fin n) ∈ S) := by
  unfold mask
  rw [getD_fin _ _ h]

open Classical in
private theorem bit2_adj (G : SimpleGraph (Fin n)) {i j : ℕ} (hi : i < n) (hj : j < n) :
    bit2 (adjTable G) i j = true ↔ G.Adj ⟨i, hi⟩ ⟨j, hj⟩ := by
  unfold bit2 adjTable
  rw [getD_fin _ _ hi, getD_fin _ _ hj, decide_eq_true_iff]

private theorem spreadTo_mask (G : SimpleGraph (Fin n)) (A B C : Finset (Fin n))
    (hC : ∀ v, v ∈ C ↔ v ∈ A ∨ ∃ u ∈ B, G.Adj v u) :
    spreadTo n (adjTable G) (mask A) (mask B) = mask C := by
  unfold spreadTo
  conv_rhs => unfold mask
  refine map_range fun i hi => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_iff, hC, Bool.or_eq_true, getD_mask A hi,
    decide_eq_true_iff, List.any_eq_true]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨u, hu, h⟩
    have hu : u < n := List.mem_range.1 hu
    rw [Bool.and_eq_true, getD_mask B hu, decide_eq_true_iff, bit2_adj G hi hu] at h
    exact ⟨⟨u, hu⟩, h⟩
  · rintro ⟨u, h⟩
    refine ⟨u.val, List.mem_range.2 u.isLt, ?_⟩
    rw [Bool.and_eq_true, getD_mask B u.isLt, decide_eq_true_iff, bit2_adj G hi u.isLt]
    exact h

private theorem iterate_round (G : SimpleGraph (Fin n)) (k : ℕ) :
    (round n (adjTable G))^[k] (start n) = (mask (par G k).1, mask (par G k).2) := by
  induction k with
  | zero =>
    refine Prod.ext ?_ ?_
    · exact map_range fun i hi => by simp [par]
    · exact map_range fun i hi => by simp [par]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    refine Prod.ext ?_ ?_
    · exact spreadTo_mask G _ _ _ fun v => by simp [par]
    · exact spreadTo_mask G _ _ _ fun v => by simp [par]

theorem search_eq (G : SimpleGraph (Fin n)) :
    search (Unary.mk n, adjTable G) = (mask (side G), mask (par G n).2) :=
  iterate_round G n

private theorem clq_mask (X : Finset (Fin n)) {i j : ℕ} (hi : i < n) (hj : j < n) :
    clq (mask X) i j = true ↔ (⟨i, hi⟩ : Fin n) ∈ X ∧ (⟨j, hj⟩ : Fin n) ∈ X ∧ i ≠ j := by
  unfold clq
  rw [getD_mask X hi, getD_mask X hj]
  simp

open Classical in
theorem gadgetRows_eq (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) :
    gadgetRows n (adjTable G) (mask X) = adjTable (gadget G X) := by
  unfold gadgetRows tab
  conv_rhs => unfold adjTable
  refine map_range fun i hi => map_range fun j hj => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.or_eq_true, bit2_adj G hi hj, clq_mask X hi hj,
    gadget, SimpleGraph.fromRel_adj]
  constructor
  · rintro (h | ⟨h1, h2, h3⟩)
    · exact ⟨h.ne, .inl (.inl h)⟩
    · exact ⟨fun h => h3 (congrArg Fin.val h), .inl (.inr ⟨h1, h2⟩)⟩
  · rintro ⟨h, (h1 | h1) | h1 | h1⟩
    · exact .inl h1
    · exact .inr ⟨h1.1, h1.2, fun e => h (Fin.ext e)⟩
    · exact .inl h1.symm
    · exact .inr ⟨h1.2, h1.1, fun e => h (Fin.ext e)⟩

theorem cliqueRows_eq (X : Finset (Fin n)) :
    cliqueRows n (mask X) = pairTable (cliqueEdges X) := by
  unfold cliqueRows tab
  conv_rhs => unfold pairTable
  refine map_range fun i hi => map_range fun j hj => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_iff, clq_mask X hi hj]
  simp [cliqueEdges]
  tauto

/-! ### The search is correct -/

private theorem par_zero (G : SimpleGraph (Fin n)) {v : Fin n} (h : v.val = 0) (k : ℕ) :
    v ∈ (par G k).1 := by
  induction k with
  | zero => simp [par, h]
  | succ k ih => simp [par, ih]

private theorem par_sound (G : SimpleGraph (Fin n)) (k : ℕ) : ∀ v,
    (v ∈ (par G k).1 → ∃ w : Fin n, w.val = 0 ∧ ∃ p : G.Walk v w, Even p.length) ∧
    (v ∈ (par G k).2 → ∃ w : Fin n, w.val = 0 ∧ ∃ p : G.Walk v w, Odd p.length) := by
  induction k with
  | zero =>
    intro v
    refine ⟨fun h => ⟨v, by simpa [par] using h, .nil, by simp⟩, fun h => ?_⟩
    simp [par] at h
  | succ k ih =>
    intro v
    simp only [par, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | ⟨u, hu, h⟩)
      · exact (ih v).1 h
      · obtain ⟨w, hw, p, hp⟩ := (ih u).2 hu
        exact ⟨w, hw, .cons h p, by simpa using hp.add_one⟩
    · rintro (h | ⟨u, hu, h⟩)
      · exact (ih v).2 h
      · obtain ⟨w, hw, p, hp⟩ := (ih u).1 hu
        exact ⟨w, hw, .cons h p, by simpa using hp.add_one⟩

private theorem par_complete (G : SimpleGraph (Fin n)) {v w : Fin n} (p : G.Walk v w) :
    w.val = 0 → ∀ k, p.length ≤ k →
      (Even p.length → v ∈ (par G k).1) ∧ (Odd p.length → v ∈ (par G k).2) := by
  induction p with
  | nil => exact fun hw k _ => ⟨fun _ => par_zero G hw k, fun h => by simp at h⟩
  | @cons v u w h q ih =>
    intro hw k hk
    rw [SimpleGraph.Walk.length_cons] at hk ⊢
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have := ih hw k (by omega)
    simp only [par, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro he
      exact .inr ⟨u, this.2 (by rw [Nat.even_iff] at he; rw [Nat.odd_iff]; omega), h⟩
    · intro ho
      exact .inr ⟨u, this.1 (by rw [Nat.odd_iff] at ho; rw [Nat.even_iff]; omega), h⟩

/-- In a connected graph every vertex has a walk of length at most `n` to vertex `0`. -/
private theorem short_walk {G : SimpleGraph (Fin n)} (hc : G.Connected) (v w : Fin n) :
    ∃ p : G.Walk v w, p.length ≤ n := by
  classical
  obtain ⟨p⟩ := hc.preconnected v w
  exact ⟨p.bypass, by simpa using (p.bypass_isPath.length_lt).le⟩

theorem reached_iff {G : SimpleGraph (Fin n)} (hn : 0 < n) :
    reached n (search (Unary.mk n, adjTable G)) = true ↔ G.Connected := by
  have h1 : reached n (search (Unary.mk n, adjTable G)) = true ↔
      ∀ v : Fin n, v ∈ (par G n).1 ∨ v ∈ (par G n).2 := by
    rw [search_eq, reached, List.all_eq_true]
    constructor
    · intro h v
      have := h v.val (List.mem_range.2 v.isLt)
      rw [Bool.or_eq_true, getD_mask _ v.isLt, getD_mask _ v.isLt, decide_eq_true_iff,
        decide_eq_true_iff] at this
      exact this
    · intro h v hv
      have hv : v < n := List.mem_range.1 hv
      rw [Bool.or_eq_true, getD_mask _ hv, getD_mask _ hv, decide_eq_true_iff,
        decide_eq_true_iff]
      exact h ⟨v, hv⟩
  rw [h1]
  constructor
  · intro h
    have key : ∀ v, G.Reachable v ⟨0, hn⟩ := by
      intro v
      have : ∃ w : Fin n, w.val = 0 ∧ G.Reachable v w := by
        rcases h v with h | h
        · obtain ⟨w, hw, p, _⟩ := (par_sound G n v).1 h
          exact ⟨w, hw, ⟨p⟩⟩
        · obtain ⟨w, hw, p, _⟩ := (par_sound G n v).2 h
          exact ⟨w, hw, ⟨p⟩⟩
      obtain ⟨w, hw, hr⟩ := this
      rwa [show w = ⟨0, hn⟩ from Fin.ext hw] at hr
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact ⟨fun u v => (key u).trans (key v).symm⟩
  · intro hc v
    obtain ⟨p, hp⟩ := short_walk hc v ⟨0, hn⟩
    have := par_complete G p rfl n hp
    exact (Nat.even_or_odd p.length).imp this.1 this.2

private theorem colour_walk {G : SimpleGraph (Fin n)} (c : G.Coloring (Fin 2)) {v w : Fin n}
    (p : G.Walk v w) : c v = c w ↔ Even p.length := by
  induction p with
  | nil => simp
  | @cons v u w h q ih =>
    have key : ∀ a b x : Fin 2, a ≠ b → (a = x ↔ ¬ b = x) := by decide
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ← ih]
    exact key _ _ _ (c.valid h)

theorem side_isSide {G : SimpleGraph (Fin n)} (hb : G.IsBipartite) (hc : G.Connected) :
    IsSide G (side G) := by
  obtain ⟨c⟩ := hb
  have hn : 0 < n := by
    obtain ⟨v⟩ := hc.nonempty
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt
  have hX : ∀ v, v ∈ side G ↔ c v = c ⟨0, hn⟩ := by
    intro v
    constructor
    · intro h
      obtain ⟨w, hw, p, hp⟩ := (par_sound G n v).1 h
      obtain rfl : w = ⟨0, hn⟩ := Fin.ext hw
      exact (colour_walk c p).2 hp
    · intro h
      obtain ⟨p, hp⟩ := short_walk hc v ⟨0, hn⟩
      exact (par_complete G p rfl n hp).1 ((colour_walk c p).1 h)
  have key : ∀ a b x : Fin 2, a ≠ b → (a = x ↔ ¬ b = x) := by decide
  intro u v h
  rw [hX, hX]
  exact key _ _ _ (c.valid h)

/-! ## Running time -/

section time
variable {α : Type*} [Enc α] {N : α → Unary} {t : α → List (List Bool)} {m a b : α → List Bool}
  {i j : α → ℕ}

@[fun_prop]
theorem polyTime_bit2 (ht : PolyTime t) (hi : PolyTime i) (hj : PolyTime j) :
    PolyTime fun x => bit2 (t x) (i x) (j x) := by
  unfold bit2; with_reducible_and_instances fun_prop

@[fun_prop]
theorem polyTime_clq (hm : PolyTime m) (hi : PolyTime i) (hj : PolyTime j) :
    PolyTime fun x => clq (m x) (i x) (j x) := by
  unfold clq; with_reducible_and_instances fun_prop

theorem polyTime_tab {f : α → ℕ → ℕ → Bool} (hN : PolyTime N)
    (hf : PolyTime fun p : α × ℕ × ℕ => f p.1 p.2.1 p.2.2) :
    PolyTime fun x => tab (N x).val (f x) := by
  unfold tab
  refine PolyTime.map (f := fun x i => (List.range (N x).val).map fun j => f x i j) (hf := ?_)
    (hl := by with_reducible_and_instances fun_prop)
  exact PolyTime.map (f := fun (p : α × ℕ) j => f p.1 p.2 j)
    (hf := hf.comp' (f := fun p : (α × ℕ) × ℕ => (p.1.1, p.1.2, p.2))
      (by with_reducible_and_instances fun_prop))
    (hl := by with_reducible_and_instances fun_prop)

theorem polyTime_spreadTo (hN : PolyTime N) (ht : PolyTime t) (ha : PolyTime a)
    (hb : PolyTime b) : PolyTime fun x => spreadTo (N x).val (t x) (a x) (b x) := by
  have h1 : PolyTime fun q : (α × ℕ) × ℕ =>
      (b q.1.1).getD q.2 false && bit2 (t q.1.1) q.1.2 q.2 := by
    with_reducible_and_instances fun_prop
  have h2 : PolyTime fun q : α × ℕ => List.range (N q.1).val := by
    with_reducible_and_instances fun_prop
  have h3 := PolyTime.any (p := fun (q : α × ℕ) u => (b q.1).getD u false && bit2 (t q.1) q.2 u)
    h2 h1
  have h4 : PolyTime fun q : α × ℕ => (a q.1).getD q.2 false := by
    with_reducible_and_instances fun_prop
  have h5 : PolyTime fun x => List.range (N x).val := hN.range
  exact h5.map (f := fun x v => (a x).getD v false ||
    (List.range (N x).val).any fun u => (b x).getD u false && bit2 (t x) v u) (h4.or h3)

theorem polyTime_reached {s : α → List Bool × List Bool} (hN : PolyTime N) (hs : PolyTime s) :
    PolyTime fun x => reached (N x).val (s x) := by
  unfold reached
  exact PolyTime.all (l := fun x => List.range (N x).val)
    (p := fun x v => (s x).1.getD v false || (s x).2.getD v false)
      (by with_reducible_and_instances fun_prop) (by with_reducible_and_instances fun_prop)

theorem polyTime_gadgetRows (hN : PolyTime N) (ht : PolyTime t) (hm : PolyTime m) :
    PolyTime fun x => gadgetRows (N x).val (t x) (m x) :=
  polyTime_tab (f := fun x i j => bit2 (t x) i j || clq (m x) i j) hN
    (by with_reducible_and_instances fun_prop)

theorem polyTime_cliqueRows (hN : PolyTime N) (hm : PolyTime m) :
    PolyTime fun x => cliqueRows (N x).val (m x) :=
  polyTime_tab (f := fun x i j => clq (m x) i j) hN (by with_reducible_and_instances fun_prop)

end time

theorem polyTime_start : PolyTime fun d : Unary × List (List Bool) => start d.1.val := by
  unfold start
  exact (PolyTime.map (f := fun _ v => decide (v = 0)) (hf := by fun_prop) (hl := by fun_prop)).pair
    (PolyTime.map (f := fun _ _ => false) (hf := by fun_prop) (hl := by fun_prop))

theorem polyTime_search : PolyTime search := by
  have hr : PolyTime fun p : (Unary × List (List Bool)) × List Bool × List Bool =>
      round p.1.1.val p.1.2 p.2 :=
    (polyTime_spreadTo (N := fun p : (Unary × List (List Bool)) × List Bool × List Bool => p.1.1)
      PolyTime.id'.fst.fst PolyTime.id'.fst.snd PolyTime.id'.snd.fst PolyTime.id'.snd.snd).pair
      (polyTime_spreadTo
        (N := fun p : (Unary × List (List Bool)) × List Bool × List Bool => p.1.1)
        PolyTime.id'.fst.fst PolyTime.id'.fst.snd PolyTime.id'.snd.snd PolyTime.id'.snd.fst)
  have h := PolyTime.iterate (g := fun (d : Unary × List (List Bool)) s => round d.1.val d.2 s)
    (u := fun d => d.1) (i := fun d => start d.1.val) hr PolyTime.id'.fst polyTime_start
    (6 * Polynomial.X) ?_
  · exact h
  · rintro ⟨⟨n⟩, t⟩ s
    have h := size_pos s
    simp only [round, spreadTo, size_pair, size_word, List.length_map, List.length_range,
      size_unary, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega

end Reduce

end ChordalToughnessUnderEdgeDeletions
