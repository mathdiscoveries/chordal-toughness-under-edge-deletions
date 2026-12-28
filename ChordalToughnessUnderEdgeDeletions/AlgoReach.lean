/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChordalToughnessUnderEdgeDeletions.Shared
public import ChordalToughnessUnderEdgeDeletions.Cuts
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Reachability on adjacency tables

Lookups in bit tables, the search from one vertex inside a masked vertex set, and its
correctness against reachability in the induced subgraph. -/
@[expose] public section
namespace ChordalToughnessUnderEdgeDeletions
namespace Algo

/-! ## Lookups -/

/-- Entry `(u, v)` of a table of bits, `false` by default. -/
def adj (A : List (List Bool)) (u v : ℕ) : Bool := (A.getD u []).getD v false

theorem getD_range_map {β : Type*} {n v : ℕ} (f : ℕ → β) (d : β) (hv : v < n) :
    ((List.range n).map f).getD v d = f v := by
  simp [List.getD_eq_getElem?_getD, hv]

theorem getD_finRange_map {β : Type*} {n : ℕ} (f : Fin n → β) (d : β) (v : Fin n) :
    ((List.finRange n).map f).getD v d = f v := by
  simp [List.getD_eq_getElem?_getD]

theorem adj_adjTable {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    adj (adjTable G) u v = true ↔ G.Adj u v := by
  simp only [adj, adjTable, getD_finRange_map, decide_eq_true_eq]

theorem getD_mask {n : ℕ} (S : Finset (Fin n)) (v : Fin n) :
    (mask S).getD v false = true ↔ v ∈ S := by
  simp only [mask, getD_finRange_map, decide_eq_true_eq]

/-! ## Sums over ranges -/

theorem sum_range_map {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  rw [← Finset.sum_range]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

theorem length_filter_range (n : ℕ) (p : ℕ → Bool) (q : Fin n → Prop) [DecidablePred q]
    (h : ∀ i : Fin n, p i = true ↔ q i) :
    ((List.range n).filter p).length = (Finset.univ.filter q).card := by
  have h1 : ∀ l : List ℕ,
      (l.filter p).length = (l.map fun i => if p i = true then 1 else 0).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => by_cases hx : p x = true <;> simp [hx, ih, add_comm]
  rw [h1, sum_range_map, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => by simp only [h i]

/-! ## Search inside a mask -/

/-- The `0/1` capacity table of the graph with table `A` on the vertices marked by `M`. -/
def nbr (n : ℕ) (A : List (List Bool)) (M : List Bool) : List (List ℕ) :=
  table n fun u v => if (adj A u v && (M.getD u false && M.getD v false)) = true then 1 else 0

/-- The vertices reached from `s` through marked vertices. -/
def reachSet (n : ℕ) (A : List (List Bool)) (M : List Bool) (s : ℕ) : List ℕ :=
  (reach n (nbr n A M) 1 s).map Prod.fst

theorem lt_of_mem_reachSet {n s : ℕ} {A : List (List Bool)} {M : List Bool} (hs : s < n) :
    ∀ x ∈ reachSet n A M s, x < n := reach_tree.lt hs

/-- The search finds the vertices reachable in the subgraph induced on the marked vertices. -/
theorem mem_reachSet {n : ℕ} (G : SimpleGraph (Fin n)) (X : Set (Fin n)) (M : List Bool)
    (hM : ∀ v : Fin n, M.getD v false = true ↔ v ∈ X) (s : Fin n) (hs : s ∈ X) (x : Fin n) :
    (x : ℕ) ∈ reachSet n (adjTable G) M s ↔
      ∃ hx : x ∈ X, (G.induce X).Reachable ⟨s, hs⟩ ⟨x, hx⟩ := by
  have hent : ∀ u v : Fin n, 1 ≤ at2 (nbr n (adjTable G) M) u v ↔ G.Adj u v ∧ u ∈ X ∧ v ∈ X := by
    intro u v
    rw [nbr, at2_table _ u.2 v.2, ← adj_adjTable, ← hM, ← hM]
    split_ifs with h
    · simpa [Bool.and_eq_true] using h
    · simpa [Bool.and_eq_true] using h
  constructor
  · intro h
    have key : ∀ L, Grown n (nbr n (adjTable G) M) 1 s L → ∀ y ∈ L.map Prod.fst,
        ∃ z : Fin n, (z : ℕ) = y ∧ ∃ hz : z ∈ X, (G.induce X).Reachable ⟨s, hs⟩ ⟨z, hz⟩ := by
      intro L hL
      induction hL with
      | root =>
        intro y hy
        have : y = s := by simpa using hy
        exact ⟨s, this.symm, hs, .refl _⟩
      | @cons L u v hL hu hv hn ha ih =>
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · obtain ⟨z, rfl, hz, hr⟩ := ih u hu
          have h1 := (hent z ⟨_, hn⟩).1 ha
          exact ⟨⟨_, hn⟩, rfl, h1.2.2, hr.trans
            (SimpleGraph.Adj.reachable (G := G.induce X) (u := ⟨z, hz⟩) (v := ⟨_, h1.2.2⟩) h1.1)⟩
        · exact ih y hy
    obtain ⟨z, hz, h1⟩ := key _ reach_tree _ h
    obtain rfl := Fin.ext hz
    exact h1
  · rintro ⟨hx, hr⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    have key : ∀ y : X, Relation.ReflTransGen (G.induce X).Adj ⟨s, hs⟩ y →
        ((y : Fin n) : ℕ) ∈ reachSet n (adjTable G) M s := by
      intro y hy
      induction hy with
      | refl => exact reach_tree.root_mem
      | @tail b c _ hbc ih =>
        by_contra hc
        have h1 := reach_closed s.2 ih c.1.2 hc
        have h2 := (hent b.1 c.1).2 ⟨hbc, b.2, c.2⟩
        omega
    exact key ⟨x, hx⟩ hr

end Algo

/-! ## Polynomial time -/

section
variable {α : Type*} [Enc α] {n : α → Unary} {A : α → List (List Bool)} {M : α → List Bool}
  {s u v : α → ℕ}

@[fun_prop]
theorem Algo.adj_polyTime (hA : PolyTime A) (hu : PolyTime u) (hv : PolyTime v) :
    PolyTime fun a => Algo.adj (A a) (u a) (v a) := by
  unfold Algo.adj; fun_prop

@[fun_prop]
theorem Algo.reachSet_polyTime (hn : PolyTime n) (hA : PolyTime A) (hM : PolyTime M)
    (hs : PolyTime s) : PolyTime fun a => Algo.reachSet (n a).val (A a) (M a) (s a) := by
  have h : PolyTime fun a => Algo.nbr (n a).val (A a) (M a) :=
    PolyTime.table (f := fun a u v => if (Algo.adj (A a) u v &&
      ((M a).getD u false && (M a).getD v false)) = true then 1 else 0) hn (by fun_prop)
  exact (hn.reach h (PolyTime.const' 1) hs).map (f := fun _ p => p.1) (hf := by fun_prop)

end

end ChordalToughnessUnderEdgeDeletions
