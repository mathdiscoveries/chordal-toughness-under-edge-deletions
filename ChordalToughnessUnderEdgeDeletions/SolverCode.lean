/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChordalToughnessUnderEdgeDeletions.SolverCore
public import Mathlib.Order.Sym2

/-! # Base-3 codes of the branches

On the tables of a graph `G` and of a set `F` of its edges, the code `c` gives one base-3 digit to
every edge of `F`. The edges with digit at least `1` form `D` and the edges with digit `2` form
`A`, so `A ⊆ D ⊆ F`; conversely every pair `A ⊆ D ⊆ F` has a code below `3^|F|`. -/
@[expose] public section
noncomputable section
namespace ChordalToughnessUnderEdgeDeletions.Solver

variable {n : ℕ}

/-! ## The table of the deleted edges -/

theorem tab_eq_pairTable (F : Finset (Sym2 (Fin n))) {f : ℕ → ℕ → Bool}
    (h : ∀ u v : Fin n, f u v = true ↔ s(u, v) ∈ F) : tab n f = pairTable F := by
  classical
  unfold tab pairTable
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < n := by simpa using h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
  refine List.ext_getElem (by simp) fun j h3 h4 => ?_
  have hj : j < n := by simpa using h3
  simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  exact h ⟨i, hi⟩ ⟨j, hj⟩

theorem ent_pairTable (F : Finset (Sym2 (Fin n))) (u v : Fin n) :
    ent (pairTable F) u v = true ↔ s(u, v) ∈ F := by
  simp only [ent, pairTable, Algo.getD_finRange_map, decide_eq_true_eq]

theorem nodup_pairs (n : ℕ) : (pairs n).Nodup :=
  List.Nodup.product List.nodup_range List.nodup_range

theorem exists_lt_of_mem {G : SimpleGraph (Fin n)} {F : Finset (Sym2 (Fin n))}
    (hF : (F : Set (Sym2 (Fin n))) ⊆ G.edgeSet) {e : Sym2 (Fin n)} (he : e ∈ F) :
    ∃ a b : Fin n, a < b ∧ e = s(a, b) := by
  induction e using Sym2.ind with
  | _ a b =>
    have h : G.Adj a b := hF (Finset.mem_coe.2 he)
    rcases lt_or_gt_of_ne h.ne with h | h
    · exact ⟨a, b, h, rfl⟩
    · exact ⟨b, a, h, Sym2.eq_swap⟩

/-- There is one code digit for each deleted edge. -/
theorem length_edges {G : SimpleGraph (Fin n)} {F : Finset (Sym2 (Fin n))}
    (hF : (F : Set (Sym2 (Fin n))) ⊆ G.edgeSet) :
    (edges (Unary.mk n, adjTable G, pairTable F)).length = F.card := by
  have hnd : (edges (Unary.mk n, adjTable G, pairTable F)).Nodup := (nodup_pairs n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  symm
  refine Finset.card_bij (fun e _ => ((e.inf : ℕ), (e.sup : ℕ))) ?_ ?_ ?_
  · intro e he
    obtain ⟨a, b, hab, rfl⟩ := exists_lt_of_mem hF he
    simp only [edges, List.mem_toFinset, List.mem_filter, mem_pairs, Sym2.inf_mk, Sym2.sup_mk,
      inf_eq_left.2 hab.le, sup_eq_right.2 hab.le, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨a.2, b.2⟩, hab, (ent_pairTable F a b).2 he⟩
  · intro e he e' he' h
    obtain ⟨a, b, hab, rfl⟩ := exists_lt_of_mem hF he
    obtain ⟨a', b', hab', rfl⟩ := exists_lt_of_mem hF he'
    simp only [Sym2.inf_mk, Sym2.sup_mk, inf_eq_left.2 hab.le, sup_eq_right.2 hab.le,
      inf_eq_left.2 hab'.le, sup_eq_right.2 hab'.le, Prod.mk.injEq] at h
    rw [Fin.ext h.1, Fin.ext h.2]
  · rintro ⟨i, j⟩ h
    simp only [edges, List.mem_toFinset, List.mem_filter, mem_pairs, Bool.and_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨⟨hi, hj⟩, hij, he⟩ := h
    have hab : (⟨i, hi⟩ : Fin n) < ⟨j, hj⟩ := hij
    refine ⟨s(⟨i, hi⟩, ⟨j, hj⟩), (ent_pairTable F ⟨i, hi⟩ ⟨j, hj⟩).1 he, ?_⟩
    simp only [Sym2.inf_mk, Sym2.sup_mk, inf_eq_left.2 hab.le, sup_eq_right.2 hab.le]

private theorem mem_edges' {G : SimpleGraph (Fin n)} (F : Finset (Sym2 (Fin n))) (a b : Fin n) :
    ((a : ℕ), (b : ℕ)) ∈ edges (Unary.mk n, adjTable G, pairTable F) ↔ a < b ∧ s(a, b) ∈ F := by
  simp only [edges, List.mem_filter, mem_pairs, Bool.and_eq_true, decide_eq_true_eq]
  rw [ent_pairTable F a b, Fin.lt_def]
  exact ⟨fun h => h.2, fun h => ⟨⟨a.2, b.2⟩, h⟩⟩

/-! ## The sets of a code -/

/-- The digit of an edge in the code `c`. -/
private def digS (x : Data) (c : ℕ) : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun a b => dig x c a b, fun a b => by simp only [dig, min_comm, max_comm]⟩

/-- The edges of `F` with digit at least `1`. -/
private def Dset (x : Data) (F : Finset (Sym2 (Fin n))) (c : ℕ) : Finset (Sym2 (Fin n)) :=
  F.filter fun e => 1 ≤ digS x c e

/-- The edges of `F` with digit `2`. -/
private def Aset (x : Data) (F : Finset (Sym2 (Fin n))) (c : ℕ) : Finset (Sym2 (Fin n)) :=
  F.filter fun e => digS x c e = 2

private theorem tabD_eq (G : SimpleGraph (Fin n)) (F : Finset (Sym2 (Fin n))) (c : ℕ) :
    tabD (Unary.mk n, adjTable G, pairTable F) c =
      pairTable (Dset (Unary.mk n, adjTable G, pairTable F) F c) := by
  show tab n _ = _
  refine tab_eq_pairTable _ fun u v => ?_
  rw [Bool.and_eq_true, ent_pairTable, decide_eq_true_eq, Dset, Finset.mem_filter]
  exact Iff.rfl

private theorem tabA_eq (G : SimpleGraph (Fin n)) (F : Finset (Sym2 (Fin n))) (c : ℕ) :
    tabA (Unary.mk n, adjTable G, pairTable F) c =
      pairTable (Aset (Unary.mk n, adjTable G, pairTable F) F c) := by
  show tab n _ = _
  refine tab_eq_pairTable _ fun u v => ?_
  rw [Bool.and_eq_true, ent_pairTable, decide_eq_true_eq, Aset, Finset.mem_filter]
  exact Iff.rfl

private theorem aset_sub (x : Data) (F : Finset (Sym2 (Fin n))) (c : ℕ) :
    Aset x F c ⊆ Dset x F c := fun e he => by
  simp only [Aset, Dset, Finset.mem_filter] at he ⊢
  exact ⟨he.1, by omega⟩

/-! ## Every pair `A ⊆ D ⊆ F` has a code -/

/-- The number with the base-3 digits `ds`, lowest first. -/
private def undig : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + 3 * undig ds

private theorem undig_lt : ∀ ds : List ℕ, (∀ d ∈ ds, d < 3) → undig ds < 3 ^ ds.length
  | [], _ => by simp [undig]
  | d :: ds, h => by
    have h1 := undig_lt ds fun d hd => h d (List.mem_cons_of_mem _ hd)
    have h2 := h d List.mem_cons_self
    simp only [undig, List.length_cons, pow_succ]
    omega

private theorem foldl_undig : ∀ (es : List (ℕ × ℕ)) (ds : List ℕ), ds.length = es.length →
    (∀ d ∈ ds, d < 3) → ∀ acc : List ((ℕ × ℕ) × ℕ),
    es.foldl (fun s e => (s.1 / 3, (e, s.1 % 3) :: s.2)) (undig ds, acc) =
      (0, (es.zip ds).reverse ++ acc)
  | [], [], _, _, acc => by simp [undig]
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | e :: es, d :: ds, h, hd, acc => by
    have h2 := hd d List.mem_cons_self
    have h3 : (d + 3 * undig ds) / 3 = undig ds := by omega
    have h4 : (d + 3 * undig ds) % 3 = d := by omega
    simp only [List.foldl_cons, undig, h3, h4]
    rw [foldl_undig es ds (by simpa using h) (fun d' hd' => hd d' (List.mem_cons_of_mem _ hd'))]
    simp

private theorem zip_map_self {β : Type*} (g : ℕ × ℕ → β) :
    ∀ es : List (ℕ × ℕ), es.zip (es.map g) = es.map fun e => (e, g e)
  | [] => rfl
  | e :: es => by simp [zip_map_self g es]

private theorem lab_map (g : ℕ × ℕ → ℕ) {es : List (ℕ × ℕ)} {e : ℕ × ℕ} (he : e ∈ es) :
    lab (es.map fun e => (e, g e)).reverse e = g e := by
  unfold lab
  have hmem : (e, g e) ∈ (es.map fun e => (e, g e)).reverse.filter fun y => decide (y.1 = e) :=
    List.mem_filter.2 ⟨List.mem_reverse.2 (List.mem_map.2 ⟨e, he, rfl⟩), by simp⟩
  have hall : ∀ y ∈ (es.map fun e => (e, g e)).reverse.filter fun y => decide (y.1 = e),
      y.2 = g e := by
    intro y hy
    simp only [List.mem_filter, List.mem_reverse, List.mem_map, decide_eq_true_eq] at hy
    obtain ⟨⟨a, _, rfl⟩, h⟩ := hy
    simp only at h
    rw [h]
  generalize (es.map fun e => (e, g e)).reverse.filter (fun y => decide (y.1 = e)) = l at hmem hall
  cases l with
  | nil => simp at hmem
  | cons y l => simpa using hall y List.mem_cons_self

private theorem codes_complete {G : SimpleGraph (Fin n)} {F : Finset (Sym2 (Fin n))}
    (hF : (F : Set (Sym2 (Fin n))) ⊆ G.edgeSet) {D A : Finset (Sym2 (Fin n))} (hAD : A ⊆ D)
    (hDF : D ⊆ F) :
    ∃ c < 3 ^ F.card, Dset (Unary.mk n, adjTable G, pairTable F) F c = D ∧
      Aset (Unary.mk n, adjTable G, pairTable F) F c = A := by
  classical
  set x : Data := (Unary.mk n, adjTable G, pairTable F) with hx
  let g : ℕ × ℕ → ℕ := fun e =>
    if ∃ a b : Fin n, (a : ℕ) = e.1 ∧ (b : ℕ) = e.2 ∧ s(a, b) ∈ A then 2 else
      if ∃ a b : Fin n, (a : ℕ) = e.1 ∧ (b : ℕ) = e.2 ∧ s(a, b) ∈ D then 1 else 0
  have hg3 : ∀ e, g e < 3 := fun e => by simp only [g]; split_ifs <;> omega
  have hex : ∀ (E : Finset (Sym2 (Fin n))) (a b : Fin n),
      (∃ a' b' : Fin n, (a' : ℕ) = a ∧ (b' : ℕ) = b ∧ s(a', b') ∈ E) ↔ s(a, b) ∈ E :=
    fun E a b => ⟨fun ⟨a', b', h1, h2, h⟩ => by rwa [Fin.ext h1, Fin.ext h2] at h,
      fun h => ⟨a, b, rfl, rfl, h⟩⟩
  have hga : ∀ a b : Fin n, g ((a : ℕ), (b : ℕ)) =
      if s(a, b) ∈ A then 2 else if s(a, b) ∈ D then 1 else 0 := by
    intro a b
    by_cases h1 : s(a, b) ∈ A
    · rw [ite_eq_left h1]
      exact ite_eq_left ((hex A a b).2 h1)
    · rw [ite_eq_right h1]
      refine (ite_eq_right (mt (hex A a b).1 h1)).trans ?_
      by_cases h2 : s(a, b) ∈ D
      · rw [ite_eq_left h2]
        exact ite_eq_left ((hex D a b).2 h2)
      · rw [ite_eq_right h2]
        exact ite_eq_right (mt (hex D a b).1 h2)
  set c := undig ((edges x).map g) with hc
  have key : ∀ a b : Fin n, a < b → s(a, b) ∈ F → digS x c s(a, b) =
      if s(a, b) ∈ A then 2 else if s(a, b) ∈ D then 1 else 0 := by
    intro a b hab he
    have hl : labels (edges x) c = ((edges x).map fun e => (e, g e)).reverse := by
      unfold labels
      rw [hc, foldl_undig (edges x) ((edges x).map g) (by simp)
        (fun d hd => by obtain ⟨e, _, rfl⟩ := List.mem_map.1 hd; exact hg3 e) [],
        zip_map_self, List.append_nil]
    have hmin : min (a : ℕ) b = a := min_eq_left (Fin.lt_def.1 hab).le
    have hmax : max (a : ℕ) b = b := max_eq_right (Fin.lt_def.1 hab).le
    simp only [digS, Sym2.lift_mk, dig, hmin, hmax]
    rw [hl, lab_map g ((mem_edges' F a b).2 ⟨hab, he⟩), hga]
  have hdig : ∀ e ∈ F, ∃ a b : Fin n, e = s(a, b) ∧ digS x c e =
      if s(a, b) ∈ A then 2 else if s(a, b) ∈ D then 1 else 0 := by
    intro e he
    obtain ⟨a, b, hab, rfl⟩ := exists_lt_of_mem hF he
    exact ⟨a, b, rfl, key a b hab he⟩
  refine ⟨c, ?_, ?_, ?_⟩
  · calc c < 3 ^ ((edges x).map g).length :=
          undig_lt _ fun d hd => by obtain ⟨e, _, rfl⟩ := List.mem_map.1 hd; exact hg3 e
      _ = 3 ^ F.card := by rw [List.length_map, hx, length_edges hF]
  · ext e
    simp only [Dset, Finset.mem_filter]
    constructor
    · rintro ⟨he, h1⟩
      obtain ⟨a, b, rfl, h2⟩ := hdig e he
      rw [h2] at h1
      split_ifs at h1 with h3 h4
      · exact hAD h3
      · exact h4
      · omega
    · intro he
      obtain ⟨a, b, rfl, h2⟩ := hdig e (hDF he)
      refine ⟨hDF he, ?_⟩
      rw [h2]
      split_ifs <;> omega
  · ext e
    simp only [Aset, Finset.mem_filter]
    constructor
    · rintro ⟨he, h1⟩
      obtain ⟨a, b, rfl, h2⟩ := hdig e he
      rw [h2] at h1
      split_ifs at h1 with h3 h4
      · exact h3
      all_goals omega
    · intro he
      obtain ⟨a, b, rfl, h2⟩ := hdig e (hDF (hAD he))
      refine ⟨hDF (hAD he), ?_⟩
      rw [h2, ite_eq_left he]

/-! ## The two directions -/

/-- Every code gives a pair `A ⊆ D ⊆ F`. -/
theorem code_sound (G : SimpleGraph (Fin n)) (F : Finset (Sym2 (Fin n))) (c : ℕ) :
    ∃ D A : Finset (Sym2 (Fin n)), A ⊆ D ∧ D ⊆ F ∧
      tabD (Unary.mk n, adjTable G, pairTable F) c = pairTable D ∧
      tabA (Unary.mk n, adjTable G, pairTable F) c = pairTable A :=
  ⟨_, _, aset_sub _ F c, Finset.filter_subset _ _, tabD_eq G F c, tabA_eq G F c⟩

/-- Every pair `A ⊆ D ⊆ F` has a code below `3 ^ |F|`. -/
theorem code_complete {n : ℕ} {G : SimpleGraph (Fin n)} {F D A : Finset (Sym2 (Fin n))}
    (hF : (F : Set (Sym2 (Fin n))) ⊆ G.edgeSet) (hA : A ⊆ D) (hD : D ⊆ F) :
    ∃ c < 3 ^ F.card,
      tabD (Unary.mk n, adjTable G, pairTable F) c = pairTable D ∧
      tabA (Unary.mk n, adjTable G, pairTable F) c = pairTable A := by
  obtain ⟨c, hc, h1, h2⟩ := codes_complete hF hA hD
  exact ⟨c, hc, by rw [tabD_eq, h1], by rw [tabA_eq, h2]⟩

end ChordalToughnessUnderEdgeDeletions.Solver
