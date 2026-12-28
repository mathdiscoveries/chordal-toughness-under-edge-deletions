/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.List.Range
public import Mathlib.Data.List.Perm.Subperm
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Minimum cuts by capacity scaling on a residual matrix

Matrices are lists of rows of natural numbers. A search from the source grows
a tree of vertices through residual entries at least `2 ^ k`; when it reaches
the sink, `2 ^ k` units are pushed along the tree path. For distinct source
and sink below `n`, every push along a full path lowers all cuts separating
them by the same amount, so the minimizers never change. If all entries are
below `2 ^ K`, for the number `K` of scales, the last search returns one of
them.

Adapted from the package `DynamicFlows` by the same author (Apache-2.0). -/

@[expose] public section
noncomputable section
namespace ChordalToughnessUnderEdgeDeletions

/-- Entry `(i, j)` of a matrix stored as a list of rows, zero by default. -/
def at2 (w : List (List ℕ)) (i j : ℕ) : ℕ := (w.getD i []).getD j 0

/-- The `n` by `n` matrix with entries `f i j`. -/
def table (n : ℕ) (f : ℕ → ℕ → ℕ) : List (List ℕ) :=
  (List.range n).map fun i => (List.range n).map fun j => f i j

theorem at2_table {n : ℕ} (f : ℕ → ℕ → ℕ) {i j : ℕ} (hi : i < n) (hj : j < n) :
    at2 (table n f) i j = f i j := by
  simp [at2, table, List.getD_eq_getElem?_getD, hi, hj]

/-- Total weight of the entries leaving the side `S`. -/
def cut (n : ℕ) (w : List (List ℕ)) (S : ℕ → Bool) : ℕ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
    if S i = true ∧ S j = false then at2 w i j else 0

/-- Move `a` units of residual capacity from `(u, v)` to `(v, u)`. -/
def reroute (n a : ℕ) (r : List (List ℕ)) (u v : ℕ) : List (List ℕ) :=
  table n fun i j =>
    if i = u ∧ j = v then at2 r i j - a
    else if i = v ∧ j = u then at2 r i j + a else at2 r i j

/-- Add the endpoint of `e` to the search tree when `e` leaves the tree and
its residual entry is at least `a`. -/
def grow (r : List (List ℕ)) (a : ℕ) (L : List (ℕ × ℕ)) (e : ℕ × ℕ) :
    List (ℕ × ℕ) :=
  if e.1 ∈ L.map Prod.fst ∧ e.2 ∉ L.map Prod.fst ∧ a ≤ at2 r e.1 e.2 then
    (e.2, e.1) :: L else L

/-- All ordered pairs of vertices. -/
def pairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun u => (List.range n).map fun v => (u, v)

/-- The search tree from `s`: vertices with their parents, latest first. -/
def reach (n : ℕ) (r : List (List ℕ)) (a s : ℕ) : List (ℕ × ℕ) :=
  ((List.range n).flatMap fun _ => pairs n).foldl (grow r a) [(s, s)]

/-- One step of the walk back to the source, pushing `a` units. -/
def pull (n a : ℕ) (p : ℕ × List (List ℕ)) (e : ℕ × ℕ) :
    ℕ × List (List ℕ) :=
  if e.1 = p.1 then (e.2, reroute n a p.2 e.2 e.1) else p

/-- One augmentation at scale `2 ^ k`, if the sink can be reached. -/
def aug (n s t : ℕ) (r : List (List ℕ)) (k : ℕ) : List (List ℕ) :=
  if t ∈ (reach n r (2 ^ k) s).map Prod.fst then
    ((reach n r (2 ^ k) s).foldl (pull n (2 ^ k)) (t, r)).2 else r

/-- Scales in decreasing order, each repeated `2 * n * n` times. -/
def scales (n K : ℕ) : List ℕ :=
  (List.range K).flatMap fun k =>
    (List.range (2 * n * n)).map fun _ => K - 1 - k

/-- The residual matrix after all augmentations. -/
def residual (n K : ℕ) (w : List (List ℕ)) (s t : ℕ) : List (List ℕ) :=
  (scales n K).foldl (aug n s t) w

/-- The `n` membership bits of the source side of a minimum cut, when `s` and `t` are distinct and
below `n` and all entries of `w` are below `2 ^ K`. -/
def minCut (n K : ℕ) (w : List (List ℕ)) (s t : ℕ) : List Bool :=
  (List.range n).map fun v =>
    decide (v ∈ (reach n (residual n K w s t) 1 s).map Prod.fst)

/-! ### Pushing -/

/-- Integer indicator of a bit. -/
def ind (b : Bool) : ℤ := if b = true then 1 else 0

theorem sum_single {n u v : ℕ} (hu : u < n) (hv : v < n) (x : ℤ) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (if i = u ∧ j = v then x else 0) = x := by
  rw [Finset.sum_eq_single u, Finset.sum_eq_single v]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; simp [hv] at h
  · intro b _ hb; simp [hb]
  · intro h; simp [hu] at h

theorem cut_reroute {n a u v : ℕ} {r : List (List ℕ)} (hu : u < n) (hv : v < n)
    (h : u ≠ v → a ≤ at2 r u v) (S : ℕ → Bool) :
    (cut n (reroute n a r u v) S : ℤ) =
      cut n r S - a * (ind (S u) - ind (S v)) := by
  have key : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n,
      ((if S i = true ∧ S j = false then at2 (reroute n a r u v) i j else 0 : ℕ) : ℤ)
        = ((if S i = true ∧ S j = false then at2 r i j else 0 : ℕ) : ℤ)
          - (if i = u ∧ j = v then a * (ind (S u) * (1 - ind (S v))) else 0)
          + (if i = v ∧ j = u then a * (ind (S v) * (1 - ind (S u))) else 0) := by
    intro i hi j hj
    rw [reroute, at2_table _ (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)]
    by_cases h1 : i = u ∧ j = v
    · obtain ⟨rfl, rfl⟩ := h1
      by_cases e : i = j
      · subst e; cases hS : S i <;> simp [ind]
      · have e' := Ne.symm e
        have := h e
        cases hS : S i <;> cases hT : S j <;> simp [ind, e, Nat.cast_sub this]
    · by_cases h2 : i = v ∧ j = u
      · obtain ⟨rfl, rfl⟩ := h2
        cases hS : S i <;> cases hT : S j <;> simp [ind, h1]
      · simp [h1, h2]
  unfold cut
  simp only [Nat.cast_sum]
  rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl (key i hi)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_single hu hv, sum_single hv hu]
  ring

/-! ### The search tree -/

/-- Search trees rooted at `s` in the entries of `r` that are at least `a`. -/
inductive Grown (n : ℕ) (r : List (List ℕ)) (a s : ℕ) : List (ℕ × ℕ) → Prop
  | root : Grown n r a s [(s, s)]
  | cons {L : List (ℕ × ℕ)} {u v : ℕ} : Grown n r a s L → u ∈ L.map Prod.fst →
      v ∉ L.map Prod.fst → v < n → a ≤ at2 r u v → Grown n r a s ((v, u) :: L)

namespace Grown
variable {n a s : ℕ} {r : List (List ℕ)} {L : List (ℕ × ℕ)}

theorem lt (h : Grown n r a s L) (hs : s < n) : ∀ x ∈ L.map Prod.fst, x < n := by
  induction h with
  | root => simpa using hs
  | cons _ _ _ hv _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hv
    · exact ih x hx

theorem root_mem (h : Grown n r a s L) : s ∈ L.map Prod.fst := by
  induction h with
  | root => simp
  | cons _ _ _ _ _ ih => exact List.mem_cons_of_mem _ ih

theorem nodup (h : Grown n r a s L) : (L.map Prod.fst).Nodup := by
  induction h with
  | root => simp
  | cons _ _ hv _ _ ih => exact List.nodup_cons.mpr ⟨hv, ih⟩

theorem length_le (h : Grown n r a s L) (hs : s < n) : L.length ≤ n := by
  have := (List.subperm_of_subset h.nodup
    (fun x hx => List.mem_range.mpr (h.lt hs x hx))).length_le
  simpa using this

theorem congr {r' : List (List ℕ)} (h : Grown n r a s L)
    (e : ∀ i ∈ L.map Prod.fst, ∀ j ∈ L.map Prod.fst, at2 r' i j = at2 r i j) :
    Grown n r' a s L := by
  induction h with
  | root => exact root
  | cons _ hu hv hn ha ih =>
    refine cons (ih fun i hi j hj => e i (List.mem_cons_of_mem _ hi) j
      (List.mem_cons_of_mem _ hj)) hu hv hn ?_
    rw [e _ (List.mem_cons_of_mem _ hu) _ List.mem_cons_self]
    exact ha

/-- Walking back from `c` lowers each cut by `a` times the difference of the
indicators of `s` and `c`. -/
theorem cut_pull (hs : s < n) (S : ℕ → Bool) : ∀ (L : List (ℕ × ℕ))
    (r : List (List ℕ)) (c : ℕ), Grown n r a s L → c ∈ L.map Prod.fst →
    (cut n (L.foldl (pull n a) (c, r)).2 S : ℤ) =
      cut n r S - a * (ind (S s) - ind (S c)) := by
  intro L
  induction L with
  | nil => intro r c _ hc; simp at hc
  | cons e L ih =>
    intro r c h hc
    cases h with
    | root =>
      have : c = s := by simpa using hc
      subst this
      simp only [List.foldl_cons, List.foldl_nil, pull, ite_true]
      exact cut_reroute hs hs (fun h => absurd rfl h) S
    | @cons _ u v hL hu hv hn ha =>
      rw [List.foldl_cons]
      by_cases hvc : v = c
      · subst hvc
        have hun := hL.lt hs u hu
        have hT : Grown n (reroute n a r u v) a s L := by
          refine hL.congr fun i hi j hj => ?_
          have hi' : i ≠ v := fun h => hv (h ▸ hi)
          have hj' : j ≠ v := fun h => hv (h ▸ hj)
          rw [reroute, at2_table _ (hL.lt hs i hi) (hL.lt hs j hj)]
          simp [hi', hj']
        have := ih (reroute n a r u v) u hT hu
        simp only [pull, ite_true]
        rw [this, cut_reroute hun hn (fun _ => ha)]
        ring
      · have hc' : c ∈ L.map Prod.fst := by
          rcases List.mem_cons.mp hc with h | h
          · exact absurd h.symm hvc
          · exact h
        simp only [pull, hvc, ite_false]
        exact ih r c hL hc'

end Grown

theorem mem_pairs {n : ℕ} {e : ℕ × ℕ} : e ∈ pairs n ↔ e.1 < n ∧ e.2 < n := by
  obtain ⟨a, b⟩ := e
  simp [pairs]

theorem foldl_fixed {α β : Type*} {f : β → α → β} {b : β} (l : List α)
    (h : ∀ e ∈ l, f b e = b) : l.foldl f b = b := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.foldl_cons, h e List.mem_cons_self]
    exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

section search
variable {n a s : ℕ} {r : List (List ℕ)}

theorem tree_foldl (l : List (ℕ × ℕ)) (hl : ∀ e ∈ l, e ∈ pairs n) :
    ∀ L, Grown n r a s L → Grown n r a s (l.foldl (grow r a) L) := by
  induction l with
  | nil => exact fun _ h => h
  | cons e l ih =>
    intro L h
    refine ih (fun e he => hl e (List.mem_cons_of_mem _ he)) _ ?_
    unfold grow
    split
    · next hc => exact h.cons hc.1 hc.2.1 (mem_pairs.mp (hl e List.mem_cons_self)).2 hc.2.2
    · exact h

theorem reach_tree : Grown n r a s (reach n r a s) := by
  refine tree_foldl _ (fun e he => ?_) _ .root
  simp only [List.mem_flatMap] at he
  exact he.choose_spec.2

theorem grow_length (L : List (ℕ × ℕ)) (e : ℕ × ℕ) :
    grow r a L e = L ∨ (grow r a L e).length = L.length + 1 := by
  unfold grow
  split
  · exact .inr rfl
  · exact .inl rfl

theorem foldl_grow_length (l : List (ℕ × ℕ)) : ∀ L : List (ℕ × ℕ),
    L.length ≤ (l.foldl (grow r a) L).length := by
  induction l with
  | nil => exact fun _ => le_rfl
  | cons e l ih =>
    intro L
    refine le_trans ?_ (ih _)
    rcases grow_length (r := r) (a := a) L e with h | h
    · rw [h]
    · omega

theorem foldl_grow_stable (l : List (ℕ × ℕ)) : ∀ L : List (ℕ × ℕ),
    (l.foldl (grow r a) L).length ≤ L.length → ∀ e ∈ l, grow r a L e = L := by
  induction l with
  | nil => intro _ _ e he; simp at he
  | cons e l ih =>
    intro L h x hx
    have h1 := foldl_grow_length (r := r) (a := a) l (grow r a L e)
    rw [List.foldl_cons] at h
    rcases grow_length (r := r) (a := a) L e with h2 | h2
    · rw [h2] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h2
      · exact ih L h x hx
    · omega

theorem reach_stable (hs : s < n) :
    ∀ e ∈ pairs n, grow r a (reach n r a s) e = reach n r a s := by
  have main : ∀ m, (∀ e ∈ pairs n,
      grow r a (((List.range m).flatMap fun _ => pairs n).foldl (grow r a) [(s, s)]) e
        = ((List.range m).flatMap fun _ => pairs n).foldl (grow r a) [(s, s)]) ∨
      m < (((List.range m).flatMap fun _ => pairs n).foldl (grow r a) [(s, s)]).length := by
    intro m
    induction m with
    | zero => right; simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.foldl_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      generalize ((List.range m).flatMap fun _ => pairs n).foldl (grow r a) [(s, s)] = L at ih
      by_cases h : ∀ e ∈ pairs n, grow r a L e = L
      · left; rw [foldl_fixed _ h]; exact h
      · right
        have h1 : m < L.length := ih.resolve_left h
        have h2 : ¬ ((pairs n).foldl (grow r a) L).length ≤ L.length :=
          fun h3 => h (foldl_grow_stable _ _ h3)
        omega
  rcases main n with h | h
  · exact h
  · exact absurd (reach_tree.length_le hs) (not_le.mpr h)

/-- Entries leaving the searched set are smaller than the threshold. -/
theorem reach_closed (hs : s < n) {i j : ℕ} (hi : i ∈ (reach n r a s).map Prod.fst)
    (hj : j < n) (hj' : j ∉ (reach n r a s).map Prod.fst) : at2 r i j < a := by
  by_contra h
  have := reach_stable (r := r) (a := a) hs (i, j)
    (mem_pairs.mpr ⟨reach_tree.lt hs i hi, hj⟩)
  rw [grow, ite_eq_left ⟨hi, hj', not_lt.mp h⟩] at this
  have := congrArg List.length this
  simp at this

end search

/-! ### Augmenting -/

/-- Some side separates `s` from `t` with all leaving entries below `a`. -/
def Blocked (n s t : ℕ) (r : List (List ℕ)) (a : ℕ) : Prop :=
  ∃ S : ℕ → Bool, S s = true ∧ S t = false ∧
    ∀ i < n, ∀ j < n, S i = true → S j = false → at2 r i j < a

/-- All cuts of `r` separating `s` from `t` differ from those of `w` by one
common amount. -/
def Shift (n s t : ℕ) (r w : List (List ℕ)) : Prop :=
  ∃ d : ℕ, ∀ S : ℕ → Bool, S s = true → S t = false →
    cut n r S + d = cut n w S

section augment
variable {n s t : ℕ} {r : List (List ℕ)}

theorem Blocked.not_mem {a : ℕ} (h : Blocked n s t r a) (hs : s < n) :
    t ∉ (reach n r a s).map Prod.fst := by
  obtain ⟨S, h1, h2, h3⟩ := h
  have : ∀ L, Grown n r a s L → ∀ x ∈ L.map Prod.fst, S x = true := by
    intro L hL
    induction hL with
    | root => simpa using h1
    | @cons L u v hL hu hv hn ha ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · by_contra hc
        exact absurd (h3 u (hL.lt hs u hu) _ hn (ih u hu) (by simpa using hc))
          (not_lt.mpr ha)
      · exact ih x hx
  intro ht
  rw [this _ reach_tree t ht] at h2
  exact absurd h2 (by decide)

theorem blocked_of_not_mem {a : ℕ} (hs : s < n)
    (h : t ∉ (reach n r a s).map Prod.fst) : Blocked n s t r a := by
  refine ⟨fun v => decide (v ∈ (reach n r a s).map Prod.fst), ?_, ?_, ?_⟩
  · simpa only [decide_eq_true_eq] using reach_tree.root_mem
  · simpa only [decide_eq_false_iff_not] using h
  · intro i _ j hj hi hj'
    exact reach_closed hs (of_decide_eq_true hi) hj (of_decide_eq_false hj')

theorem aug_cut (hs : s < n) {k : ℕ}
    (h : t ∈ (reach n r (2 ^ k) s).map Prod.fst) {S : ℕ → Bool}
    (h1 : S s = true) (h2 : S t = false) :
    cut n (aug n s t r k) S + 2 ^ k = cut n r S := by
  have := Grown.cut_pull hs S _ r t reach_tree h
  rw [aug, ite_eq_left h]
  simp only [h1, h2, ind, ite_true, Bool.false_eq_true, ite_false] at this
  push_cast at this
  zify
  linarith

theorem aug_blocked (hs : s < n) {k : ℕ} (h : Blocked n s t r (2 ^ k)) :
    aug n s t r k = r := ite_eq_right (h.not_mem hs)

theorem aug_shift (hs : s < n) (k : ℕ) : Shift n s t (aug n s t r k) r := by
  by_cases h : t ∈ (reach n r (2 ^ k) s).map Prod.fst
  · exact ⟨2 ^ k, fun S h1 h2 => aug_cut hs h h1 h2⟩
  · exact ⟨0, fun S _ _ => by rw [aug, ite_eq_right h]; rfl⟩

theorem foldl_shift (hs : s < n) (l : List ℕ) : ∀ r,
    Shift n s t (l.foldl (aug n s t) r) r := by
  induction l with
  | nil => exact fun r => ⟨0, fun _ _ _ => rfl⟩
  | cons k l ih =>
    intro r
    obtain ⟨d, hd⟩ := ih (aug n s t r k)
    obtain ⟨c, hc⟩ := aug_shift (t := t) (r := r) hs k
    exact ⟨d + c, fun S h1 h2 => by
      rw [List.foldl_cons, ← add_assoc, hd S h1 h2, hc S h1 h2]⟩

theorem cut_term_le {S : ℕ → Bool} {i j : ℕ} (hi : i < n) (hj : j < n)
    (h1 : S i = true) (h2 : S j = false) : at2 r i j ≤ cut n r S := by
  have h3 : (∑ j ∈ Finset.range n, if S i = true ∧ S j = false then at2 r i j else 0)
      ≤ cut n r S := Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range n,
        if S i = true ∧ S j = false then at2 r i j else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
  refine le_trans ?_ h3
  have := Finset.single_le_sum (f := fun j =>
    if S i = true ∧ S j = false then at2 r i j else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
  simpa [h1, h2] using this

theorem cut_le {S : ℕ → Bool} {a : ℕ} (h : ∀ i < n, ∀ j < n, S i = true →
    S j = false → at2 r i j ≤ a) : cut n r S ≤ n * n * a := by
  unfold cut
  calc _ ≤ ∑ _i ∈ Finset.range n, ∑ _j ∈ Finset.range n, a := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
        split
        · next hc => exact h i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hc.1 hc.2
        · exact Nat.zero_le _
    _ = n * n * a := by simp [mul_assoc]

theorem scalePhase (hs : s < n) (k : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x = k) :
    ∀ (r : List (List ℕ)) (S : ℕ → Bool), S s = true → S t = false →
      cut n r S ≤ l.length * 2 ^ k →
      Blocked n s t (l.foldl (aug n s t) r) (2 ^ k) := by
  induction l with
  | nil =>
    intro r S h1 h2 h
    refine ⟨S, h1, h2, fun i hi j hj hi' hj' => ?_⟩
    have := cut_term_le (r := r) hi hj hi' hj'
    have : at2 r i j = 0 := by simp at h; omega
    simp only [List.foldl_nil]
    rw [this]; positivity
  | cons x l ih =>
    intro r S h1 h2 h
    obtain rfl := hl x List.mem_cons_self
    have hl' : ∀ y ∈ l, y = x := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    rw [List.foldl_cons]
    by_cases hc : t ∈ (reach n r (2 ^ x) s).map Prod.fst
    · refine ih hl' _ S h1 h2 ?_
      have := aug_cut hs hc h1 h2
      rw [List.length_cons, add_mul, one_mul] at h
      omega
    · have hb := blocked_of_not_mem hs hc
      rw [aug_blocked hs hb, foldl_fixed]
      · exact hb
      · intro y hy
        rw [hl' y hy]; exact aug_blocked hs hb

theorem residual_blocked (hs : s < n) {K : ℕ} {w : List (List ℕ)}
    (h : Blocked n s t w (2 ^ K)) : Blocked n s t (residual n K w s t) 1 := by
  have main : ∀ j ≤ K, Blocked n s t (((List.range j).flatMap fun k =>
      (List.range (2 * n * n)).map fun _ => K - 1 - k).foldl (aug n s t) w)
      (2 ^ (K - j)) := by
    intro j
    induction j with
    | zero => intro _; simpa using h
    | succ j ih =>
      intro hj
      rw [List.range_succ, List.flatMap_append, List.foldl_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      obtain ⟨S, h1, h2, h3⟩ := ih (by omega)
      have e1 : K - j = (K - 1 - j) + 1 := by omega
      have e2 : K - (j + 1) = K - 1 - j := by omega
      rw [e2]
      refine scalePhase hs _ _ (fun x hx => ?_) _ S h1 h2 ?_
      · simp only [List.mem_map] at hx
        exact hx.choose_spec.2.symm
      · refine le_trans (cut_le (a := 2 ^ (K - j)) fun i hi j hj hi' hj' =>
          (h3 i hi j hj hi' hj').le) ?_
        rw [e1, pow_succ]
        simp only [List.length_map, List.length_range]
        apply le_of_eq; ring
  have := main K le_rfl
  rwa [Nat.sub_self, pow_zero] at this

end augment

theorem minCut_length (n K : ℕ) (w : List (List ℕ)) (s t : ℕ) :
    (minCut n K w s t).length = n := by simp [minCut]

theorem cut_congr {n : ℕ} {w : List (List ℕ)} {S T : ℕ → Bool}
    (h : ∀ i < n, S i = T i) : cut n w S = cut n w T := by
  unfold cut
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [h i (Finset.mem_range.mp hi), h j (Finset.mem_range.mp hj)]

/-- The routine returns a cut of least weight among all sides that contain
`s` and exclude `t`. -/
theorem minCut_spec {n K s t : ℕ} {w : List (List ℕ)} (hs : s < n) (ht : t < n)
    (hst : s ≠ t) (hw : ∀ i < n, ∀ j < n, at2 w i j < 2 ^ K) :
    (minCut n K w s t).getD s false = true ∧
    (minCut n K w s t).getD t false = false ∧
    ∀ S : ℕ → Bool, S s = true → S t = false →
      cut n w (fun v => (minCut n K w s t).getD v false) ≤ cut n w S := by
  have hb : Blocked n s t w (2 ^ K) :=
    ⟨fun v => decide (v = s), by simp, by simpa using hst.symm,
      fun i hi j hj _ _ => hw i hi j hj⟩
  have hb1 := residual_blocked hs hb
  have hget : ∀ v < n, (minCut n K w s t).getD v false =
      decide (v ∈ (reach n (residual n K w s t) 1 s).map Prod.fst) := by
    intro v hv
    simp [minCut, List.getD_eq_getElem?_getD, hv]
  have gs : (minCut n K w s t).getD s false = true := by
    rw [hget s hs]; exact decide_eq_true reach_tree.root_mem
  have gt : (minCut n K w s t).getD t false = false := by
    rw [hget t ht]; exact decide_eq_false (hb1.not_mem hs)
  refine ⟨gs, gt, fun S h1 h2 => ?_⟩
  obtain ⟨d, hd⟩ := foldl_shift (t := t) hs (scales n K) w
  have hz : cut n (residual n K w s t) (fun v => (minCut n K w s t).getD v false) = 0 := by
    have := cut_le (n := n) (r := residual n K w s t) (a := 0)
      (S := fun v => (minCut n K w s t).getD v false) (by
        intro i hi j hj hi' hj'
        rw [hget i hi] at hi'
        rw [hget j hj] at hj'
        have := reach_closed (r := residual n K w s t) hs (of_decide_eq_true hi') hj
          (of_decide_eq_false hj')
        omega)
    simpa using this
  have e1 := hd (fun v => (minCut n K w s t).getD v false) gs gt
  have e2 := hd S h1 h2
  rw [← e1, ← e2]
  change cut n (residual n K w s t) _ + d ≤ _
  rw [hz]
  omega

end ChordalToughnessUnderEdgeDeletions
