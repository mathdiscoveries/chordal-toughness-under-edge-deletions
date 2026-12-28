/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChordalToughnessUnderEdgeDeletions.SolverPoly
public import ChordalToughnessUnderEdgeDeletions.SolverCorrect
public import Mathlib.Order.Sym2

/-! # The algorithms of parts (1) and (2)

For a chordal graph `G` and `F ⊆ E(G)`, relabel to a perfect elimination order, run over the codes
of the branches of `F`, and keep at every point `(p, q)` of the grid a best branch that has a
value, or `none` if there is none. Then read off `τ` and `sc`, and rebuild an optimal cut by
self-reduction when `τ` is finite; the answer for the cut is `none` otherwise. The loop over the
codes takes a number of steps linear in their number and polynomial in the length of the input. -/
@[expose] public section
noncomputable section
namespace ChordalToughnessUnderEdgeDeletions
namespace Solver
open Codec
variable {n : ℕ}

/-! ## The size of the table -/

/-- Every branch stored in the table has a code below `N`, and its two chosen vertices, if it has
them, are below `n`. -/
def Small (n N : ℕ) (t : Tbl) : Prop :=
  ∀ e ∈ t, ∀ w, e.2 = some w → w.1 < N ∧ ∀ y, w.2 = some y → y.1 < n ∧ y.2 < n

theorem small_initT (n N : ℕ) : Small n N (initT n) := by
  intro e he w hw
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 he
  cases hw

theorem small_stepT {x : Data} {N c : ℕ} {t : Tbl} (hc : c < N) (h : Small x.1.val N t) :
    Small x.1.val N (stepT x c t) := by
  intro e he w hw
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
  rcases pick_mem _ _ _ hw with hw | hw
  · exact h y hy w hw
  · have hw := (List.mem_filter.1 hw).1
    unfold cands at hw
    split_ifs at hw
    · rw [List.mem_singleton] at hw
      subst hw
      exact ⟨hc, fun y hy => by cases hy⟩
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hw
      refine ⟨hc, fun y hy => ?_⟩
      cases hy
      exact mem_pairs.1 (List.mem_filter.1 hz).1

theorem size_map_fst_le (t : Tbl) : size (t.map Prod.fst) ≤ size t := by
  induction t with
  | nil => exact le_rfl
  | cons e t ih => simp only [List.map_cons, size_cons, size_prod e]; omega

theorem size_tbl_le {K : ℕ} (t : Tbl) (h : ∀ e ∈ t, size e.2 ≤ K) :
    size t ≤ size (t.map Prod.fst) + t.length * (1 + K) := by
  induction t with
  | nil => simp
  | cons e t ih =>
    have h1 := h e (by simp)
    have h2 := ih fun e he => h e (List.mem_cons_of_mem _ he)
    simp only [List.map_cons, size_cons, List.length_cons, Nat.succ_mul]
    have h3 := size_prod e
    omega

theorem size_wit_le {n N : ℕ} {t : Tbl} (h : Small n N t) :
    ∀ e ∈ t, size e.2 ≤ 7 + size N + 2 * size n := by
  intro e he
  rcases hw : e.2 with _ | ⟨c, _ | ⟨a, b⟩⟩
  · simp only [size_none]; omega
  · have h1 := size_nat_mono (h e he _ hw).1.le
    simp only [size_some, size_pair, size_none] at h1 ⊢; omega
  · obtain ⟨h1, h2⟩ := h e he _ hw
    have h3 := h2 _ rfl
    have h4 := size_nat_mono h1.le
    have h5 := size_nat_mono h3.1.le
    have h6 := size_nat_mono h3.2.le
    simp only [size_some, size_pair] at h4 h5 h6 ⊢; omega

/-! ## The loop over the branches -/

/-- The relabelled data with the order, the number of codes, the next code and the table. -/
abbrev St := (Data × List ℕ) × ℕ × ℕ × Tbl

/-- The state before the first code. -/
def preS (w : List Bool) : St :=
  ((rel (decodeDel w), ord (decodeDel w)), 3 ^ (edges (decodeDel w)).length, 0,
    initT (decodeDel w).1.val)

/-- Work through one code. -/
def stepS (s : St) : St := (s.1, s.2.1, s.2.2.1 + 1, stepT s.1.1 s.2.2.1 s.2.2.2)

/-- Is there a code left? -/
def contS (s : St) : Bool := decide (s.2.2.1 < s.2.1)

/-- Write the answers. -/
def postS (s : St) : List Bool :=
  tauWord (tauO s.1.1 s.2.2.2) ++ scWord (scO s.1.1 s.2.2.2) ++ cutWord (cutO s.1.1 s.1.2 s.2.2.2)

theorem preS_poly : PolyTime preS := by
  have h := decodeDel_polyTime
  exact ((rel_poly h).pair (ord_poly h)).pair
    ((PolyTime.pow (PolyTime.const' 3) (PolyTime.mk_length (edges_poly h))).pair
      ((PolyTime.const' 0).pair (initT_poly h.fst)))

theorem stepS_poly : PolyTime stepS := by
  have h : PolyTime fun s : St => s := PolyTime.id'
  exact h.fst.pair (h.snd.fst.pair ((h.snd.snd.fst.add (PolyTime.const' 1)).pair
    (stepT_poly h.fst.fst h.snd.snd.fst h.snd.snd.snd)))

theorem contS_poly : PolyTime contS := by
  have h : PolyTime fun s : St => s := PolyTime.id'
  exact PolyTime.decide_lt h.snd.snd.fst h.snd.fst

theorem postS_poly : PolyTime postS := by
  have h : PolyTime fun s : St => s := PolyTime.id'
  exact ((tauWord_polyTime.comp' (tauO_poly h.fst.fst h.snd.snd.snd)).append
    (scWord_polyTime.comp' (scO_poly h.fst.fst h.snd.snd.snd))).append
      (cutWord_polyTime.comp' (cutO_poly h.fst.fst h.fst.snd h.snd.snd.snd))

theorem run_succ (x : Data) (i : ℕ) :
    run x (List.range (i + 1)) = stepT x i (run x (List.range i)) := by
  rw [List.range_succ, run_append]

theorem iterate_stepS (d : Data × List ℕ) (N i : ℕ) :
    stepS^[i] (d, N, 0, initT d.1.1.val) = (d, N, i, run d.1 (List.range i)) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, run_succ]; rfl

theorem small_run (x : Data) {N : ℕ} : ∀ i ≤ N, Small x.1.val N (run x (List.range i)) := by
  intro i
  induction i with
  | zero => intro _; exact small_initT _ _
  | succ i ih => intro h; rw [run_succ]; exact small_stepT h (ih (by omega))

theorem map_fst_run (x : Data) (i : ℕ) :
    (run x (List.range i)).map Prod.fst = (initT x.1.val).map Prod.fst := by
  induction i with
  | zero => rfl
  | succ i ih => rw [run_succ, map_fst_stepT, ih]

theorem size_run_le (x : Data) {N i : ℕ} (h : i ≤ N) :
    size (run x (List.range i)) ≤
      size (initT x.1.val) * (9 + size N + 2 * size x.1.val) := by
  have h1 := size_tbl_le _ (size_wit_le (small_run x i h))
  have h2 := size_map_fst_le (initT x.1.val)
  have h3 : (run x (List.range i)).length = (initT x.1.val).length := by
    simpa using congrArg List.length (map_fst_run x i)
  have h4 := length_le_size (initT x.1.val)
  rw [map_fst_run, h3] at h1
  calc _ ≤ size (initT x.1.val) + size (initT x.1.val) * (1 + (7 + size N + 2 * size x.1.val)) :=
        h1.trans (Nat.add_le_add h2 (Nat.mul_le_mul_right _ h4.le))
    _ = _ := by ring

/-- The states of the loop have polynomial size. -/
theorem size_state_le : ∃ B : Polynomial ℕ, ∀ w : List Bool,
    ∀ i ≤ 3 ^ (edges (decodeDel w)).length, size (stepS^[i] (preS w)) ≤ B.eval w.length := by
  obtain ⟨q1, h1⟩ := preS_poly.size_le
  obtain ⟨q2, h2⟩ := (decodeDel_polyTime.fst.val).size_le
  refine ⟨(2 * q1 + q1 * (9 + q1 + 2 * q2)).comp (6 * .X + 1), fun w i hi => ?_⟩
  have e1 := h1 w
  have e2 := h2 w
  have e3 := size_run_le (rel (decodeDel w)) hi
  have e4 := size_nat_mono hi
  have e5 : preS w = ((rel (decodeDel w), ord (decodeDel w)),
    3 ^ (edges (decodeDel w)).length, 0, initT (rel (decodeDel w)).1.val) := rfl
  have e6 : size (rel (decodeDel w)).1.val = size (decodeDel w).1.val := rfl
  rw [size_word] at e1 e2
  rw [e5, iterate_stepS]
  rw [e5] at e1
  rw [e6] at e3
  simp only [size_pair, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one] at e1 e2 ⊢
  generalize Polynomial.eval (6 * w.length + 1) q1 = A at *
  generalize Polynomial.eval (6 * w.length + 1) q2 = C at *
  have e7 : size (initT (rel (decodeDel w)).1.val) *
      (9 + size (3 ^ (edges (decodeDel w)).length) + 2 * size (decodeDel w).1.val) ≤
      A * (9 + A + 2 * C) := Nat.mul_le_mul (by omega) (by omega)
  omega

end Solver

open Solver Codec
variable {n : ℕ}

/-! ## Graphs with at most one deleted edge -/

/-- The toughness of a chordal graph (`none` is infinity). -/
@[irreducible] def tauAlg (x : Unary × List (List Bool)) : Option ℚ :=
  let y : Data := rel (x.1, x.2, tab x.1.val fun _ _ => false)
  tauO y (run y [0, 1, 2])

theorem data_none (G : SimpleGraph (Fin n)) :
    ((Unary.mk n, adjTable G, tab n fun _ _ => false) : Data) =
      (Unary.mk n, adjTable G, pairTable (∅ : Finset (Sym2 (Fin n)))) := by
  rw [tab_eq_pairTable (∅ : Finset (Sym2 (Fin n))) (f := fun _ _ => false) (by simp)]

theorem run_spec_none {G : SimpleGraph (Fin n)} (hG : Chordal G) :
    let y : Data := (Unary.mk n, adjTable G, tab n fun _ _ => false)
    scO (rel y) (run (rel y) [0, 1, 2]) = sc G ∧ tauO (rel y) (run (rel y) [0, 1, 2]) = tau G ∧
      ∃ S : Option (Finset (Fin n)), OptimalCut G S ∧
        cutO (rel y) (ord y) (run (rel y) [0, 1, 2]) = S.map mask := by
  have h := run_spec (F := ∅) hG (by simp) [0, 1, 2] fun c hc => by
    have : c = 0 := by simpa using hc
    simp [this]
  rw [del_empty, ← data_none] at h
  exact h

theorem tauAlg_spec {n : ℕ} {G : SimpleGraph (Fin n)} (hG : Chordal G) :
    (tauAlg (Unary.mk n, adjTable G) : WithTop ℚ) = tau G := by
  unfold tauAlg
  exact (run_spec_none hG).2.1

theorem none_poly : PolyTime fun x : Unary × List (List Bool) =>
    ((x.1, x.2, tab x.1.val fun _ _ => false) : Data) :=
  PolyTime.id'.fst.pair (PolyTime.id'.snd.pair
    (tab_poly (n := fun x : Unary × List (List Bool) => x.1) (f := fun _ _ _ => false)
      PolyTime.id'.fst (PolyTime.const' false)))

theorem tauAlg_polyTime : PolyTime tauAlg := by
  unfold tauAlg
  exact tauO_poly (rel_poly none_poly) (run_poly (rel_poly none_poly))

/-- The toughness of `G - uv` for a chordal graph `G` and an edge `uv` of `G`. -/
@[irreducible] def tauEdgeAlg (x : Unary × List (List Bool) × ℕ × ℕ) : Option ℚ :=
  let y : Data := rel (x.1, x.2.1, tab x.1.val fun a b =>
    (decide (a = x.2.2.1) && decide (b = x.2.2.2)) ||
      (decide (a = x.2.2.2) && decide (b = x.2.2.1)))
  tauO y (run y [0, 1, 2])

theorem tauEdgeAlg_spec {n : ℕ} {G : SimpleGraph (Fin n)} (hG : Chordal G) {u v : Fin n}
    (huv : G.Adj u v) :
    (tauEdgeAlg (Unary.mk n, adjTable G, (u : ℕ), (v : ℕ)) : WithTop ℚ) =
      tau (del G {s(u, v)}) := by
  have h := (run_spec (F := {s(u, v)}) hG (by simpa using huv) [0, 1, 2] fun c hc => by
    have : c < 3 := by simpa using hc
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega).2.1
  rw [← tab_eq_pairTable ({s(u, v)} : Finset (Sym2 (Fin n)))
    (f := fun a b => (decide (a = (u : ℕ)) && decide (b = (v : ℕ))) ||
      (decide (a = (v : ℕ)) && decide (b = (u : ℕ))))
    (by intro a b; simp [Fin.ext_iff])] at h
  unfold tauEdgeAlg
  exact h

theorem tauEdgeAlg_polyTime : PolyTime tauEdgeAlg := by
  have h : PolyTime fun x : Unary × List (List Bool) × ℕ × ℕ => ((x.1, x.2.1,
      tab x.1.val fun a b => (decide (a = x.2.2.1) && decide (b = x.2.2.2)) ||
        (decide (a = x.2.2.2) && decide (b = x.2.2.1))) : Data) :=
    PolyTime.id'.fst.pair (PolyTime.id'.snd.fst.pair
      (tab_poly (n := fun x : Unary × List (List Bool) × ℕ × ℕ => x.1)
        (f := fun x a b => (decide (a = x.2.2.1) && decide (b = x.2.2.2)) ||
          (decide (a = x.2.2.2) && decide (b = x.2.2.1)))
        PolyTime.id'.fst (by fun_prop)))
  unfold tauEdgeAlg
  exact tauO_poly (rel_poly h) (run_poly (rel_poly h))

/-! ## The two theorems -/

theorem SolvesWithin.mono {α : Type} {enc : α → List Bool} {P : α → Prop}
    {R : α → List Bool → Prop} {T T' : α → ℕ} (h : SolvesWithin enc P R T)
    (hT : ∀ a, P a → T a ≤ T' a) : SolvesWithin enc P R T' := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M, fun a ha => ?_⟩
  obtain ⟨y, hy, ⟨h⟩⟩ := hM a ha
  exact ⟨y, hy, ⟨⟨h.toEvalsTo, h.steps_le_m.trans (hT a ha)⟩⟩⟩

theorem length_encGraph (Γ : FinGraph) : (encGraph Γ).length = Γ.n + 1 + Γ.n * Γ.n := by
  rw [encGraph, rows_adj, List.length_append, List.length_cons,
    length_flatten _ (row_adjTable _), length_adjTable, List.length_replicate]
  ring

theorem length_encDel (x : Deletion) :
    (encDel x).length = x.n + 1 + x.n * x.n + x.n * x.n := by
  rw [encDel, List.length_append, length_encGraph, rows_pair,
    length_flatten _ (row_pairTable _), length_pairTable]

theorem chordal_deletion_algorithm_of : ∃ C k : ℕ, SolvesWithin encDel
    (fun x => Chordal x.graph ∧ (x.F : Set (Sym2 (Fin x.n))) ⊆ x.graph.edgeSet)
    (fun x y => ∃ S, OptimalCut (del x.graph x.F) S ∧
      y = tauCode (tau (del x.graph x.F)) ++ scCode (sc (del x.graph x.F)) ++ cutCode S)
    (fun x => C * 2 ^ (3 * x.F.card) * (x.n + 1) ^ k) := by
  obtain ⟨B, hB⟩ := size_state_le
  have key := solvesWithin_loop (enc := encDel)
    (P := fun x => Chordal x.graph ∧ (x.F : Set (Sym2 (Fin x.n))) ⊆ x.graph.edgeSet)
    (R := fun x y => ∃ S, OptimalCut (del x.graph x.F) S ∧
      y = tauCode (tau (del x.graph x.F)) ++ scCode (sc (del x.graph x.F)) ++ cutCode S)
    preS_poly stepS_poly contS_poly postS_poly (fun x => 3 ^ x.F.card) B ?_ ?_ ?_
  · obtain ⟨C, k, h⟩ := key
    refine ⟨C * 2 * 2 ^ k, 2 * k, h.mono fun x _ => ?_⟩
    have h1 : 3 ^ x.F.card + 1 ≤ 2 * 2 ^ (3 * x.F.card) := by
      have h2 : 3 ^ x.F.card ≤ 8 ^ x.F.card := Nat.pow_le_pow_left (by norm_num) _
      have h3 : 1 ≤ 8 ^ x.F.card := Nat.one_le_pow _ _ (by norm_num)
      have h4 : 2 ^ (3 * x.F.card) = 8 ^ x.F.card := by rw [pow_mul]; norm_num
      omega
    have h2 : (encDel x).length + 1 ≤ 2 * (x.n + 1) ^ 2 := by
      rw [length_encDel]; nlinarith
    calc C * (3 ^ x.F.card + 1) * ((encDel x).length + 1) ^ k
        ≤ C * (2 * 2 ^ (3 * x.F.card)) * (2 * (x.n + 1) ^ 2) ^ k :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) (Nat.pow_le_pow_left h2 _)
      _ = C * 2 * 2 ^ k * 2 ^ (3 * x.F.card) * (x.n + 1) ^ (2 * k) := by
          rw [mul_pow, ← pow_mul]; ring
  · rintro x ⟨-, hF⟩ i
    have e := iterate_stepS (rel (decodeDel (encDel x)), ord (decodeDel (encDel x)))
      (3 ^ (edges (decodeDel (encDel x))).length) i
    change contS (stepS^[i] ((rel (decodeDel (encDel x)), ord (decodeDel (encDel x))),
      3 ^ (edges (decodeDel (encDel x))).length, 0, _)) = true ↔ _
    rw [show initT (decodeDel (encDel x)).1.val =
      initT (rel (decodeDel (encDel x)), ord (decodeDel (encDel x))).1.1.val from rfl, e,
      decodeDel_enc, length_edges hF]
    simp [contS]
  · rintro x ⟨-, hF⟩ i hi
    refine hB _ i ?_
    rw [decodeDel_enc, length_edges hF]
    exact hi
  · rintro x ⟨hG, hF⟩
    obtain ⟨h1, h2, S, hS, h3⟩ := run_spec hG hF (List.range (3 ^ x.F.card))
      fun c hc => List.mem_range.2 hc
    refine ⟨S, hS, ?_⟩
    have e := iterate_stepS (rel (decodeDel (encDel x)), ord (decodeDel (encDel x)))
      (3 ^ (edges (decodeDel (encDel x))).length) (3 ^ x.F.card)
    have e2 : preS (encDel x) = ((rel (decodeDel (encDel x)), ord (decodeDel (encDel x))),
      3 ^ (edges (decodeDel (encDel x))).length, 0,
      initT (rel (decodeDel (encDel x)), ord (decodeDel (encDel x))).1.1.val) := rfl
    rw [e2, e, decodeDel_enc]
    simp only [postS]
    rw [h3, cutWord_eq, tauWord_eq, scWord_eq, h1, h2]

/-- The output of the machine of part (2). -/
def polyWord (w : List Bool) : List Bool :=
  let x := decodeGraph w
  let y : Data := (x.1, x.2, tab x.1.val fun _ _ => false)
  let t := run (rel y) [0, 1, 2]
  tauWord (tauO (rel y) t) ++ cutWord (cutO (rel y) (ord y) t) ++ scWord (scO (rel y) t) ++
    (tab x.1.val fun a b => ent x.2 a b &&
      decide (tauEdgeAlg (x.1, x.2, a, b) = tauAlg x)).flatten

theorem polyWord_poly : PolyTime polyWord := by
  have h := decodeGraph_polyTime
  have hy := none_poly.comp' h
  have hr := rel_poly hy
  have ht := run_poly hr
  have hx : PolyTime fun p : List Bool × ℕ × ℕ => decodeGraph p.1 := h.comp' PolyTime.id'.fst
  have h1 : PolyTime fun p : List Bool × ℕ × ℕ =>
      tauEdgeAlg ((decodeGraph p.1).1, (decodeGraph p.1).2, p.2.1, p.2.2) :=
    tauEdgeAlg_polyTime.comp' (hx.fst.pair (hx.snd.pair PolyTime.id'.snd))
  have h2 : PolyTime fun p : List Bool × ℕ × ℕ => tauAlg (decodeGraph p.1) :=
    tauAlg_polyTime.comp' hx
  refine (((tauWord_polyTime.comp' (tauO_poly hr ht)).append
    (cutWord_polyTime.comp' (cutO_poly hr (ord_poly hy) ht))).append
      (scWord_polyTime.comp' (scO_poly hr ht))).append (PolyTime.flatten
        (tab_poly (n := fun w => (decodeGraph w).1)
          (f := fun w a b => ent (decodeGraph w).2 a b &&
            decide (tauEdgeAlg ((decodeGraph w).1, (decodeGraph w).2, a, b) =
              tauAlg (decodeGraph w))) h.fst ?_))
  exact (ent_poly hx.snd PolyTime.id'.snd.fst PolyTime.id'.snd.snd).and (h1.decide_eq h2)

theorem rows_eq_tab {f : ℕ → ℕ → Bool} {p : Fin n → Fin n → Prop}
    (h : ∀ u v : Fin n, f u v = true ↔ p u v) : (tab n f).flatten = rows p := by
  unfold rows
  rw [List.flatMap_def]
  refine congrArg List.flatten ?_
  unfold tab
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < n := by simpa using h1
  simp only [List.getElem_map, List.getElem_range]
  refine List.ext_getElem (by simp) fun j h3 h4 => ?_
  have hj : j < n := by simpa using h3
  simp only [List.getElem_map, List.getElem_range]
  rw [Bool.eq_iff_iff]
  simpa using h ⟨i, hi⟩ ⟨j, hj⟩

theorem chordal_polynomial_of : ∃ C k : ℕ, SolvesWithin encGraph (fun Γ => Chordal Γ.graph)
    (fun Γ y => ∃ S, OptimalCut Γ.graph S ∧
      y = tauCode (tau Γ.graph) ++ cutCode S ++ scCode (sc Γ.graph) ++
        rows fun u v => Γ.graph.Adj u v ∧ tau (del Γ.graph {s(u, v)}) = tau Γ.graph)
    (fun Γ => C * (Γ.n + 1) ^ k) := by
  have key := solvesWithin_of_word (enc := encGraph) (P := fun Γ => Chordal Γ.graph)
    (R := fun Γ y => ∃ S, OptimalCut Γ.graph S ∧
      y = tauCode (tau Γ.graph) ++ cutCode S ++ scCode (sc Γ.graph) ++
        rows fun u v => Γ.graph.Adj u v ∧ tau (del Γ.graph {s(u, v)}) = tau Γ.graph)
    polyWord_poly ?_
  · obtain ⟨C, k, h⟩ := key
    refine ⟨C * 2 ^ k, 2 * k, h.mono fun Γ _ => ?_⟩
    have h2 : (encGraph Γ).length + 1 ≤ 2 * (Γ.n + 1) ^ 2 := by
      rw [length_encGraph]; nlinarith
    calc C * ((encGraph Γ).length + 1) ^ k ≤ C * (2 * (Γ.n + 1) ^ 2) ^ k :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
      _ = C * 2 ^ k * (Γ.n + 1) ^ (2 * k) := by rw [mul_pow, ← pow_mul]; ring
  · intro Γ hG
    obtain ⟨h1, h2, S, hS, h3⟩ := run_spec_none hG
    refine ⟨S, hS, ?_⟩
    have h4 : (tab Γ.n fun a b => ent (adjTable Γ.graph) a b &&
        decide (tauEdgeAlg (Unary.mk Γ.n, adjTable Γ.graph, a, b) =
          tauAlg (Unary.mk Γ.n, adjTable Γ.graph))).flatten =
        rows fun u v => Γ.graph.Adj u v ∧ tau (del Γ.graph {s(u, v)}) = tau Γ.graph := by
      refine rows_eq_tab fun u v => ?_
      rw [Bool.and_eq_true, decide_eq_true_iff]
      rw [show ent (adjTable Γ.graph) u v = true ↔ Γ.graph.Adj u v from
        Algo.adj_adjTable Γ.graph u v]
      refine and_congr_right fun huv => ?_
      rw [← tauEdgeAlg_spec hG huv, ← tauAlg_spec hG]
      exact Iff.rfl
    simp only [polyWord, decodeGraph_enc]
    rw [h3, cutWord_eq, tauWord_eq, scWord_eq, h1, h2, h4]

end ChordalToughnessUnderEdgeDeletions
