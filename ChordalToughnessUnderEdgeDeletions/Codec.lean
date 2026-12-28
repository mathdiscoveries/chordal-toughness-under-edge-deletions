/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChordalToughnessUnderEdgeDeletions.Shared
public import ChordalToughnessUnderEdgeDeletions.Arith

/-! # Reading instances and writing answers

Polynomial-time maps between the bit strings of the statement and the data of the algorithms:
the number of vertices in unary, adjacency tables, tables of edge sets and bits of vertex sets. -/
@[expose] public section
namespace ChordalToughnessUnderEdgeDeletions

namespace Codec

/-- Number of leading ones. -/
def lead (w : List Bool) : ℕ := w.foldr (fun b n => bif b then n + 1 else 0) 0

/-- The first `n` blocks of `n` bits. -/
def chop (n : ℕ) (r : List Bool) : List (List Bool) :=
  (List.range n).map fun i => (r.drop (i * n)).take n

/-- One step of splitting a pair word. The two flags say that the first word has ended and that
the next bit belongs to it; both words are collected in reverse order. -/
def splitStep (s : (Bool × Bool) × List Bool × List Bool) (b : Bool) :
    (Bool × Bool) × List Bool × List Bool :=
  bif s.1.1 then (s.1, s.2.1, b :: s.2.2) else
    bif s.1.2 then ((false, false), b :: s.2.1, s.2.2) else ((!b, b), s.2)

theorem lead_replicate (k : ℕ) (r : List Bool) :
    lead (List.replicate k true ++ false :: r) = k := by
  induction k with
  | zero => simp [lead]
  | succ k ih => simpa [lead, List.replicate_succ] using ih

theorem lead_le (w : List Bool) : lead w ≤ w.length := by
  induction w with
  | nil => simp [lead]
  | cons b w ih => cases b <;> simp_all [lead]

theorem drop_lead (k : ℕ) (r : List Bool) :
    (List.replicate k true ++ false :: r).drop (k + 1) = r := by
  rw [← List.drop_drop, List.drop_left' (by simp)]; rfl

theorem length_flatten {n : ℕ} (T : List (List Bool)) (h : ∀ l ∈ T, l.length = n) :
    T.flatten.length = T.length * n := by
  induction T with
  | nil => simp
  | cons l T ih =>
    rw [List.flatten_cons, List.length_append, h l (by simp), ih fun m hm => h m (by simp [hm]),
      List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem block_flatten {n : ℕ} (r : List Bool) (T : List (List Bool)) :
    (∀ l ∈ T, l.length = n) → ∀ i (hi : i < T.length),
      ((T.flatten ++ r).drop (i * n)).take n = T[i] := by
  induction T with
  | nil => intro _ i hi; simp at hi
  | cons l T ih =>
    intro h i hi
    have hl := h l (by simp)
    rw [List.flatten_cons, List.append_assoc]
    cases i with
    | zero => simpa using List.take_left' hl
    | succ i =>
      rw [Nat.succ_mul, Nat.add_comm, ← List.drop_drop, List.drop_left' hl]
      exact ih (fun m hm => h m (by simp [hm])) i (by simpa using hi)

theorem chop_flatten {n : ℕ} (r : List Bool) {T : List (List Bool)} (h0 : T.length = n)
    (h : ∀ l ∈ T, l.length = n) : chop n (T.flatten ++ r) = T := by
  refine List.ext_getElem (by simp [chop, h0]) fun i h1 h2 => ?_
  simp only [chop, List.getElem_map, List.getElem_range]
  exact block_flatten r T h i h2

theorem drop_flatten {n : ℕ} (r : List Bool) {T : List (List Bool)} (h0 : T.length = n)
    (h : ∀ l ∈ T, l.length = n) : (T.flatten ++ r).drop (n * n) = r :=
  List.drop_left' (by rw [length_flatten T h, h0])

theorem foldl_splitStep_fst (x : List Bool) : ∀ xs cs : List Bool,
    (x.flatMap fun b => [true, b]).foldl splitStep ((false, false), xs, cs) =
      ((false, false), x.reverse ++ xs, cs) := by
  induction x with
  | nil => intro xs cs; rfl
  | cons b x ih =>
    intro xs cs
    rw [List.flatMap_cons, List.foldl_append]
    refine (ih (b :: xs) cs).trans ?_
    simp

theorem foldl_splitStep_snd (c : List Bool) : ∀ xs cs : List Bool,
    c.foldl splitStep ((true, false), xs, cs) = ((true, false), xs, c.reverse ++ cs) := by
  induction c with
  | nil => intro xs cs; rfl
  | cons b c ih =>
    intro xs cs
    rw [List.foldl_cons]
    refine (ih xs (b :: cs)).trans ?_
    simp

@[fun_prop]
theorem polyTime_lead : PolyTime lead :=
  PolyTime.foldr (l := fun w : List Bool => w) (i := fun _ => 0)
    (g := fun _ b n => bif b then n + 1 else 0) (by fun_prop) (by fun_prop) (by fun_prop) 7
    fun a x s => by
      have h := size_add_le s 1
      have h1 : size (1 : ℕ) = 7 := rfl
      have h0 : size (0 : ℕ) = 1 := rfl
      cases x <;> simp <;> omega

@[fun_prop]
theorem polyTime_mk_lead : PolyTime fun w => Unary.mk (lead w) :=
  (PolyTime.mk_min (f := lead) (g := List.length) polyTime_lead
    (PolyTime.mk_length PolyTime.id')).congr fun w => by rw [min_eq_left (lead_le w)]

theorem polyTime_chop {α : Type*} [Enc α] {n : α → ℕ} {r : α → List Bool}
    (hn : PolyTime fun a => Unary.mk (n a)) (hr : PolyTime r) :
    PolyTime fun a => chop (n a) (r a) := by
  have hv : PolyTime n := hn.val
  have h : PolyTime fun p : α × ℕ => ((r p.1).drop (p.2 * n p.1)).take (n p.1) := by fun_prop
  exact hn.range.map (f := fun a i => ((r a).drop (i * n a)).take (n a)) h

theorem polyTime_natCode {α : Type*} [Enc α] {f : α → ℕ} (hf : PolyTime f) :
    PolyTime fun a => natCode (f a) := by
  have h := PolyTime.replicate (PolyTime.mk_length hf.bits) (PolyTime.const' true)
  exact (h.append (PolyTime.const' [false])).append hf.bits

variable {n : ℕ}

theorem rows_adj (G : SimpleGraph (Fin n)) : rows G.Adj = (adjTable G).flatten := by
  unfold rows adjTable
  rw [List.flatMap_def]

theorem rows_pair (F : Finset (Sym2 (Fin n))) :
    (rows fun u v => s(u, v) ∈ F) = (pairTable F).flatten := by
  unfold rows pairTable
  rw [List.flatMap_def]
  refine congrArg List.flatten (List.map_congr_left fun u _ => List.map_congr_left fun v _ => ?_)
  exact decide_eq_decide.2 Iff.rfl

theorem marks_mask (S : Finset (Fin n)) : marks (· ∈ S) = mask S :=
  List.map_congr_left fun _ _ => decide_eq_decide.2 Iff.rfl

theorem length_adjTable (G : SimpleGraph (Fin n)) : (adjTable G).length = n := by
  simp [adjTable]

theorem length_pairTable (F : Finset (Sym2 (Fin n))) : (pairTable F).length = n := by
  simp [pairTable]

theorem length_mask (S : Finset (Fin n)) : (mask S).length = n := by simp [mask]

theorem row_adjTable (G : SimpleGraph (Fin n)) : ∀ l ∈ adjTable G, l.length = n := by
  intro l hl
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 hl
  simp

theorem row_pairTable (F : Finset (Sym2 (Fin n))) : ∀ l ∈ pairTable F, l.length = n := by
  intro l hl
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 hl
  simp

theorem encGraph_eq (G : SimpleGraph (Fin n)) (r : List Bool) : encGraph ⟨n, G⟩ ++ r =
    List.replicate n true ++ false :: ((adjTable G).flatten ++ r) := by
  simp only [encGraph, rows_adj, List.append_assoc, List.cons_append]

end Codec

open Codec

/-- Read a graph. -/
def decodeGraph (w : List Bool) : Unary × List (List Bool) :=
  (Unary.mk (lead w), chop (lead w) (w.drop (lead w + 1)))

theorem decodeGraph_enc (Γ : FinGraph) :
    decodeGraph (encGraph Γ) = (Unary.mk Γ.n, adjTable Γ.graph) := by
  obtain ⟨n, G⟩ := Γ
  have h := encGraph_eq G []
  simp only [List.append_nil] at h
  rw [h, decodeGraph, lead_replicate, drop_lead]
  have h1 := chop_flatten [] (length_adjTable G) (row_adjTable G)
  rw [List.append_nil] at h1
  rw [h1]

theorem decodeGraph_polyTime : PolyTime decodeGraph := by
  exact polyTime_mk_lead.pair (polyTime_chop polyTime_mk_lead (by fun_prop))

/-- Read an instance of PRESERVE. -/
def decodeDel (w : List Bool) : Unary × List (List Bool) × List (List Bool) :=
  (Unary.mk (lead w), chop (lead w) (w.drop (lead w + 1)),
    chop (lead w) ((w.drop (lead w + 1)).drop (lead w * lead w)))

theorem decodeDel_enc (x : Deletion) :
    decodeDel (encDel x) = (Unary.mk x.n, adjTable x.graph, pairTable x.F) := by
  obtain ⟨n, G, F⟩ := x
  have h1 := chop_flatten [] (length_pairTable F) (row_pairTable F)
  rw [List.append_nil] at h1
  simp only [encDel, encGraph_eq, rows_pair, decodeDel, lead_replicate, drop_lead,
    chop_flatten _ (length_adjTable G) (row_adjTable G),
    drop_flatten _ (length_adjTable G) (row_adjTable G), h1]

theorem decodeDel_polyTime : PolyTime decodeDel := by
  exact polyTime_mk_lead.pair ((polyTime_chop polyTime_mk_lead (by fun_prop)).pair
    (polyTime_chop polyTime_mk_lead (by fun_prop)))

/-- Read a triple. -/
def decodeTriple (w : List Bool) : Unary × List (List Bool) × List Bool × List (List Bool) :=
  (Unary.mk (lead w), chop (lead w) (w.drop (lead w + 1)),
    ((w.drop (lead w + 1)).drop (lead w * lead w)).take (lead w),
    chop (lead w) (((w.drop (lead w + 1)).drop (lead w * lead w)).drop (lead w)))

theorem decodeTriple_enc (x : Triple) :
    decodeTriple (encTriple x) = (Unary.mk x.n, adjTable x.graph, mask x.K, pairTable x.F) := by
  obtain ⟨n, G, K, F⟩ := x
  have h1 := chop_flatten [] (length_pairTable F) (row_pairTable F)
  rw [List.append_nil] at h1
  simp only [encTriple, List.append_assoc, List.cons_append, encGraph_eq, rows_pair, marks_mask,
    decodeTriple, lead_replicate, drop_lead, chop_flatten _ (length_adjTable G) (row_adjTable G),
    drop_flatten _ (length_adjTable G) (row_adjTable G), List.take_left' (length_mask K),
    List.drop_left' (length_mask K), h1]

theorem decodeTriple_polyTime : PolyTime decodeTriple := by
  exact polyTime_mk_lead.pair ((polyTime_chop polyTime_mk_lead (by fun_prop)).pair
    (PolyTime.pair (by fun_prop) (polyTime_chop polyTime_mk_lead (by fun_prop))))

/-- Split a pair word. -/
def unpair (w : List Bool) : List Bool × List Bool :=
  let s := w.foldl splitStep ((false, false), [], [])
  (s.2.1.reverse, s.2.2.reverse)

theorem unpair_pairCode (x c : List Bool) : unpair (pairCode x c) = (x, c) := by
  have h : (pairCode x c).foldl splitStep ((false, false), [], []) =
      ((true, false), x.reverse, c.reverse) := by
    rw [pairCode, List.foldl_append, foldl_splitStep_fst, List.foldl_cons]
    refine (foldl_splitStep_snd c _ _).trans ?_
    simp
  simp only [unpair, h, List.reverse_reverse]

theorem unpair_polyTime : PolyTime unpair := by
  have h : PolyTime fun w : List Bool => w.foldl splitStep ((false, false), [], []) :=
    PolyTime.foldl (g := fun _ s b => splitStep s b) (l := fun w : List Bool => w)
      (i := fun _ => ((false, false), [], [])) (by unfold splitStep; fun_prop) (by fun_prop)
      (by fun_prop) 6 fun a s b => by
        obtain ⟨⟨d, e⟩, xs, cs⟩ := s
        cases d <;> cases e <;> simp [splitStep] <;> omega
  exact h.snd.fst.reverse.pair h.snd.snd.reverse

/-- Write a graph. -/
def encodeGraph (x : Unary × List (List Bool)) : List Bool :=
  List.replicate x.1.val true ++ false :: x.2.flatten

theorem encodeGraph_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    encodeGraph (Unary.mk n, adjTable G) = encGraph ⟨n, G⟩ := by
  have h := encGraph_eq G []
  simp only [List.append_nil] at h
  exact h.symm

theorem encodeGraph_polyTime : PolyTime encodeGraph := by
  unfold encodeGraph; fun_prop

/-- Write an instance of PRESERVE. -/
def encodeDel (x : Unary × List (List Bool) × List (List Bool)) : List Bool :=
  List.replicate x.1.val true ++ false :: (x.2.1.flatten ++ x.2.2.flatten)

theorem encodeDel_eq {n : ℕ} (G : SimpleGraph (Fin n)) (F : Finset (Sym2 (Fin n))) :
    encodeDel (Unary.mk n, adjTable G, pairTable F) = encDel ⟨n, G, F⟩ := by
  simp only [encodeDel, encDel, encGraph_eq, rows_pair]

theorem encodeDel_polyTime : PolyTime encodeDel := by
  unfold encodeDel; fun_prop

/-- Write a triple. -/
def encodeTriple (x : Unary × List (List Bool) × List Bool × List (List Bool)) : List Bool :=
  List.replicate x.1.val true ++ false :: (x.2.1.flatten ++ (x.2.2.1 ++ x.2.2.2.flatten))

theorem encodeTriple_eq {n : ℕ} (G : SimpleGraph (Fin n)) (K : Finset (Fin n))
    (F : Finset (Sym2 (Fin n))) :
    encodeTriple (Unary.mk n, adjTable G, mask K, pairTable F) = encTriple ⟨n, G, K, F⟩ := by
  simp only [encodeTriple, encTriple, List.append_assoc, List.cons_append, encGraph_eq,
    rows_pair, marks_mask]

theorem encodeTriple_polyTime : PolyTime encodeTriple := by
  unfold encodeTriple; fun_prop

/-- Write a toughness value (`none` is infinity). -/
def tauWord (o : Option ℚ) : List Bool :=
  match o with
  | none => [false]
  | some q => true :: ratCode q

theorem tauWord_eq (o : Option ℚ) : tauWord o = tauCode (o : WithTop ℚ) := by
  cases o <;> rfl

theorem tauWord_polyTime : PolyTime tauWord := by
  have h : PolyTime fun p : Option ℚ × ℚ => true :: ratCode p.2 := by
    have h1 : PolyTime fun p : Option ℚ × ℚ => [decide (p.2.num < 0)] := by fun_prop
    exact (PolyTime.const' true).cons ((h1.append (polyTime_natCode (by fun_prop))).append
      (polyTime_natCode (by fun_prop)))
  exact (PolyTime.optionCase (g := fun _ q => true :: ratCode q) PolyTime.id'
    (PolyTime.const' [false]) h).congr fun o => by cases o <;> rfl

/-- Write a scattering number (`none` is minus infinity). -/
def scWord (o : Option ℤ) : List Bool :=
  match o with
  | none => [false]
  | some z => true :: intCode z

theorem scWord_eq (o : Option ℤ) : scWord o = scCode (o : WithBot ℤ) := by
  cases o <;> rfl

theorem scWord_polyTime : PolyTime scWord := by
  have h : PolyTime fun p : Option ℤ × ℤ => true :: intCode p.2 := by
    have h1 : PolyTime fun p : Option ℤ × ℤ => [decide (p.2 < 0)] := by fun_prop
    exact (PolyTime.const' true).cons (h1.append (polyTime_natCode (by fun_prop)))
  exact (PolyTime.optionCase (g := fun _ z => true :: intCode z) PolyTime.id'
    (PolyTime.const' [false]) h).congr fun o => by cases o <;> rfl

/-- Write an optional vertex set given by its bits. -/
def cutWord (o : Option (List Bool)) : List Bool :=
  match o with
  | none => [false]
  | some l => true :: l

theorem cutWord_eq {n : ℕ} (o : Option (Finset (Fin n))) :
    cutWord (o.map mask) = cutCode o := by
  cases o with
  | none => rfl
  | some T => exact congrArg (List.cons true) (marks_mask T).symm

theorem cutWord_polyTime : PolyTime cutWord := by
  exact (PolyTime.optionCase (g := fun _ l => true :: l) PolyTime.id'
    (PolyTime.const' [false]) (by fun_prop)).congr fun o => by cases o <;> rfl

/-- The table of a relation, written row by row. -/
theorem rows_eq {n : ℕ} (p : Fin n → Fin n → Prop) [DecidableRel p] :
    rows p = ((List.finRange n).map fun u => (List.finRange n).map fun v => decide (p u v)).flatten
    := by
  unfold rows
  rw [List.flatMap_def]
  exact congrArg List.flatten (List.map_congr_left fun u _ => List.map_congr_left fun v _ =>
    decide_eq_decide.2 Iff.rfl)

/-- The bits of a vertex set. -/
theorem marks_eq {n : ℕ} (S : Finset (Fin n)) : marks (· ∈ S) = mask S := by
  exact marks_mask S

end ChordalToughnessUnderEdgeDeletions
