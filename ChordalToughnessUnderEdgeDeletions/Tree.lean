/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChordalToughnessUnderEdgeDeletions.Stack
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

/-! # Binary trees as data, and the primitive polynomial-time closures

Every value is encoded as a binary tree with a prefix code on stack `0`.
`PolyTime f` says that one stack program turns the code of `a` into the
code of `f a`, for every rest of every stack, in polynomial time.  The
arbitrary rest makes composition and pairing immediate.  This file proves
the closures that need their own program: composition, constants, pairs,
tree destructors, branching, list folds, and conversion to raw words.

Adapted from the package `DynamicFlows` by the same author (Apache-2.0). -/
@[expose] public section
noncomputable section
open Function
namespace ChordalToughnessUnderEdgeDeletions

/-- Binary trees, the universal data type. -/
inductive Tree
  | nil
  | cons (a b : Tree)

namespace Tree

/-- Prefix code of a tree. -/
def code : Tree → List Bool
  | nil => [false]
  | cons a b => true :: (code a ++ code b)

/-- Number of nodes, which is the length of the code. -/
def size : Tree → ℕ
  | nil => 1
  | cons a b => 1 + size a + size b

@[simp] theorem length_code (v : Tree) : v.code.length = v.size := by
  induction v with
  | nil => rfl
  | cons a b iha ihb => simp [code, size, iha, ihb]; omega

theorem size_pos (v : Tree) : 1 ≤ v.size := by cases v <;> simp [size]; omega

/-- First component, `nil` at `nil`. -/
def head : Tree → Tree
  | nil => nil
  | cons a _ => a

/-- Second component, `nil` at `nil`. -/
def tail : Tree → Tree
  | nil => nil
  | cons _ b => b

/-- Test for `nil`. -/
def isNil : Tree → Bool
  | nil => true
  | cons _ _ => false

end Tree
open ChordalToughnessUnderEdgeDeletions.Tree

/-- Types with an encoding as binary trees. -/
class Enc (α : Type*) where
  /-- The tree of a value. -/
  enc : α → Tree
export Enc (enc)

/-- Size of the encoding of a value. -/
def size {α : Type*} [Enc α] (a : α) : ℕ := (enc a).size

instance : Enc Tree := ⟨id⟩

/-- The two truth values have codes of the same length. -/
instance : Enc Bool := ⟨fun b => bif b then .cons (.cons .nil .nil) .nil
  else .cons .nil (.cons .nil .nil)⟩

instance {α β : Type*} [Enc α] [Enc β] : Enc (α × β) := ⟨fun p => .cons (enc p.1) (enc p.2)⟩

/-- Tree of a list, a right spine. -/
def encList {α : Type*} [Enc α] : List α → Tree
  | [] => .nil
  | x :: l => .cons (enc x) (encList l)

instance {α : Type*} [Enc α] : Enc (List α) := ⟨encList⟩

instance {α : Type*} [Enc α] {p : α → Prop} : Enc (Subtype p) := ⟨fun a => enc a.1⟩

section
variable {α β : Type*} [Enc α] [Enc β]
theorem enc_nil : enc ([] : List α) = .nil := rfl
theorem enc_cons (x : α) (l : List α) : enc (x :: l) = .cons (enc x) (enc l) := rfl
theorem enc_pair (a : α) (b : β) : enc (a, b) = .cons (enc a) (enc b) := rfl
theorem enc_val {p : α → Prop} (a : Subtype p) : enc a = enc a.1 := rfl
theorem size_def (a : α) : (enc a).size = size a := rfl
theorem size_pos (a : α) : 1 ≤ size a := Tree.size_pos _
@[simp] theorem size_nil : size ([] : List α) = 1 := rfl
@[simp] theorem size_cons (x : α) (l : List α) : size (x :: l) = 1 + size x + size l := rfl
@[simp] theorem size_pair (a : α) (b : β) : size (a, b) = 1 + size a + size b := rfl
theorem size_prod (p : α × β) : size p = 1 + size p.1 + size p.2 := rfl
@[simp] theorem size_bool (b : Bool) : size b = 5 := by cases b <;> rfl
@[simp] theorem size_val {p : α → Prop} (a : Subtype p) : size a.1 = size a := rfl
theorem code_bool (b : Bool) : (enc b).code = [true, b, !b, false, false] := by cases b <;> rfl

theorem length_le_size (l : List α) : l.length < size l := by
  induction l with
  | nil => simp
  | cons x l ih => simp; omega

/-- The size of an element is at most the size of its list. -/
theorem size_mem {x : α} {l : List α} (h : x ∈ l) : size x ≤ size l := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp; omega
    · have := ih h; simp; omega
end

/-! ## Reading and writing one value -/

/-- Main stack or side stack. -/
def side (e : Bool) : Fin 4 := bif e then 1 else 0

/-- Stacks seen from one of the two value stacks. -/
def sk (e : Bool) (x y c d : List Bool) : Stacks := bif e then st y x c d else st x y c d

section
variable (e : Bool) (x y c d z : List Bool)
@[simp] theorem sk_side : sk e x y c d (side e) = x := by cases e <;> rfl
@[simp] theorem sk_two : sk e x y c d 2 = c := by cases e <;> rfl
@[simp] theorem sk_three : sk e x y c d 3 = d := by cases e <;> rfl
@[simp] theorem update_sk_side : update (sk e x y c d) (side e) z = sk e z y c d := by
  cases e <;> simp [sk, side]
@[simp] theorem update_sk_two : update (sk e x y c d) 2 z = sk e x y z d := by
  cases e <;> simp [sk]
@[simp] theorem update_sk_three : update (sk e x y c d) 3 z = sk e x y c z := by
  cases e <;> simp [sk]
end

/-- A word on the scratch stack, each symbol under a marker. -/
def marked (w : List Bool) : List Bool := w.flatMap fun b => [true, b]

@[simp] theorem marked_nil : marked [] = [] := rfl
@[simp] theorem marked_cons (b w) : marked (b :: w) = true :: b :: marked w := rfl
@[simp] theorem marked_append (v w) : marked (v ++ w) = marked v ++ marked w := by
  simp [marked]

/-- Save one symbol on the scratch stack. -/
def note (b : Bool) : Cmd := .seq (.push 3 b) (.push 3 true)

theorem does_note (b) (S : Stacks) :
    Does (note b) S (update S 3 (true :: b :: S 3)) 2 := by
  have := (Does.push S 3 b).seq (Does.push _ 3 true)
  simpa [note] using this

/-- One step of reading a value; stack `2` counts the pending subtrees. -/
def scanStep (e : Bool) : Cmd := .pop (side e) fun o => match o with
  | some true => .seq (.push 2 true) (.seq (.push 2 true) (note true))
  | some false => note false
  | none => .skip

/-- Read one value, saving its code in reverse order. -/
def scan (e : Bool) : Cmd :=
  .seq (.push 3 false) (.seq (.push 2 false) (.seq (.push 2 true) (.loop 2 (scanStep e))))

theorem does_scanStep_nil (e r y c d) :
    Does (scanStep e) (sk e (false :: r) y c d) (sk e r y c (true :: false :: d)) 3 := by
  refine Does.pop ?_
  simpa using does_note false (sk e r y c d)

theorem does_scanStep_cons (e r y c d) :
    Does (scanStep e) (sk e (true :: r) y c d)
      (sk e r y (true :: true :: c) (true :: true :: d)) 5 := by
  refine Does.pop ?_
  simpa using (Does.push (sk e r y c d) 2 true).seq
    ((Does.push _ 2 true).seq (does_note true _))

theorem does_scan_loop (e) (v : Tree) : ∀ (r y c d : List Bool) (S' : Stacks) (n : ℕ),
    Does (.loop 2 (scanStep e)) (sk e r y c (marked v.code.reverse ++ d)) S' n →
    Does (.loop 2 (scanStep e)) (sk e (v.code ++ r) y (true :: c) d) S' (6 * v.size + n) := by
  induction v with
  | nil =>
    intro r y c d S' n h
    refine (Does.again (by simp) (S' := sk e r y c (true :: false :: d)) (m := 3) ?_ h).mono ?_
    · simpa [Tree.code] using does_scanStep_nil e r y c d
    · simp [Tree.size]
  | cons a b iha ihb =>
    intro r y c d S' n h
    have h2 := ihb r y c (marked a.code.reverse ++ true :: true :: d) S' n
      (by simpa [Tree.code] using h)
    have h1 := iha _ _ _ _ _ _ h2
    refine (Does.again (by simp)
      (S' := sk e (a.code ++ (b.code ++ r)) y (true :: true :: c) (true :: true :: d))
      (m := 5) ?_ h1).mono ?_
    · simpa [Tree.code] using does_scanStep_cons e (a.code ++ (b.code ++ r)) y c d
    · simp [Tree.size]; omega

theorem does_scan (e) (v : Tree) (r y c d) :
    Does (scan e) (sk e (v.code ++ r) y c d)
      (sk e r y c (marked v.code.reverse ++ false :: d)) (6 * v.size + 4) := by
  have h : Does (.loop 2 (scanStep e))
      (sk e r y (false :: c) (marked v.code.reverse ++ false :: d)) _ _ := Does.stop (by simp)
  have h1 := does_scan_loop e v _ _ _ _ _ _ h
  have := (Does.push (sk e (v.code ++ r) y c d) 3 false).seq
    ((Does.push _ 2 false).seq ((Does.push _ 2 true).seq (by simpa using h1)))
  refine Does.mono (by simpa [scan] using this) (by omega)

/-- Replay the saved word, last symbol first. -/
def emit (o : Bool → Cmd) : Cmd := .loop 3 (.pop 3 fun b => o (b.getD false))

theorem does_emit (o : Bool → Cmd) (m : ℕ)
    (f : Bool → List Bool × List Bool → List Bool × List Bool)
    (ho : ∀ b x y c d, Does (o b) (st x y c d) (st (f b (x, y)).1 (f b (x, y)).2 c d) m)
    (w c d : List Bool) : ∀ x y : List Bool,
    Does (emit o) (st x y c (marked w ++ false :: d))
      (st (w.foldl (fun p b => f b p) (x, y)).1 (w.foldl (fun p b => f b p) (x, y)).2 c d)
      ((m + 2) * w.length + 1) := by
  induction w with
  | nil =>
    intro x y
    have : Does (emit o) (st x y c (false :: d)) _ _ := Does.stop (by simp)
    simpa using this
  | cons b w ih =>
    intro x y
    refine (Does.again (by simp) (m := m + 1)
      (S' := st (f b (x, y)).1 (f b (x, y)).2 c (marked w ++ false :: d)) ?_ (ih _ _)).mono ?_
    · refine Does.pop ?_
      simpa using ho b x y c (marked w ++ false :: d)
    · simp only [List.length_cons]; ring_nf; omega

/-- Read a value from one of the value stacks and process its symbols. -/
def xfer (e : Bool) (o : Bool → Cmd) : Cmd := .seq (scan e) (emit o)

theorem does_xfer (e : Bool) (o : Bool → Cmd) (m : ℕ) (hm : m ≤ 6)
    (f : Bool → List Bool × List Bool → List Bool × List Bool)
    (ho : ∀ b x y c d, Does (o b) (st x y c d) (st (f b (x, y)).1 (f b (x, y)).2 c d) m)
    (v : Tree) (r y c d) : Does (xfer e o) (sk e (v.code ++ r) y c d)
      (let p := v.code.foldr f (bif e then (y, r) else (r, y)); st p.1 p.2 c d)
      (14 * v.size + 5) := by
  have h1 := does_scan e v r y c d
  have h2 := does_emit o m f ho v.code.reverse c d (bif e then y else r) (bif e then r else y)
  have h3 : sk e r y c (marked v.code.reverse ++ false :: d) =
      st (bif e then y else r) (bif e then r else y) c (marked v.code.reverse ++ false :: d) := by
    cases e <;> rfl
  rw [h3] at h1
  have h4 : ((bif e then y else r), (bif e then r else y)) =
      (bif e then (y, r) else (r, y)) := by cases e <;> rfl
  rw [h4, List.foldl_reverse] at h2
  refine (h1.seq h2).mono ?_
  simp only [List.length_reverse, length_code]
  have : (m + 2) * v.size ≤ 8 * v.size := by gcongr; omega
  omega

theorem foldr_push (w r : List Bool) : w.foldr List.cons r = w ++ r := by simp

/-- Remove the top value of the main stack. -/
def drop0 : Cmd := xfer false fun _ => .skip
/-- Move the top value from the main stack to the side stack. -/
def move0 : Cmd := xfer false (.push 1)
/-- Move the top value from the side stack to the main stack. -/
def move1 : Cmd := xfer true (.push 0)
/-- Copy the top value of the main stack to the side stack. -/
def dup0 : Cmd := xfer false fun b => .seq (.push 0 b) (.push 1 b)

theorem does_drop0 (v : Tree) (r y c d) :
    Does drop0 (st (v.code ++ r) y c d) (st r y c d) (14 * v.size + 5) := by
  have := does_xfer false _ 1 (by omega) (fun _ p => p) (fun b x y c d => Does.skip _) v r y c d
  have h : ∀ w : List Bool, w.foldr (fun _ p => p) (r, y) = (r, y) := by
    intro w; induction w <;> simp_all
  simpa [h, sk, drop0] using this

theorem does_move0 (v : Tree) (r y c d) :
    Does move0 (st (v.code ++ r) y c d) (st r (v.code ++ y) c d) (14 * v.size + 5) := by
  have := does_xfer false _ 1 (by omega) (fun b p => (p.1, b :: p.2))
    (fun b x y c d => by simpa using Does.push (st x y c d) 1 b) v r y c d
  have h : ∀ w : List Bool, w.foldr (fun b (p : List Bool × List Bool) => (p.1, b :: p.2)) (r, y) =
      (r, w ++ y) := by
    intro w; induction w <;> simp_all
  simpa [h, sk, move0] using this

theorem does_move1 (v : Tree) (r y c d) :
    Does move1 (st y (v.code ++ r) c d) (st (v.code ++ y) r c d) (14 * v.size + 5) := by
  have := does_xfer true _ 1 (by omega) (fun b p => (b :: p.1, p.2))
    (fun b x y c d => by simpa using Does.push (st x y c d) 0 b) v r y c d
  have h : ∀ w : List Bool, w.foldr (fun b (p : List Bool × List Bool) => (b :: p.1, p.2)) (y, r) =
      (w ++ y, r) := by
    intro w; induction w <;> simp_all
  simpa [h, sk, move1] using this

theorem does_dup0 (v : Tree) (r y c d) :
    Does dup0 (st (v.code ++ r) y c d) (st (v.code ++ r) (v.code ++ y) c d)
      (14 * v.size + 5) := by
  have := does_xfer false _ 2 (by omega) (fun b p => (b :: p.1, b :: p.2))
    (fun b x y c d => by
      simpa using (Does.push (st x y c d) 0 b).seq (Does.push _ 1 b)) v r y c d
  have h : ∀ w : List Bool,
      w.foldr (fun b (p : List Bool × List Bool) => (b :: p.1, b :: p.2)) (r, y) =
      (w ++ r, w ++ y) := by
    intro w; induction w <;> simp_all
  simpa [h, sk, dup0] using this

/-- Write the code of a truth value. -/
def pushBit (b : Bool) : Cmd :=
  .seq (.push 0 false) (.seq (.push 0 false) (.seq (.push 0 !b) (.seq (.push 0 b) (.push 0 true))))

theorem does_pushBit (b x y c d) :
    Does (pushBit b) (st x y c d) (st ((enc b).code ++ x) y c d) 5 := by
  have := (Does.push (st x y c d) 0 false).seq ((Does.push _ 0 false).seq
    ((Does.push _ 0 (!b)).seq ((Does.push _ 0 b).seq (Does.push _ 0 true))))
  simpa [code_bool, pushBit] using this

/-- Consume the code of a truth value and continue accordingly. -/
def readBit (c : Bool → Cmd) : Cmd :=
  .pop 0 fun _ => .pop 0 fun o => .pop 0 fun _ => .pop 0 fun _ => .pop 0 fun _ =>
    c (o.getD false)

theorem does_readBit {k : Bool → Cmd} {b x y c d S n} (h : Does (k b) (st x y c d) S n) :
    Does (readBit k) (st ((enc b).code ++ x) y c d) S (n + 5) := by
  rw [code_bool]
  refine Does.pop (Does.pop (Does.pop (Does.pop (Does.pop ?_))))
  simpa using h

/-- Write a fixed word. -/
def pushAll : List Bool → Cmd
  | [] => .skip
  | b :: w => .seq (pushAll w) (.push 0 b)

theorem does_pushAll (w x y c d) :
    Does (pushAll w) (st x y c d) (st (w ++ x) y c d) (w.length + 1) := by
  induction w with
  | nil => exact Does.skip _
  | cons b w ih => simpa [pushAll] using ih.seq (Does.push _ 0 b)

/-! ## Polynomial-time functions -/

theorem eval_le {p : Polynomial ℕ} {m n : ℕ} (h : m ≤ n) : p.eval m ≤ p.eval n := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  gcongr

/-- `f` is computed by one stack program in time polynomial in the size of
its argument, leaving everything below the argument unchanged. -/
@[fun_prop]
def PolyTime {α β : Type*} [Enc α] [Enc β] (f : α → β) : Prop :=
  ∃ (k : Cmd) (p : Polynomial ℕ), ∀ (a : α) (x y c d : List Bool),
    Does k (st ((enc a).code ++ x) y c d) (st ((enc (f a)).code ++ x) y c d) (p.eval (size a))

namespace PolyTime
variable {α β γ δ : Type*} [Enc α] [Enc β] [Enc γ] [Enc δ]

/-- The size of the value is polynomially bounded. -/
theorem size_le {f : α → β} (hf : PolyTime f) :
    ∃ q : Polynomial ℕ, ∀ a, size (f a) ≤ q.eval (size a) := by
  obtain ⟨k, p, h⟩ := hf
  refine ⟨.X + p, fun a => ?_⟩
  obtain ⟨m, hm, hr⟩ := h a [] [] [] []
  have := hr.length
  simp [Fin.sum_univ_four, size_def] at this
  simp
  omega

/-- A function with the same encoded values on encoded arguments. -/
theorem recode {f : α → β} (hf : PolyTime f) {g : γ → δ} (i : γ → α)
    (hi : ∀ c, enc c = enc (i c)) (hg : ∀ c, enc (g c) = enc (f (i c))) : PolyTime g := by
  obtain ⟨k, p, h⟩ := hf
  refine ⟨k, p, fun a => ?_⟩
  have := h (i a)
  rwa [← hi, ← hg, ← size_def, ← hi] at this

/-- Only the tree of the value matters. -/
theorem of_enc {f : α → β} (h : PolyTime fun a => enc (f a)) : PolyTime f :=
  h.recode id (fun _ => rfl) (fun _ => rfl)

theorem of_enc_eq {f : α → β} {g : α → γ} (hf : PolyTime f) (h : ∀ a, enc (g a) = enc (f a)) :
    PolyTime g := hf.recode id (fun _ => rfl) h

theorem congr {f g : α → β} (hf : PolyTime f) (h : ∀ a, g a = f a) : PolyTime g :=
  (funext h : g = f) ▸ hf

@[fun_prop]
theorem id' : PolyTime fun a : α => a :=
  ⟨.skip, 1, fun a x y c d => by simpa using Does.skip _⟩

/-- The tree of a value. -/
@[fun_prop]
theorem enc' : PolyTime fun a : α => enc a := id'.of_enc_eq fun _ => rfl

@[fun_prop]
theorem val' {p : α → Prop} : PolyTime fun a : Subtype p => a.1 := id'.of_enc_eq fun _ => rfl

@[fun_prop]
theorem comp' {g : β → γ} {f : α → β} (hg : PolyTime g) (hf : PolyTime f) :
    PolyTime fun a => g (f a) := by
  obtain ⟨q, hq⟩ := hf.size_le
  obtain ⟨k, p, h⟩ := hf
  obtain ⟨k', p', h'⟩ := hg
  refine ⟨.seq k k', p + p'.comp q, fun a x y c d => ((h a x y c d).seq (h' _ _ _ _ _)).mono ?_⟩
  simpa [Polynomial.eval_comp] using eval_le (hq a)

@[fun_prop]
theorem const' (b : β) : PolyTime fun _ : α => b := by
  refine ⟨.seq drop0 (pushAll (enc b).code), 14 * .X + .C (size b + 6), fun a x y c d =>
    ((does_drop0 (enc a) x y c d).seq (does_pushAll _ _ _ _ _)).mono ?_⟩
  simp [size_def]; omega

@[fun_prop]
theorem pair {f : α → β} {g : α → γ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => (f a, g a) := by
  obtain ⟨k, p, h⟩ := hf
  obtain ⟨k', p', h'⟩ := hg
  refine ⟨.seq dup0 (.seq k' (.seq move1 (.seq k (.push 0 true)))),
    p + p' + 28 * .X + .C 20, fun a x y c d =>
    Does.mono (?_ : Does _ _ _ ((14 * size a + 5) + (p'.eval (size a) + ((14 * size a + 5) +
      (p.eval (size a) + 1))))) ?_⟩
  · refine (does_dup0 _ _ _ _ _).seq ((h' _ _ _ _ _).seq ((does_move1 _ _ _ _ _).seq
      ((h _ _ _ _ _).seq ?_)))
    simpa [enc_pair, Tree.code] using
      Does.push (st ((enc (f a)).code ++ ((enc (g a)).code ++ x)) y c d) 0 true
  · simp; omega

theorem treeHead : PolyTime Tree.head := by
  refine ⟨.pop 0 fun o => match o with
    | some true => .seq move0 (.seq drop0 move1)
    | _ => .push 0 false, 42 * .X + .C 20, fun a x y c d => ?_⟩
  cases a with
  | nil =>
    refine (Does.pop (n := 1) ?_).mono (by simp)
    simpa [enc, Tree.code, Tree.head] using Does.push (st x y c d) 0 false
  | cons a b =>
    refine (Does.pop (n := (14 * a.size + 5) + ((14 * b.size + 5) + (14 * a.size + 5))) ?_).mono
      (by simp [size, enc, Tree.size]; omega)
    simpa [enc, Tree.code, Tree.head] using (does_move0 a (b.code ++ x) y c d).seq
      ((does_drop0 b x (a.code ++ y) c d).seq (does_move1 a y x c d))

theorem treeTail : PolyTime Tree.tail := by
  refine ⟨.pop 0 fun o => match o with
    | some true => drop0
    | _ => .push 0 false, 14 * .X + .C 20, fun a x y c d => ?_⟩
  cases a with
  | nil =>
    refine (Does.pop (n := 1) ?_).mono (by simp)
    simpa [enc, Tree.code, Tree.tail] using Does.push (st x y c d) 0 false
  | cons a b =>
    refine (Does.pop (n := 14 * a.size + 5) ?_).mono
      (by simp [size, enc, Tree.size]; omega)
    simpa [enc, Tree.code, Tree.tail] using does_drop0 a (b.code ++ x) y c d

theorem treeIsNil : PolyTime Tree.isNil := by
  refine ⟨.pop 0 fun o => match o with
    | some true => .seq drop0 (.seq drop0 (pushBit false))
    | _ => pushBit true, 14 * .X + .C 20, fun a x y c d => ?_⟩
  cases a with
  | nil =>
    refine (Does.pop (n := 5) ?_).mono (by simp)
    simpa [enc, Tree.code, Tree.isNil] using does_pushBit true x y c d
  | cons a b =>
    refine (Does.pop (n := (14 * a.size + 5) + ((14 * b.size + 5) + 5)) ?_).mono
      (by simp [size, enc, Tree.size]; omega)
    simpa [enc, Tree.code, Tree.isNil] using (does_drop0 a (b.code ++ x) y c d).seq
      ((does_drop0 b x y c d).seq (does_pushBit false x y c d))

@[fun_prop]
theorem fst {f : α → β × γ} (hf : PolyTime f) : PolyTime fun a => (f a).1 :=
  (treeHead.comp' (enc'.comp' hf)).of_enc_eq fun _ => rfl

@[fun_prop]
theorem snd {f : α → β × γ} (hf : PolyTime f) : PolyTime fun a => (f a).2 :=
  (treeTail.comp' (enc'.comp' hf)).of_enc_eq fun _ => rfl

/-- Branching.  Each branch only has to work where it is taken. -/
theorem split {b : α → Bool} {f : α → β} (hb : PolyTime b)
    (h1 : PolyTime fun a : {a // b a = true} => f a.1)
    (h0 : PolyTime fun a : {a // b a = false} => f a.1) : PolyTime f := by
  obtain ⟨kb, pb, hb⟩ := hb
  obtain ⟨k1, p1, h1⟩ := h1
  obtain ⟨k0, p0, h0⟩ := h0
  refine ⟨.seq dup0 (.seq kb (readBit fun v => .seq move1 (bif v then k1 else k0))),
    pb + p1 + p0 + 28 * .X + .C 20, fun a x y c d => Does.mono
      (?_ : Does _ _ _ ((14 * size a + 5) + (pb.eval (size a) +
        ((14 * size a + 5) + (p1.eval (size a) + p0.eval (size a)) + 5)))) (by simp; omega)⟩
  refine (does_dup0 _ _ _ _ _).seq ((hb _ _ _ _ _).seq (does_readBit
    ((does_move1 _ _ _ _ _).seq ?_)))
  cases hv : b a with
  | true => exact (h1 ⟨a, hv⟩ x y c d).mono (Nat.le_add_right _ _)
  | false => exact (h0 ⟨a, hv⟩ x y c d).mono (Nat.le_add_left _ _)

/-! ## Folds -/

/-- Body of the fold: assemble the argument of the step above a copy of the
parameter, then run the step. -/
def foldBody (k : Cmd) : Cmd :=
  .seq move0 (.seq dup0 (.seq move1 (.seq move1 (.seq (.push 0 true)
    (.seq move1 (.seq (.push 0 true) k))))))

theorem does_foldBody {k : Cmd} {p : Polynomial ℕ} {g : β × γ × α → γ}
    (h : ∀ (a : β × γ × α) (x y c d : List Bool),
      Does k (st ((enc a).code ++ x) y c d) (st ((enc (g a)).code ++ x) y c d) (p.eval (size a)))
    (a : α) (s : γ) (b : β) (x y c d : List Bool) :
    Does (foldBody k) (st ((enc s).code ++ ((enc a).code ++ x)) ((enc b).code ++ y) c d)
      (st ((enc (g (b, s, a))).code ++ ((enc a).code ++ x)) y c d)
      (70 * size (b, s, a) + 27 + p.eval (size (b, s, a))) := by
  have h6 := h (b, s, a) ((enc a).code ++ x) y c d
  have h5 := Does.push (st ((enc b).code ++ true :: ((enc s).code ++ ((enc a).code ++
    ((enc a).code ++ x)))) y c d) 0 true
  have h4 := does_move1 (enc b) y (true :: ((enc s).code ++ ((enc a).code ++
    ((enc a).code ++ x)))) c d
  have h3 := Does.push (st ((enc s).code ++ ((enc a).code ++ ((enc a).code ++ x)))
    ((enc b).code ++ y) c d) 0 true
  have h2 := does_move1 (enc s) ((enc b).code ++ y) ((enc a).code ++ ((enc a).code ++ x)) c d
  have h1 := does_move1 (enc a) ((enc s).code ++ ((enc b).code ++ y)) ((enc a).code ++ x) c d
  have h0 := does_dup0 (enc a) x ((enc s).code ++ ((enc b).code ++ y)) c d
  have h00 := does_move0 (enc s) ((enc a).code ++ x) ((enc b).code ++ y) c d
  simp only [st_zero, update_st_zero] at h5 h3
  simp only [enc_pair, Tree.code, List.cons_append, List.append_assoc] at h6
  refine (h00.seq (h0.seq (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq h6))))))).mono ?_
  simp only [size_def, size_pair]
  omega

theorem does_foldLoop {k : Cmd} {p : Polynomial ℕ} {g : β × γ × α → γ}
    (h : ∀ (a : β × γ × α) (x y c d : List Bool),
      Does k (st ((enc a).code ++ x) y c d) (st ((enc (g a)).code ++ x) y c d) (p.eval (size a)))
    (a : α) (L B : ℕ) (x y c d : List Bool) (l : List β) : ∀ s : γ,
    (∀ b ∈ l, size b ≤ L) →
    (∀ t, t <+: l → size (t.foldl (fun s b => g (b, s, a)) s) ≤ B) →
    Does (.loop 1 (foldBody k)) (st ((enc s).code ++ ((enc a).code ++ x)) ((enc l).code ++ y) c d)
      (st ((enc (l.foldl (fun s b => g (b, s, a)) s)).code ++ ((enc a).code ++ x)) y c d)
      (l.length * (70 * (2 + L + B + size a) + 28 + p.eval (2 + L + B + size a)) + 1) := by
  induction l with
  | nil =>
    intro s _ _
    have : Does (.loop 1 (foldBody k)) (st ((enc s).code ++ ((enc a).code ++ x)) (false :: y) c d)
      _ _ := Does.stop (by simp)
    simpa [enc_nil, Tree.code] using this
  | cons b l ih =>
    intro s hL hB
    have h2 := ih (g (b, s, a)) (fun b hb => hL b (by simp [hb])) (fun t ht => by
      simpa using hB (b :: t) (by simpa using ht))
    have h1 := does_foldBody h a s b x ((enc l).code ++ y) c d
    have hs : size (b, s, a) ≤ 2 + L + B + size a := by
      have := hL b (by simp)
      have := hB [] (by simp)
      simp at this ⊢; omega
    have := eval_le (p := p) hs
    have e : (l.length + 1) * (70 * (2 + L + B + size a) + 28 + p.eval (2 + L + B + size a)) =
      l.length * (70 * (2 + L + B + size a) + 28 + p.eval (2 + L + B + size a)) + _ :=
      Nat.succ_mul _ _
    refine (Does.again (m := 70 * size (b, s, a) + 27 + p.eval (size (b, s, a)))
      (by simp [enc_cons, Tree.code]) (by simpa [enc_cons, Tree.code] using h1) h2).mono ?_
    rw [List.length_cons]
    omega

/-- Fold over a list with a parameter, given a polynomial bound on the
accumulator after every prefix. -/
theorem foldl_of_prefix {l : α → List β} {i : α → γ} {g : α → γ → β → γ}
    (hg : PolyTime fun p : α × γ × β => g p.1 p.2.1 p.2.2) (hl : PolyTime l) (hi : PolyTime i)
    (q : Polynomial ℕ)
    (hq : ∀ a t, t <+: l a → size (t.foldl (g a) (i a)) ≤ q.eval (size a)) :
    PolyTime fun a => (l a).foldl (g a) (i a) := by
  have hg' : PolyTime fun p : β × γ × α => g p.2.2 p.2.1 p.1 :=
    hg.comp' (f := fun p : β × γ × α => (p.2.2, p.2.1, p.1)) (by fun_prop)
  have hT : PolyTime fun a => (l a, i a, a) := by fun_prop
  obtain ⟨ql, hql⟩ := hl.size_le
  obtain ⟨k, p, h⟩ := hg'
  obtain ⟨k', p', h'⟩ := hT
  refine ⟨.seq k' (.pop 0 fun _ => .seq move0 (.pop 0 fun _ => .seq (.loop 1 (foldBody k))
      (.seq move0 (.seq drop0 move1)))),
    p' + ql * (70 * (2 + ql + q + .X) + 28 + p.comp (2 + ql + q + .X)) + 14 * ql + 28 * q +
      14 * .X + 40, fun a x y c d => ?_⟩
  have hL := does_foldLoop h a (ql.eval (size a)) (q.eval (size a)) x y c d (l a) (i a)
    (fun b hb => (size_mem hb).trans (hql a)) (hq a)
  have hB := hq a _ (List.prefix_refl _)
  have hB0 := hql a
  have hlen := (length_le_size (l a)).le.trans hB0
  set v := (l a).foldl (g a) (i a) with hv
  have h1 := h' a x y c d
  have h2 := does_move0 (enc (l a)) (true :: ((enc (i a)).code ++ ((enc a).code ++ x))) y c d
  have h4 := does_move0 (enc v) ((enc a).code ++ x) y c d
  have h5 := does_drop0 (enc a) x ((enc v).code ++ y) c d
  have h6 := does_move1 (enc v) y x c d
  have h7 := h2.seq (Does.pop (k := 0) (c := fun _ => .seq (.loop 1 (foldBody k))
      (.seq move0 (.seq drop0 move1))) (by
        simp only [st_zero, update_st_zero, List.tail_cons]
        exact hL.seq (h4.seq (h5.seq h6))))
  refine (h1.seq (Does.pop (by
    simp only [enc_pair, Tree.code, List.cons_append, List.append_assoc, st_zero,
      update_st_zero, List.tail_cons]
    exact h7))).mono ?_
  simp only [size_def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  have := Nat.mul_le_mul_right (70 * (2 + ql.eval (size a) + q.eval (size a) + size a) + 28 +
    p.eval (2 + ql.eval (size a) + q.eval (size a) + size a)) hlen
  omega

/-! ## Words -/

/-- The code of a tree, as a list. -/
theorem treeCode : PolyTime Tree.code := by
  refine ⟨.seq (scan false) (.seq (.push 0 false)
    (emit fun b => .seq (pushBit b) (.push 0 true))), 14 * .X + 10, fun v x y c d => ?_⟩
  have h1 := does_scan false v x y c d
  have h2 := Does.push (st x y c (marked v.code.reverse ++ false :: d)) 0 false
  have h3 := does_emit (fun b => .seq (pushBit b) (.push 0 true)) 6
    (fun b p => (true :: ((enc b).code ++ p.1), p.2)) (fun b x y c d => by
      simpa using (does_pushBit b x y c d).seq (Does.push _ 0 true))
    v.code.reverse c d (false :: x) y
  have h : ∀ w : List Bool,
      w.foldr (fun b (p : List Bool × List Bool) => (true :: ((enc b).code ++ p.1), p.2))
        (false :: x, y) = ((enc w).code ++ x, y) := by
    intro w; induction w <;> simp_all [enc_nil, enc_cons, Tree.code]
  rw [List.foldl_reverse, h] at h3
  simp only [st_zero, update_st_zero] at h2
  refine (h1.seq (h2.seq h3)).mono ?_
  simp [size, enc]; omega

end PolyTime

/-- Read the raw input word into a list value. -/
def loadWord : Cmd :=
  .seq (.push 3 false) (.seq (.push 2 true) (.seq
    (.loop 2 (.pop 0 fun o => match o with
      | some b => .seq (.push 2 true) (note b)
      | none => .skip))
    (.seq (.push 0 false) (emit fun b => .seq (pushBit b) (.push 0 true)))))

theorem does_loadWord (w : List Bool) :
    Does loadWord (st w [] [] []) (st (enc w).code [] [] []) (13 * w.length + 10) := by
  have hl : ∀ w d : List Bool, Does (.loop 2 (.pop 0 fun o => match o with
      | some b => .seq (.push 2 true) (note b)
      | none => .skip)) (st w [] [true] d) (st [] [] [] (marked w.reverse ++ d))
      (5 * w.length + 4) := by
    intro w
    induction w with
    | nil =>
      intro d
      refine (Does.again (n := 1) (m := 2) (S' := st [] [] [] d) (by simp) ?_ ?_).mono (by simp)
      · refine Does.pop ?_
        simpa using Does.skip (st [] [] [] d)
      · simpa using Does.stop (k := 2) (S := st [] [] [] d) (by simp)
    | cons b w ih =>
      intro d
      refine (Does.again (m := 4) (S' := st w [] [true] (true :: b :: d)) (by simp) ?_
        (by simpa using ih (true :: b :: d))).mono (by simp; omega)
      refine Does.pop ?_
      simpa using (Does.push (st w [] [] d) 2 true).seq (does_note b _)
  have h1 := Does.push (st w [] [] []) 3 false
  have h2 := Does.push (st w [] [] [false]) 2 true
  have h3 := hl w [false]
  have h4 := Does.push (st [] [] [] (marked w.reverse ++ [false])) 0 false
  have h5 := does_emit (fun b => .seq (pushBit b) (.push 0 true)) 6
    (fun b p => (true :: ((enc b).code ++ p.1), p.2)) (fun b x y c d => by
      simpa using (does_pushBit b x y c d).seq (Does.push _ 0 true))
    w.reverse [] [] [false] []
  have h : ∀ w : List Bool,
      w.foldr (fun b (p : List Bool × List Bool) => (true :: ((enc b).code ++ p.1), p.2))
        ([false], []) = ((enc w).code, []) := by
    intro w; induction w <;> simp_all [enc_nil, enc_cons, Tree.code]
  rw [List.foldl_reverse, h] at h5
  simp only [st_zero, update_st_zero, st_two, update_st_two, st_three, update_st_three] at h1 h2 h4
  refine (h1.seq (h2.seq (h3.seq (h4.seq h5)))).mono ?_
  simp; omega

/-- Write a list value as the raw output word. -/
def dumpWord : Cmd :=
  .seq (.push 3 false) (.seq (.loop 0 (readBit note)) (emit (.push 0)))

theorem does_dumpWord (w : List Bool) :
    Does dumpWord (st (enc w).code [] [] []) (st w [] [] []) (11 * w.length + 10) := by
  have hl : ∀ w d : List Bool, Does (.loop 0 (readBit note)) (st (enc w).code [] [] d)
      (st [] [] [] (marked w.reverse ++ d)) (8 * w.length + 1) := by
    intro w
    induction w with
    | nil =>
      intro d
      simpa [enc_nil, Tree.code] using Does.stop (k := 0) (S := st [false] [] [] d) (by simp)
    | cons b w ih =>
      intro d
      refine (Does.again (m := 7) (S' := st (enc w).code [] [] (true :: b :: d))
        (by simp [enc_cons, Tree.code]) ?_ (by simpa using ih (true :: b :: d))).mono
        (by simp; omega)
      simp only [enc_cons, Tree.code, st_zero, update_st_zero, List.tail_cons]
      exact does_readBit (by simpa using does_note b (st (enc w).code [] [] d))
  have h1 := Does.push (st (enc w).code [] [] []) 3 false
  have h2 := hl w [false]
  have h3 := does_emit (.push 0) 1 (fun b p => (b :: p.1, p.2)) (fun b x y c d => by
      simpa using Does.push (st x y c d) 0 b) w.reverse [] [] [] []
  have h : ∀ w : List Bool, w.foldr (fun b (p : List Bool × List Bool) => (b :: p.1, p.2))
      ([], []) = (w, []) := by
    intro w; induction w <;> simp_all
  rw [List.foldl_reverse, h] at h3
  simp only [st_three, update_st_three] at h1
  refine (h1.seq (h2.seq h3)).mono ?_
  simp; omega

theorem size_word (w : List Bool) : size w = 6 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [ih]; omega

/-- A polynomial-time map between words read off the encodings is computed
in polynomial time by a Turing machine on the words themselves. -/
theorem PolyTime.computable {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {g : α → β}
    (F : List Bool → List Bool) (hF : PolyTime fun a : {w // ∃ a, ea a = w} => F a.1)
    (h : ∀ a, F (ea a) = eb (g a)) : Nonempty (Turing.TM2ComputableInPolyTime ea eb g) := by
  obtain ⟨q, hq⟩ := hF.size_le
  obtain ⟨k, p, hk⟩ := hF
  refine Cmd.computable (.seq loadWord (.seq k dumpWord))
    (13 * .X + 20 + p.comp (6 * .X + 1) + 11 * q.comp (6 * .X + 1)) fun a => ?_
  have h2 := hk ⟨ea a, a, rfl⟩ [] [] [] []
  have h3 := does_dumpWord (eb (g a))
  have hs := hq ⟨ea a, a, rfl⟩
  have e1 : size (⟨ea a, a, rfl⟩ : {w // ∃ a, ea a = w}) = 6 * (ea a).length + 1 := size_word _
  simp only [enc_val, List.append_nil, h] at h2
  simp only [h] at hs
  rw [e1] at h2 hs
  rw [size_word] at hs
  rw [only_eq, only_eq]
  refine ((does_loadWord (ea a)).seq (h2.seq h3)).mono ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one]
  omega

end ChordalToughnessUnderEdgeDeletions
end
end
