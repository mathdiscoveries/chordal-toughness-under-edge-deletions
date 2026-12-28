/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChordalToughnessUnderEdgeDeletions.Tree
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Rat.Defs
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Calculus of polynomial-time functions

`Enc` gives the encodings of the usual types and `PolyTime` is closed
under the usual list and arithmetic operations.  Lemmas are stated in
composition form, so that `fun_prop` proves goals such as
`PolyTime fun a => if (f a).1 = 0 then (g a).map (h a) else []`.  Folds and
iterations need a growth bound and are applied by name.

Adapted from the package `DynamicFlows` by the same author (Apache-2.0). -/
@[expose] public section
noncomputable section
open Function
namespace ChordalToughnessUnderEdgeDeletions

/-! ## Encodings and sizes -/

instance : Enc Unit := ⟨fun _ => .nil⟩

instance {α : Type*} [Enc α] : Enc (Option α) := ⟨fun o => enc o.toList⟩

/-- Binary digits, least significant first. -/
instance : Enc ℕ := ⟨fun n => enc n.bits⟩

/-- Sign and absolute value. -/
instance : Enc ℤ := ⟨fun z => enc (decide (z < 0), z.natAbs)⟩

/-- Reduced numerator and denominator. -/
instance : Enc ℚ := ⟨fun x => enc (x.num, x.den)⟩

instance {n : ℕ} : Enc (Fin n) := ⟨fun i => enc i.val⟩

/-- A natural number written as a list of units, so that its size is `2 * val + 1`. -/
@[ext] structure Unary where
  /-- The value. -/
  val : ℕ

instance : Enc Unary := ⟨fun u => enc (List.replicate u.val ())⟩

section sizes
variable {α β : Type*} [Enc α] [Enc β]

@[simp] theorem size_unit (u : Unit) : size u = 1 := rfl
@[simp] theorem size_none : size (none : Option α) = 1 := rfl
@[simp] theorem size_some (a : α) : size (some a) = 2 + size a := by
  change 1 + size a + 1 = _; omega
theorem size_nat (n : ℕ) : size n = 6 * Nat.size n + 1 := by
  rw [← Nat.size_eq_bits_len]; exact size_word n.bits
theorem size_int (z : ℤ) : size z = 6 + size z.natAbs := by
  change 1 + size (decide (z < 0)) + size z.natAbs = _; simp
theorem size_rat (x : ℚ) : size x = 1 + size x.num + size x.den := rfl
@[simp] theorem size_fin {n : ℕ} (i : Fin n) : size i = size i.val := rfl
@[simp] theorem size_unary (u : Unary) : size u = 2 * u.val + 1 := by
  obtain ⟨n⟩ := u
  change size (List.replicate n ()) = _
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, size_cons, ih, size_unit]; omega

theorem size_nat_mono {m n : ℕ} (h : m ≤ n) : size m ≤ size n := by
  rw [size_nat, size_nat]; have := Nat.size_le_size h; omega

theorem size_nat_le (n : ℕ) : size n ≤ 6 * n + 1 := by
  rw [size_nat]
  have : Nat.size n ≤ n := Nat.size_le.2 Nat.lt_two_pow_self
  omega

theorem nat_lt_two_pow_size (n : ℕ) : n < 2 ^ size n :=
  n.lt_size_self.trans_le (Nat.pow_le_pow_right (by omega) (by rw [size_nat]; omega))

/-- A sum has at most one more digit than the longer summand. -/
theorem size_add_le_max (m n : ℕ) : size (m + n) ≤ max (size m) (size n) + 6 := by
  wlog h : m ≤ n generalizing m n
  · rw [add_comm, max_comm]; exact this n m (by omega)
  have h2 : Nat.size (m + n) ≤ Nat.size n + 1 := by
    rw [Nat.size_le, pow_succ]; have := n.lt_size_self; omega
  rw [size_nat (m + n), size_nat n]; omega

theorem size_add_le (m n : ℕ) : size (m + n) ≤ size m + size n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have := size_add_le_max m n
  have h1 : 7 ≤ size m := by rw [size_nat]; have := Nat.size_pos.2 hm; omega
  have h2 : 7 ≤ size n := by rw [size_nat]; have := Nat.size_pos.2 hn; omega
  omega

theorem size_mul_le (m n : ℕ) : size (m * n) ≤ size m + size n := by
  have : Nat.size (m * n) ≤ Nat.size m + Nat.size n := by
    rw [Nat.size_le, pow_add]
    exact Nat.mul_lt_mul'' m.lt_size_self n.lt_size_self
  rw [size_nat, size_nat, size_nat]; omega

theorem size_int_add_le (x y : ℤ) : size (x + y) ≤ size x + size y := by
  have h1 := size_nat_mono (Int.natAbs_add_le x y)
  have h2 := size_add_le x.natAbs y.natAbs
  rw [size_int, size_int, size_int]; omega

theorem size_int_sub_le (x y : ℤ) : size (x - y) ≤ size x + size y := by
  have := size_int_add_le x (-y)
  rwa [size_int (-y), Int.natAbs_neg, ← size_int, ← sub_eq_add_neg] at this

theorem size_int_mul_le (x y : ℤ) : size (x * y) ≤ size x + size y := by
  have := size_mul_le x.natAbs y.natAbs
  rw [size_int, size_int, size_int, Int.natAbs_mul]; omega

theorem size_append (l m : List α) : size (l ++ m) + 1 = size l + size m := by
  induction l with
  | nil => simp; omega
  | cons x l ih => simp; omega

@[simp] theorem size_reverse (l : List α) : size l.reverse = size l := by
  induction l with
  | nil => rfl
  | cons x l ih => have := size_append l.reverse [x]; simp at this ⊢; omega

theorem size_tail_le (l : List α) : size l.tail ≤ size l := by
  cases l <;> simp

theorem size_sublist {l m : List α} (h : l.Sublist m) : size l ≤ size m := by
  induction h with
  | slnil => exact le_rfl
  | cons a h ih => simp; omega
  | cons_cons a h ih => simp; omega

theorem size_take_le (n : ℕ) (l : List α) : size (l.take n) ≤ size l :=
  size_sublist (List.take_sublist n l)

theorem size_drop_le (n : ℕ) (l : List α) : size (l.drop n) ≤ size l :=
  size_sublist (List.drop_sublist n l)

/-- A list with bounded elements. -/
theorem size_list_le {l : List α} {B : ℕ} (h : ∀ x ∈ l, size x ≤ B) :
    size l ≤ 1 + l.length * (1 + B) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := ih fun y hy => h y (by simp [hy])
    have := h x (by simp)
    simp only [size_cons, List.length_cons, Nat.succ_mul]; omega

end sizes

namespace PolyTime
variable {α β γ δ : Type*} [Enc α] [Enc β] [Enc γ] [Enc δ]

/-! ## Truth values and branching -/

/-- Size bound of a function of two arguments. -/
theorem size_le₂ {f : α → β → γ} (hf : PolyTime fun p : α × β => f p.1 p.2) :
    ∃ q : Polynomial ℕ, ∀ a b, size (f a b) ≤ q.eval (size a + size b) := by
  obtain ⟨q, hq⟩ := hf.size_le
  refine ⟨q.comp (.X + 1), fun a b => (hq (a, b)).trans (le_of_eq ?_)⟩
  simp only [size_pair, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one]
  congr 1; omega

@[fun_prop]
theorem ite {p : α → Prop} {_ : DecidablePred p} {f g : α → β}
    (hp : PolyTime fun a => decide (p a)) (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => if p a then f a else g a :=
  hp.split ((hf.comp' val').congr fun a => if_pos (of_decide_eq_true a.2))
    ((hg.comp' val').congr fun a => if_neg (of_decide_eq_false a.2))

/-- Branching on a decidable proposition, for use by name. -/
theorem branch {p : α → Prop} [DecidablePred p] {f g : α → β}
    (hp : PolyTime fun a => decide (p a)) (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => if p a then f a else g a := ite hp hf hg

/-- Deciding an equivalent proposition. -/
theorem decide_congr {p q : α → Prop} [DecidablePred p] {_ : ∀ a, Decidable (q a)}
    (hp : PolyTime fun a => decide (p a)) (h : ∀ a, q a ↔ p a) :
    PolyTime fun a => decide (q a) := hp.congr fun a => decide_eq_decide.2 (h a)

theorem decide_coe {b : α → Bool} (hb : PolyTime b) {_ : ∀ a, Decidable (b a = true)} :
    PolyTime fun a => decide (b a = true) := hb.congr fun a => by simp

theorem decide_coe_false {b : α → Bool} (hb : PolyTime b) {_ : ∀ a, Decidable (b a = false)} :
    PolyTime fun a => decide (b a = false) :=
  (ite (decide_coe hb) (const' false) (const' true)).congr fun a => by
    rcases Bool.eq_false_or_eq_true (b a) with h | h <;> simp [h]

@[fun_prop]
theorem cond {b : α → Bool} {f g : α → β} (hb : PolyTime b) (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => bif b a then f a else g a :=
  (ite (decide_coe hb) hf hg).congr fun a => by cases b a <;> rfl

@[fun_prop]
theorem not {b : α → Bool} (hb : PolyTime b) : PolyTime fun a => !b a :=
  (cond hb (const' false) (const' true)).congr fun a => by cases b a <;> rfl

@[fun_prop]
theorem and {b c : α → Bool} (hb : PolyTime b) (hc : PolyTime c) : PolyTime fun a => b a && c a :=
  (cond hb hc (const' false)).congr fun a => by cases b a <;> rfl

@[fun_prop]
theorem or {b c : α → Bool} (hb : PolyTime b) (hc : PolyTime c) : PolyTime fun a => b a || c a :=
  (cond hb (const' true) hc).congr fun a => by cases b a <;> rfl

@[fun_prop]
theorem xor {b c : α → Bool} (hb : PolyTime b) (hc : PolyTime c) :
    PolyTime fun a => Bool.xor (b a) (c a) :=
  (cond hb hc.not hc).congr fun a => by cases b a <;> cases c a <;> rfl

@[fun_prop]
theorem decide_and {p q : α → Prop} {_ : DecidablePred p} {_ : DecidablePred q}
    {_ : ∀ a, Decidable (p a ∧ q a)} (hp : PolyTime fun a => decide (p a))
    (hq : PolyTime fun a => decide (q a)) : PolyTime fun a => decide (p a ∧ q a) :=
  (hp.and hq).congr fun a => by simp

@[fun_prop]
theorem decide_or {p q : α → Prop} {_ : DecidablePred p} {_ : DecidablePred q}
    {_ : ∀ a, Decidable (p a ∨ q a)} (hp : PolyTime fun a => decide (p a))
    (hq : PolyTime fun a => decide (q a)) : PolyTime fun a => decide (p a ∨ q a) :=
  (hp.or hq).congr fun a => by simp

@[fun_prop]
theorem decide_not {p : α → Prop} {_ : DecidablePred p} {_ : ∀ a, Decidable (¬ p a)}
    (hp : PolyTime fun a => decide (p a)) : PolyTime fun a => decide (¬ p a) :=
  hp.not.congr fun a => by simp

/-! ## List and option constructors and cases -/

@[fun_prop]
theorem cons {f : α → β} {l : α → List β} (hf : PolyTime f) (hl : PolyTime l) :
    PolyTime fun a => f a :: l a := (hf.pair hl).of_enc_eq fun _ => rfl

@[fun_prop]
theorem isEmpty {l : α → List β} (hl : PolyTime l) : PolyTime fun a => (l a).isEmpty :=
  (treeIsNil.comp' (enc'.comp' hl)).congr fun a => by cases l a <;> rfl

@[fun_prop]
theorem tail {l : α → List β} (hl : PolyTime l) : PolyTime fun a => (l a).tail :=
  (treeTail.comp' (enc'.comp' hl)).of_enc_eq fun a => by cases l a <;> rfl

/-- Case distinction on a list; `g` depends jointly on parameter, head, tail. -/
theorem listCase {l : α → List β} {f : α → γ} {g : α → β → List β → γ} (hl : PolyTime l)
    (hf : PolyTime f) (hg : PolyTime fun p : α × β × List β => g p.1 p.2.1 p.2.2) :
    PolyTime fun a => match l a with
      | [] => f a
      | x :: t => g a x t := by
  refine hl.isEmpty.split ((hf.comp' val').congr fun a => ?_) ?_
  · have h := List.isEmpty_iff.1 a.2
    simp only [h]
  · have hne : ∀ a : {a // (l a).isEmpty = false}, l a.1 ≠ [] := fun a h => by
      have := a.2; simp [h] at this
    have hi : PolyTime fun a : {a // (l a).isEmpty = false} =>
        (a.1, (l a.1).head (hne a), (l a.1).tail) := by
      refine PolyTime.of_enc_eq (f := fun a : {a // (l a).isEmpty = false} => (a.1, l a.1))
        ((id'.pair hl).comp' val') fun a => ?_
      obtain ⟨x, t, h⟩ := List.exists_cons_of_ne_nil (hne a)
      simp only [h, List.head_cons, List.tail_cons]; rfl
    refine (hg.comp' hi).congr fun a => ?_
    obtain ⟨x, t, h⟩ := List.exists_cons_of_ne_nil (hne a)
    simp only [h, List.head_cons, List.tail_cons]

@[fun_prop]
theorem toList {o : α → Option β} (ho : PolyTime o) : PolyTime fun a => (o a).toList :=
  ho.of_enc_eq fun _ => rfl

@[fun_prop]
theorem some' {f : α → β} (hf : PolyTime f) : PolyTime fun a => some (f a) :=
  (hf.cons (const' [])).of_enc_eq fun _ => rfl

/-- Case distinction on an option. -/
theorem optionCase {o : α → Option β} {f : α → γ} {g : α → β → γ} (ho : PolyTime o)
    (hf : PolyTime f) (hg : PolyTime fun p : α × β => g p.1 p.2) :
    PolyTime fun a => match o a with
      | none => f a
      | some x => g a x :=
  (listCase (g := fun a x _ => g a x) ho.toList hf
    (hg.comp' (f := fun p : α × β × List β => (p.1, p.2.1)) (by fun_prop))).congr
      fun a => by cases o a <;> rfl

@[fun_prop]
theorem isSome {o : α → Option β} (ho : PolyTime o) : PolyTime fun a => (o a).isSome :=
  ho.toList.isEmpty.not.congr fun a => by cases o a <;> rfl

@[fun_prop]
theorem isNone {o : α → Option β} (ho : PolyTime o) : PolyTime fun a => (o a).isNone :=
  ho.toList.isEmpty.congr fun a => by cases o a <;> rfl

@[fun_prop]
theorem optionGetD {o : α → Option β} {d : α → β} (ho : PolyTime o) (hd : PolyTime d) :
    PolyTime fun a => (o a).getD (d a) :=
  (optionCase (g := fun _ x => x) ho hd (by fun_prop)).congr fun a => by cases o a <;> rfl

@[fun_prop]
theorem optionMap {f : α → β → γ} {o : α → Option β}
    (ho : PolyTime o) (hf : PolyTime fun p : α × β => f p.1 p.2) :
    PolyTime fun a => (o a).map (f a) :=
  (optionCase (g := fun a x => some (f a x)) ho (const' none) (some' hf)).congr
    fun a => by cases o a <;> rfl

@[fun_prop]
theorem head? {l : α → List β} (hl : PolyTime l) : PolyTime fun a => (l a).head? :=
  (listCase (g := fun _ x _ => some x) hl (const' none) (by fun_prop)).congr
    fun a => by cases l a <;> rfl

@[fun_prop]
theorem headD {l : α → List β} {d : α → β} (hl : PolyTime l) (hd : PolyTime d) :
    PolyTime fun a => (l a).headD (d a) :=
  (hl.head?.optionGetD hd).congr fun a => by cases l a <;> rfl

/-! ## Folds with a growth bound -/

/-- Fold with an invariant `I`; each step adds at most `q (size a + size x)`. -/
theorem foldl_inv {l : α → List β} {i : α → γ} {g : α → γ → β → γ}
    (hg : PolyTime fun p : α × γ × β => g p.1 p.2.1 p.2.2) (hl : PolyTime l) (hi : PolyTime i)
    (I : α → γ → Prop) (hI : ∀ a, I a (i a)) (q : Polynomial ℕ)
    (hq : ∀ a s x, I a s → x ∈ l a →
      I a (g a s x) ∧ size (g a s x) ≤ size s + q.eval (size a + size x)) :
    PolyTime fun a => (l a).foldl (g a) (i a) := by
  obtain ⟨qi, hqi⟩ := hi.size_le
  obtain ⟨ql, hql⟩ := hl.size_le
  refine foldl_of_prefix hg hl hi (qi + ql * q.comp (.X + ql)) fun a t ht => ?_
  have key : ∀ t : List β, (∀ x ∈ t, x ∈ l a) → ∀ s, I a s → size (t.foldl (g a) s) ≤
      size s + t.length * q.eval (size a + ql.eval (size a)) := by
    intro t
    induction t with
    | nil => intro _ s _; simp
    | cons x t ih =>
      intro hx s hs
      have hxl := hx x (by simp)
      obtain ⟨h1, h2⟩ := hq a s x hs hxl
      have h3 := ih (fun y hy => hx y (by simp [hy])) _ h1
      have h4 : q.eval (size a + size x) ≤ q.eval (size a + ql.eval (size a)) :=
        eval_le (by have := (size_mem hxl).trans (hql a); omega)
      rw [List.foldl_cons, List.length_cons, Nat.succ_mul]
      omega
  have h1 := key t (fun x hx => ht.subset hx) _ (hI a)
  have h2 : t.length ≤ ql.eval (size a) :=
    ht.length_le.trans ((length_le_size _).le.trans (hql a))
  have h3 := Nat.mul_le_mul_right (q.eval (size a + ql.eval (size a))) h2
  have h4 := hqi a
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_X]
  omega

/-- Fold with additive growth of the accumulator. -/
theorem foldl {l : α → List β} {i : α → γ} {g : α → γ → β → γ}
    (hg : PolyTime fun p : α × γ × β => g p.1 p.2.1 p.2.2) (hl : PolyTime l) (hi : PolyTime i)
    (q : Polynomial ℕ) (hq : ∀ a s x, size (g a s x) ≤ size s + q.eval (size a + size x)) :
    PolyTime fun a => (l a).foldl (g a) (i a) :=
  foldl_inv hg hl hi (fun _ _ => True) (fun _ => trivial) q fun a s x _ _ => ⟨trivial, hq a s x⟩

/-- Fold with an invariant that bounds the accumulator. -/
theorem foldl_bounded {l : α → List β} {i : α → γ} {g : α → γ → β → γ}
    (hg : PolyTime fun p : α × γ × β => g p.1 p.2.1 p.2.2) (hl : PolyTime l) (hi : PolyTime i)
    (I : α → γ → Prop) (hI : ∀ a, I a (i a)) (hs : ∀ a s x, I a s → x ∈ l a → I a (g a s x))
    (q : Polynomial ℕ) (hq : ∀ a s, I a s → size s ≤ q.eval (size a)) :
    PolyTime fun a => (l a).foldl (g a) (i a) := by
  refine foldl_of_prefix hg hl hi q fun a t ht => hq _ _ ?_
  have key : ∀ t : List β, (∀ x ∈ t, x ∈ l a) → ∀ s, I a s → I a (t.foldl (g a) s) := by
    intro t
    induction t with
    | nil => intro _ s h; exact h
    | cons x t ih =>
      intro hx s h
      exact ih (fun y hy => hx y (by simp [hy])) _ (hs a s x h (hx x (by simp)))
  exact key t (fun x hx => ht.subset hx) _ (hI a)

@[fun_prop]
theorem reverse {l : α → List β} (hl : PolyTime l) : PolyTime fun a => (l a).reverse := by
  refine (foldl (g := fun _ s x => x :: s) (i := fun _ => []) (by fun_prop) hl (const' _) (.X + 1)
    fun a s x => by simp; omega).congr fun a => ?_
  have : ∀ (l s : List β), l.foldl (fun s x => x :: s) s = l.reverse ++ s := by
    intro l; induction l <;> simp_all
  simp [this]

/-- Right fold with additive growth of the accumulator. -/
theorem foldr {l : α → List β} {i : α → γ} {g : α → β → γ → γ}
    (hg : PolyTime fun p : α × β × γ => g p.1 p.2.1 p.2.2) (hl : PolyTime l) (hi : PolyTime i)
    (q : Polynomial ℕ) (hq : ∀ a x s, size (g a x s) ≤ size s + q.eval (size a + size x)) :
    PolyTime fun a => (l a).foldr (g a) (i a) :=
  (foldl (g := fun a s x => g a x s)
    (hg.comp' (f := fun p : α × γ × β => (p.1, p.2.2, p.2.1)) (by fun_prop)) hl.reverse hi q
    fun a s x => hq a x s).congr fun a => by rw [List.foldl_reverse]

@[fun_prop]
theorem map {f : α → β → γ} {l : α → List β} (hl : PolyTime l)
    (hf : PolyTime fun p : α × β => f p.1 p.2) : PolyTime fun a => (l a).map (f a) := by
  obtain ⟨q, hq⟩ := hf.size_le₂
  refine (foldr (g := fun a x s => f a x :: s) (i := fun _ => []) ?_ hl (const' _) (q + 1)
    fun a x s => by have := hq a x; simp; omega).congr fun a => ?_
  · exact cons (hf.comp' (f := fun p : α × β × List γ => (p.1, p.2.1)) (by fun_prop)) (by fun_prop)
  · induction l a <;> simp_all

@[fun_prop]
theorem append {l m : α → List β} (hl : PolyTime l) (hm : PolyTime m) :
    PolyTime fun a => l a ++ m a :=
  (foldr (g := fun _ x s => x :: s) (by fun_prop) hl hm (.X + 1)
    fun a x s => by simp; omega).congr fun a => by simp

@[fun_prop]
theorem filter {p : α → β → Bool} {l : α → List β} (hl : PolyTime l)
    (hp : PolyTime fun x : α × β => p x.1 x.2) : PolyTime fun a => (l a).filter (p a) := by
  refine (foldr (g := fun a x s => bif p a x then x :: s else s) (i := fun _ => []) ?_ hl
    (const' _) (.X + 1) fun a x s => by cases p a x <;> simp; omega).congr fun a => ?_
  · exact cond (hp.comp' (f := fun p : α × β × List β => (p.1, p.2.1)) (by fun_prop))
      (by fun_prop) (by fun_prop)
  · induction l a with
    | nil => rfl
    | cons x l ih => simp only [List.filter_cons, List.foldr_cons, ← ih]; cases p a x <;> rfl

@[fun_prop]
theorem flatten {l : α → List (List β)} (hl : PolyTime l) : PolyTime fun a => (l a).flatten :=
  (foldr (g := fun _ x s => x ++ s) (i := fun _ => []) (by fun_prop) hl (const' _) .X
    fun a x s => by have := size_append x s; simp; omega).congr fun a => by
      induction l a <;> simp_all

@[fun_prop]
theorem flatMap {f : α → β → List γ} {l : α → List β}
    (hl : PolyTime l) (hf : PolyTime fun p : α × β => f p.1 p.2) :
    PolyTime fun a => (l a).flatMap (f a) :=
  (hl.map hf).flatten

@[fun_prop]
theorem any {p : α → β → Bool} {l : α → List β} (hl : PolyTime l)
    (hp : PolyTime fun x : α × β => p x.1 x.2) : PolyTime fun a => (l a).any (p a) :=
  (hl.filter hp).isEmpty.not.congr fun a => by
    induction l a with
    | nil => rfl
    | cons x l ih => rw [List.any_cons, ih, List.filter_cons]; cases p a x <;> simp

@[fun_prop]
theorem all {p : α → β → Bool} {l : α → List β} (hl : PolyTime l)
    (hp : PolyTime fun x : α × β => p x.1 x.2) : PolyTime fun a => (l a).all (p a) :=
  (any (p := fun a x => !p a x) hl hp.not).not.congr fun a => by
    induction l a with
    | nil => rfl
    | cons x l ih => rw [List.all_cons, ih, List.any_cons]; cases p a x <;> simp

@[fun_prop]
theorem zip {l : α → List β} {m : α → List γ} (hl : PolyTime l) (hm : PolyTime m) :
    PolyTime fun a => (l a).zip (m a) := by
  refine (snd (foldl (g := fun _ (s : List γ × List (β × γ)) x =>
    (s.1.tail, s.1.head?.toList.map (fun y => (x, y)) ++ s.2)) (i := fun a => (m a, []))
    (by fun_prop) hl (by fun_prop) (.X + 1) ?_)).reverse.congr fun a => ?_
  · rintro a ⟨_ | ⟨y, t⟩, out⟩ x <;> simp; omega
  · have : ∀ (l : List β) (m : List γ) (out : List (β × γ)),
        (l.foldl (fun (s : List γ × List (β × γ)) x =>
          (s.1.tail, s.1.head?.toList.map (fun y => (x, y)) ++ s.2)) (m, out)).2 =
          (l.zip m).reverse ++ out := by
      intro l
      induction l with
      | nil => simp
      | cons x l ih => intro m out; cases m <;> simp [ih]
    simp [this]

@[fun_prop]
theorem zipWith {f : α → β → γ → δ} {l : α → List β} {m : α → List γ}
    (hl : PolyTime l) (hm : PolyTime m) (hf : PolyTime fun p : α × β × γ => f p.1 p.2.1 p.2.2) :
    PolyTime fun a => List.zipWith (f a) (l a) (m a) :=
  ((hl.zip hm).map (f := fun a x => f a x.1 x.2) hf).congr fun a => by
    generalize m a = m
    induction l a generalizing m with
    | nil => rfl
    | cons x l ih => cases m <;> simp [ih]

/-! ## Unary numbers and iteration -/

/-- A unary number as a list of units. -/
theorem units {u : α → Unary} (hu : PolyTime u) :
    PolyTime fun a => List.replicate (u a).val () := hu.of_enc_eq fun _ => rfl

@[fun_prop]
theorem mk_length {l : α → List β} (hl : PolyTime l) : PolyTime fun a => Unary.mk (l a).length :=
  (hl.map (f := fun _ _ => ()) (by fun_prop)).of_enc_eq fun a =>
    congrArg (enc : List Unit → Tree) (List.map_const' ..).symm

theorem mk_val {u : α → Unary} (hu : PolyTime u) : PolyTime fun a => Unary.mk (u a).val := hu

@[fun_prop]
theorem mk_add {f g : α → ℕ} (hf : PolyTime fun a => Unary.mk (f a))
    (hg : PolyTime fun a => Unary.mk (g a)) : PolyTime fun a => Unary.mk (f a + g a) :=
  (hf.units.append hg.units).mk_length.congr fun a => by simp

@[fun_prop]
theorem mk_mul {f g : α → ℕ} (hf : PolyTime fun a => Unary.mk (f a))
    (hg : PolyTime fun a => Unary.mk (g a)) : PolyTime fun a => Unary.mk (f a * g a) :=
  (hf.units.flatMap (f := fun a _ => List.replicate (g a) ())
    (hg.units.comp' (f := fun p : α × Unit => p.1) (by fun_prop))).mk_length.congr fun a => by simp

@[fun_prop]
theorem mk_size {f : α → ℕ} (hf : PolyTime f) : PolyTime fun a => Unary.mk (Nat.size (f a)) :=
  (mk_length (l := fun a => (f a).bits) (hf.of_enc_eq fun _ => rfl)).congr fun a => by
    rw [Nat.size_eq_bits_len]

@[fun_prop]
theorem replicate {u : α → Unary} {f : α → β} (hu : PolyTime u) (hf : PolyTime f) :
    PolyTime fun a => List.replicate (u a).val (f a) :=
  (hu.units.map (f := fun a _ => f a) (by fun_prop)).congr fun a => by simp

/-- Iteration, given a polynomial bound on every iterate. -/
theorem iterate_of_bound {g : α → β → β} {u : α → Unary} {i : α → β}
    (hg : PolyTime fun p : α × β => g p.1 p.2) (hu : PolyTime u) (hi : PolyTime i)
    (q : Polynomial ℕ) (hq : ∀ a k, k ≤ (u a).val → size ((g a)^[k] (i a)) ≤ q.eval (size a)) :
    PolyTime fun a => (g a)^[(u a).val] (i a) := by
  refine (foldl_of_prefix (g := fun a s _ => g a s) (l := fun a => List.replicate (u a).val ())
    (hg.comp' (f := fun p : α × β × Unit => (p.1, p.2.1)) (by fun_prop)) hu.units hi q
    fun a t ht => ?_).congr fun a => by rw [List.foldl_const, List.length_replicate]
  rw [List.foldl_const]
  exact hq a _ (by simpa using ht.length_le)

/-- Iteration with an invariant; each step adds at most `q (size a)`. -/
theorem iterate_inv {g : α → β → β} {u : α → Unary} {i : α → β}
    (hg : PolyTime fun p : α × β => g p.1 p.2) (hu : PolyTime u) (hi : PolyTime i)
    (I : α → β → Prop) (hI : ∀ a, I a (i a)) (q : Polynomial ℕ)
    (hq : ∀ a s, I a s → I a (g a s) ∧ size (g a s) ≤ size s + q.eval (size a)) :
    PolyTime fun a => (g a)^[(u a).val] (i a) :=
  (foldl_inv (g := fun a s _ => g a s) (l := fun a => List.replicate (u a).val ())
    (hg.comp' (f := fun p : α × β × Unit => (p.1, p.2.1)) (by fun_prop)) hu.units hi I hI q
    fun a s x h _ => ⟨(hq a s h).1, (hq a s h).2.trans
      (Nat.add_le_add_left (eval_le (by omega)) _)⟩).congr
      fun a => by rw [List.foldl_const, List.length_replicate]

/-- Iteration with additive growth. -/
theorem iterate {g : α → β → β} {u : α → Unary} {i : α → β}
    (hg : PolyTime fun p : α × β => g p.1 p.2) (hu : PolyTime u) (hi : PolyTime i)
    (q : Polynomial ℕ) (hq : ∀ a s, size (g a s) ≤ size s + q.eval (size a)) :
    PolyTime fun a => (g a)^[(u a).val] (i a) :=
  iterate_inv hg hu hi (fun _ _ => True) (fun _ => trivial) q fun a s _ => ⟨trivial, hq a s⟩

end PolyTime

/-! ## Equality -/

/-- Encodings that determine the value. -/
class LawfulEnc (α : Type*) [Enc α] : Prop where
  /-- Equal trees come from equal values. -/
  inj : Function.Injective (enc : α → Tree)

theorem Tree.code_inj : ∀ (u v : Tree) (r s : List Bool), u.code ++ r = v.code ++ s → u = v ∧ r = s
  | .nil, .nil, r, s, h => by simpa [Tree.code] using h
  | .nil, .cons _ _, r, s, h => by simp [Tree.code] at h
  | .cons _ _, .nil, r, s, h => by simp [Tree.code] at h
  | .cons a b, .cons a' b', r, s, h => by
    simp only [Tree.code, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
    obtain ⟨h1, h2⟩ := Tree.code_inj a a' _ _ h
    obtain ⟨h3, h4⟩ := Tree.code_inj b b' _ _ h2
    exact ⟨by rw [h1, h3], h4⟩

section lawful
variable {α β : Type*} [Enc α] [Enc β] [LawfulEnc α] [LawfulEnc β]

instance : LawfulEnc Tree := ⟨fun _ _ h => h⟩
instance : LawfulEnc Unit := ⟨fun _ _ _ => rfl⟩
instance : LawfulEnc Bool := ⟨fun a b h => by
  cases a <;> cases b <;> first | rfl | exact absurd h (by simp [enc])⟩
instance : LawfulEnc (α × β) := ⟨fun a b h => by
  obtain ⟨h1, h2⟩ := Tree.cons.inj h
  exact Prod.ext (LawfulEnc.inj h1) (LawfulEnc.inj h2)⟩
instance : LawfulEnc (List α) := ⟨fun l => by
  induction l with
  | nil => intro m h; cases m with
    | nil => rfl
    | cons x m => exact absurd h (by simp [enc_nil, enc_cons])
  | cons x l ih => intro m h; cases m with
    | nil => exact absurd h (by simp [enc_nil, enc_cons])
    | cons y m =>
      obtain ⟨h1, h2⟩ := Tree.cons.inj h
      rw [LawfulEnc.inj h1, ih h2]⟩
instance : LawfulEnc (Option α) := ⟨fun a b h => by
  have := LawfulEnc.inj (α := List α) h
  cases a <;> cases b <;> simp_all⟩
instance : LawfulEnc ℕ := ⟨fun a b h => by
  have := LawfulEnc.inj (α := List Bool) h
  have := congrArg (List.foldr Nat.bit 0) this
  have hb : ∀ n : ℕ, n.bits.foldr Nat.bit 0 = n := by
    intro n
    induction n using Nat.binaryRec' with
    | zero => simp
    | bit b n hn ih => rw [Nat.bits_append_bit n b hn, List.foldr_cons, ih]
  rwa [hb, hb] at this⟩
instance : LawfulEnc ℤ := ⟨fun a b h => by
  have := LawfulEnc.inj (α := Bool × ℕ) h
  simp only [Prod.mk.injEq, decide_eq_decide] at this
  omega⟩
instance : LawfulEnc ℚ := ⟨fun a b h => by
  have := LawfulEnc.inj (α := ℤ × ℕ) h
  simp only [Prod.mk.injEq] at this
  exact Rat.ext this.1 this.2⟩
instance {n : ℕ} : LawfulEnc (Fin n) := ⟨fun _ _ h => Fin.ext (LawfulEnc.inj (α := ℕ) h)⟩
instance : LawfulEnc Unary := ⟨fun a b h => by
  have := congrArg List.length (LawfulEnc.inj (α := List Unit) h)
  exact Unary.ext (by simpa using this)⟩
instance {p : α → Prop} : LawfulEnc (Subtype p) := ⟨fun _ _ h => Subtype.ext (LawfulEnc.inj h)⟩
end lawful

/-- One step of comparing two words. -/
def eqStep (s : List Bool × Bool) (x : Bool) : List Bool × Bool :=
  (s.1.tail, s.2 && (!s.1.isEmpty && !Bool.xor x (s.1.headD false)))

theorem foldl_eqStep (l : List Bool) : ∀ m ok,
    ((l.foldl eqStep (m, ok)).2 && (l.foldl eqStep (m, ok)).1.isEmpty) =
      (ok && decide (l = m)) := by
  induction l with
  | nil => intro m ok; cases m <;> simp
  | cons x l ih =>
    intro m ok
    rw [List.foldl_cons, eqStep, ih]
    cases m with
    | nil => simp
    | cons y m => cases x <;> cases y <;> cases ok <;> simp <;>
      exact decide_eq_decide.2 Iff.rfl

namespace PolyTime
variable {α β γ δ : Type*} [Enc α] [Enc β] [Enc γ] [Enc δ]

theorem word_eq {f g : α → List Bool} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => decide (f a = g a) := by
  have h := foldl (g := fun _ s x => eqStep s x) (i := fun a => (g a, true))
    (by unfold eqStep; fun_prop) hf (by fun_prop) 0
    fun a s x => by have := size_tail_le s.1; simp [eqStep, size_prod s]; omega
  exact (h.snd.and h.fst.isEmpty).congr fun a => by rw [foldl_eqStep]; simp

@[fun_prop]
theorem decide_eq [LawfulEnc β] {f g : α → β} {_ : ∀ a, Decidable (f a = g a)}
    (hf : PolyTime f) (hg : PolyTime g) : PolyTime fun a => decide (f a = g a) :=
  (word_eq (treeCode.comp' (enc'.comp' hf)) (treeCode.comp' (enc'.comp' hg))).congr fun a => by
    refine decide_eq_decide.2 ⟨fun h => by rw [h], fun h => LawfulEnc.inj ?_⟩
    exact (Tree.code_inj _ _ [] [] (by simpa using h)).1

@[fun_prop]
theorem beq [LawfulEnc β] [BEq β] [LawfulBEq β] {f g : α → β}
    (hf : PolyTime f) (hg : PolyTime g) : PolyTime fun a => f a == g a := by
  classical
  have h : PolyTime fun a => decide (f a = g a) := decide_eq hf hg
  exact h.congr fun a => by rw [Bool.eq_iff_iff]; simp

@[fun_prop]
theorem decide_mem [LawfulEnc β] {f : α → β} {l : α → List β} {_ : ∀ a, Decidable (f a ∈ l a)}
    (hf : PolyTime f) (hl : PolyTime l) : PolyTime fun a => decide (f a ∈ l a) := by
  classical
  exact (any (p := fun a y => decide (f a = y)) hl (by fun_prop)).congr fun a => by
    rw [Bool.eq_iff_iff]; simp

@[fun_prop]
theorem contains [LawfulEnc β] [BEq β] [LawfulBEq β] {f : α → β} {l : α → List β}
    (hl : PolyTime l) (hf : PolyTime f) : PolyTime fun a => (l a).contains (f a) := by
  classical
  have h : PolyTime fun a => decide (f a ∈ l a) := decide_mem hf hl
  exact h.congr fun a => by rw [Bool.eq_iff_iff]; simp

/-! ## Binary digits and addition -/

/-- The binary digits. -/
@[fun_prop]
theorem bits {f : α → ℕ} (hf : PolyTime f) : PolyTime fun a => (f a).bits :=
  hf.of_enc_eq fun _ => rfl

@[fun_prop]
theorem div2 {f : α → ℕ} (hf : PolyTime f) : PolyTime fun a => (f a).div2 :=
  hf.bits.tail.of_enc_eq fun a => congrArg enc (Nat.div2_bits_eq_tail (f a))

@[fun_prop]
theorem bodd {f : α → ℕ} (hf : PolyTime f) : PolyTime fun a => (f a).bodd :=
  (hf.bits.headD (const' false)).congr fun a => by
    rw [Nat.bodd_eq_bits_head]; cases (f a).bits <;> rfl

@[fun_prop]
theorem bit {b : α → Bool} {f : α → ℕ} (hb : PolyTime b) (hf : PolyTime f) :
    PolyTime fun a => Nat.bit (b a) (f a) := by
  have h : PolyTime fun a => if (f a).bits.isEmpty = true ∧ b a = false then []
    else b a :: (f a).bits := by fun_prop
  refine h.of_enc_eq fun a => congrArg (enc : List Bool → Tree)
    (?_ : (Nat.bit (b a) (f a)).bits = _)
  split_ifs with h
  · have h0 : f a = 0 := by
      have := congrArg List.length (List.isEmpty_iff.1 h.1)
      rwa [Nat.size_eq_bits_len, List.length_nil, Nat.size_eq_zero] at this
    rw [h.2, h0]; simp
  · refine Nat.bits_append_bit _ _ fun h0 => ?_
    rw [h0] at h
    simpa using h

end PolyTime

theorem size_bit_le (b : Bool) (n : ℕ) : size (Nat.bit b n) ≤ size n + 6 := by
  have h : Nat.size (Nat.bit b n) ≤ Nat.size n + 1 := by
    rw [Nat.size_le, pow_succ]
    have := n.lt_size_self
    cases b <;> simp [Nat.bit_val] <;> omega
  rw [size_nat, size_nat]; omega

theorem size_div2_le (n : ℕ) : size n.div2 ≤ size n :=
  size_nat_mono (by rw [Nat.div2_val]; omega)

/-- Value of a list of digits, most significant first. -/
def ofDigits (l : List Bool) : ℕ := l.foldl (fun n b => Nat.bit b n) 0

/-- Value of a list of digits, least significant first. -/
def ofBits (l : List Bool) : ℕ := l.foldr Nat.bit 0

@[simp] theorem ofBits_bits (n : ℕ) : ofBits n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [ofBits]
  | bit b n hn ih => rw [Nat.bits_append_bit n b hn, ofBits, List.foldr_cons]; exact congrArg _ ih

/-- One step of the full adder: two summands, carry, digits so far. -/
def addStep (s : ℕ × ℕ × Bool × List Bool) : ℕ × ℕ × Bool × List Bool :=
  (s.1.div2, s.2.1.div2,
    ((s.1.bodd && s.2.1.bodd) || (s.2.2.1 && (s.1.bodd || s.2.1.bodd))),
    Bool.xor (Bool.xor s.1.bodd s.2.1.bodd) s.2.2.1 :: s.2.2.2)

theorem addStep_total (s : ℕ × ℕ × Bool × List Bool) :
    s.1 + s.2.1 + s.2.2.1.toNat = Nat.bit (Bool.xor (Bool.xor s.1.bodd s.2.1.bodd) s.2.2.1)
      ((addStep s).1 + (addStep s).2.1 + (addStep s).2.2.1.toNat) := by
  obtain ⟨x, y, c, l⟩ := s
  have hx := Nat.bodd_add_div2 x
  have hy := Nat.bodd_add_div2 y
  simp only [addStep, Nat.bit_val]
  revert hx hy
  cases x.bodd <;> cases y.bodd <;> cases c <;> simp <;> omega

/-- Digits produced by the adder, read together with the remaining sum. -/
theorem foldl_addStep {β : Type*} (w : List β) : ∀ s : ℕ × ℕ × Bool × List Bool,
    s.1 + s.2.1 + s.2.2.1.toNat < 2 ^ w.length →
    (w.foldl (fun s _ => addStep s) s).2.2.2.foldl (fun n b => Nat.bit b n) 0 =
      s.2.2.2.foldl (fun n b => Nat.bit b n) (s.1 + s.2.1 + s.2.2.1.toNat) := by
  induction w with
  | nil => intro s h; simp at h; simp [h]
  | cons x w ih =>
    intro s h
    have ht := addStep_total s
    rw [List.foldl_cons, ih (addStep s), ht]
    · rfl
    · rw [List.length_cons, pow_succ] at h
      rw [ht, Nat.bit_val] at h
      omega

namespace PolyTime
variable {α β γ δ : Type*} [Enc α] [Enc β] [Enc γ] [Enc δ]

@[fun_prop]
theorem ofDigits' {l : α → List Bool} (hl : PolyTime l) : PolyTime fun a => ofDigits (l a) :=
  foldl (g := fun _ n b => Nat.bit b n) (by fun_prop) hl (const' 0) 6
    fun a s x => by have := size_bit_le x s; simpa using this

@[fun_prop]
theorem ofBits' {l : α → List Bool} (hl : PolyTime l) : PolyTime fun a => ofBits (l a) :=
  hl.reverse.ofDigits'.congr fun a => by rw [ofDigits, List.foldl_reverse]; rfl

@[fun_prop]
theorem add {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) : PolyTime fun a => f a + g a := by
  have h := foldl (g := fun (_ : α) s (_ : Bool) => addStep s)
    (l := fun a => true :: ((f a).bits ++ (g a).bits)) (i := fun a => (f a, g a, false, []))
    (by unfold addStep; fun_prop) (by fun_prop) (by fun_prop) 6 fun a s x => by
      have h1 := size_div2_le s.1
      have h2 := size_div2_le s.2.1
      simp [addStep, size_prod s, size_prod s.2, size_prod s.2.2]; omega
  refine h.snd.snd.snd.ofDigits'.congr fun a => ?_
  rw [ofDigits, foldl_addStep]
  · simp
  · have h1 := (f a).lt_size_self
    have h2 := (g a).lt_size_self
    simp only [List.length_cons, List.length_append, Nat.size_eq_bits_len, Bool.toNat_false,
      add_zero, pow_succ, pow_add]
    have h3 := Nat.one_le_two_pow (n := (f a).size)
    have h4 := Nat.one_le_two_pow (n := (g a).size)
    nlinarith

/-- A unary number in binary. -/
@[fun_prop]
theorem val {u : α → Unary} (hu : PolyTime u) : PolyTime fun a => (u a).val :=
  (iterate (g := fun _ n => n + 1) (i := fun _ => 0) (by fun_prop) hu (const' 0) 7
    fun a s => by
      have := size_add_le s 1
      have h : size (1 : ℕ) = 7 := rfl
      simp; omega).congr fun a => by simp

@[fun_prop]
theorem length {l : α → List β} (hl : PolyTime l) : PolyTime fun a => (l a).length :=
  hl.mk_length.val

@[fun_prop]
theorem natSize {f : α → ℕ} (hf : PolyTime f) : PolyTime fun a => Nat.size (f a) :=
  hf.mk_size.val

@[fun_prop]
theorem sum {l : α → List ℕ} (hl : PolyTime l) : PolyTime fun a => (l a).sum :=
  (foldr (g := fun _ x s => x + s) (i := fun _ => 0) (by fun_prop) hl (const' 0) .X
    fun a x s => by have := size_add_le x s; simp; omega).congr fun a => by
      induction l a <;> simp_all

/-! ## Indexing -/

@[fun_prop]
theorem drop {n : α → ℕ} {l : α → List β} (hl : PolyTime l) (hn : PolyTime n) :
    PolyTime fun a => (l a).drop (n a) := by
  refine (snd (foldl (g := fun a (s : ℕ × List β) (_ : β) =>
    if s.1 = n a then s else (s.1 + 1, s.2.tail)) (i := fun a => (0, l a)) (by fun_prop) hl
    (by fun_prop) 7 ?_)).congr fun a => ?_
  · intro a s x
    have h1 := size_tail_le s.2
    have h2 := size_add_le s.1 1
    have h : size (1 : ℕ) = 7 := rfl
    split_ifs
    · omega
    · simp [size_prod s]; omega
  · have : ∀ (n : ℕ) (w : List β) (i : ℕ) (t : List β), i ≤ n →
        (w.foldl (fun (s : ℕ × List β) (_ : β) =>
          if s.1 = n then s else (s.1 + 1, s.2.tail)) (i, t)).2 =
          t.drop (min (n - i) w.length) := by
      intro n w
      induction w with
      | nil => simp
      | cons x w ih =>
        intro i t hi
        rw [List.foldl_cons]
        by_cases h : i = n
        · subst h; simp [ih i t le_rfl]
        · rw [if_neg h, ih _ _ (by omega), ← List.drop_one, List.drop_drop, List.length_cons]
          congr 1; omega
    rw [this _ _ _ _ (Nat.zero_le _), Nat.sub_zero]
    rcases le_total (n a) (l a).length with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, List.drop_length, List.drop_eq_nil_of_le h]

@[fun_prop]
theorem take {n : α → ℕ} {l : α → List β} (hl : PolyTime l) (hn : PolyTime n) :
    PolyTime fun a => (l a).take (n a) := by
  refine (snd (foldl (g := fun a (s : ℕ × List β) (x : β) =>
    if s.1 = n a then s else (s.1 + 1, x :: s.2)) (i := fun a => (0, [])) (by fun_prop) hl
    (by fun_prop) (.X + 8) ?_)).reverse.congr fun a => ?_
  · intro a s x
    have h2 := size_add_le s.1 1
    have h : size (1 : ℕ) = 7 := rfl
    split_ifs
    · omega
    · simp [size_prod s]; omega
  · have : ∀ (n : ℕ) (w : List β) (i : ℕ) (t : List β), i ≤ n →
        (w.foldl (fun (s : ℕ × List β) (x : β) =>
          if s.1 = n then s else (s.1 + 1, x :: s.2)) (i, t)).2 =
          (w.take (n - i)).reverse ++ t := by
      intro n w
      induction w with
      | nil => simp
      | cons x w ih =>
        intro i t hi
        rw [List.foldl_cons]
        by_cases h : i = n
        · subst h; simp [ih i t le_rfl]
        · rw [if_neg h, ih _ _ (by omega)]
          obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
          rw [hk, show n - (i + 1) = k by omega]; simp
    rw [this _ _ _ _ (Nat.zero_le _)]; simp

@[fun_prop]
theorem getElem? {n : α → ℕ} {l : α → List β} (hl : PolyTime l) (hn : PolyTime n) :
    PolyTime fun a => (l a)[n a]? :=
  (hl.drop hn).head?.congr fun a => by simp

@[fun_prop]
theorem getD {n : α → ℕ} {l : α → List β} {d : α → β} (hl : PolyTime l) (hn : PolyTime n)
    (hd : PolyTime d) : PolyTime fun a => (l a).getD (n a) (d a) :=
  ((hl.getElem? hn).optionGetD hd).congr fun a => by simp

@[fun_prop]
theorem set {n : α → ℕ} {l : α → List β} {x : α → β} (hl : PolyTime l) (hn : PolyTime n)
    (hx : PolyTime x) : PolyTime fun a => (l a).set (n a) (x a) := by
  have h : PolyTime fun a => if ((l a).drop (n a)).isEmpty = true then l a else
      (l a).take (n a) ++ x a :: (l a).drop (n a + 1) := by fun_prop
  refine h.congr fun a => ?_
  rw [List.set_eq_take_append_cons_drop]
  by_cases h : n a < (l a).length
  · rw [if_pos h, if_neg (by simpa using h)]
  · rw [if_neg h, if_pos (by simpa using h)]

@[fun_prop]
theorem mk_min {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime fun a => Unary.mk (g a)) :
    PolyTime fun a => Unary.mk (min (f a) (g a)) :=
  (hg.units.take hf).mk_length.congr fun a => by simp

@[fun_prop]
theorem mk_sub {f g : α → ℕ} (hf : PolyTime fun a => Unary.mk (f a)) (hg : PolyTime g) :
    PolyTime fun a => Unary.mk (f a - g a) :=
  (hf.units.drop hg).mk_length.congr fun a => by simp

@[fun_prop]
theorem range {u : α → Unary} (hu : PolyTime u) : PolyTime fun a => List.range (u a).val := by
  obtain ⟨q, hq⟩ := hu.size_le
  have key : ∀ k, (fun s : ℕ × List ℕ => (s.1 + 1, s.1 :: s.2))^[k] (0, []) =
      (k, (List.range k).reverse) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', ih, List.range_succ]; simp
  refine (iterate_of_bound (g := fun _ (s : ℕ × List ℕ) => (s.1 + 1, s.1 :: s.2))
    (i := fun _ => (0, [])) (by fun_prop) hu (const' _) (3 + 6 * q + q * (6 * q + 2))
    fun a k hk => ?_).snd.reverse.congr fun a => by rw [key]; simp
  have h1 := hq a
  rw [size_unary] at h1
  have h2 : k ≤ q.eval (size a) := by omega
  have h3 : size (List.range k) ≤ 1 + k * (1 + (6 * k + 1)) := by
    have := size_list_le (l := List.range k) (B := 6 * k + 1) fun x hx =>
      (size_nat_le x).trans (by have := List.mem_range.1 hx; omega)
    simpa using this
  have h4 : k * (1 + (6 * k + 1)) ≤ q.eval (size a) * (6 * q.eval (size a) + 2) :=
    Nat.mul_le_mul h2 (by omega)
  have h5 := size_nat_le k
  rw [key]
  simp only [size_pair, size_reverse, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat]
  omega

@[fun_prop]
theorem range_length {l : α → List β} (hl : PolyTime l) :
    PolyTime fun a => List.range (l a).length := hl.mk_length.range

/-- Elements with their indices. -/
@[fun_prop]
theorem zipIdx {l : α → List β} (hl : PolyTime l) : PolyTime fun a => (l a).zipIdx :=
  (hl.zip hl.range_length).congr fun a => by rw [List.zipIdx_eq_zip_range', List.range_eq_range']

/-- A unary number as a list of units, so that `mk_length` also covers `(u a).val`. -/
def _root_.ChordalToughnessUnderEdgeDeletions.Unary.units (u : Unary) : List Unit :=
  List.replicate u.val ()

theorem _root_.ChordalToughnessUnderEdgeDeletions.Unary.length_units (u : Unary) :
    u.units.length = u.val :=
  List.length_replicate

@[fun_prop]
theorem unaryUnits {u : α → Unary} (hu : PolyTime u) : PolyTime fun a => (u a).units := hu.units

@[fun_prop]
theorem replicate_length {l : α → List β} {f : α → γ} (hl : PolyTime l) (hf : PolyTime f) :
    PolyTime fun a => List.replicate (l a).length (f a) := replicate hl.mk_length hf

end PolyTime

end ChordalToughnessUnderEdgeDeletions
end
end
