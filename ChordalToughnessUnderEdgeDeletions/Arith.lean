/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChordalToughnessUnderEdgeDeletions.Feasible
public import Mathlib.Algebra.Order.Ring.Unbundled.Rat
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! # Polynomial-time arithmetic

Binary subtraction, comparison, multiplication, division and greatest common
divisor of natural numbers; the ring operations and the order of integers;
reduced fractions, and the field operations and the order of rationals.

Adapted from the package `DynamicFlows` by the same author (Apache-2.0). -/
@[expose] public section
noncomputable section
open Function
namespace ChordalToughnessUnderEdgeDeletions

/-! ## Natural numbers -/

/-- One step of the full subtractor: minuend, subtrahend, borrow, digits so far. -/
def subStep (s : ℕ × ℕ × Bool × List Bool) : ℕ × ℕ × Bool × List Bool :=
  (s.1.div2, s.2.1.div2,
    ((s.2.1.bodd && s.2.2.1) || (!s.1.bodd && (s.2.1.bodd || s.2.2.1))),
    Bool.xor (Bool.xor s.1.bodd s.2.1.bodd) s.2.2.1 :: s.2.2.2)

theorem subStep_total (s : ℕ × ℕ × Bool × List Bool) :
    (s.1 : ℤ) - s.2.1 - s.2.2.1.toNat =
      2 * ((subStep s).1 - (subStep s).2.1 - (subStep s).2.2.1.toNat) +
        (Bool.xor (Bool.xor s.1.bodd s.2.1.bodd) s.2.2.1).toNat := by
  obtain ⟨x, y, c, l⟩ := s
  have hx := Nat.bodd_add_div2 x
  have hy := Nat.bodd_add_div2 y
  simp only [subStep]
  revert hx hy
  cases x.bodd <;> cases y.bodd <;> cases c <;> simp <;> omega

theorem foldl_subStep_le {β : Type*} (w : List β) : ∀ s : ℕ × ℕ × Bool × List Bool,
    s.1 < 2 ^ w.length → s.2.1 < 2 ^ w.length →
    ((w.foldl (fun s _ => subStep s) s).2.2.1 = false ↔ s.2.1 + s.2.2.1.toNat ≤ s.1) := by
  induction w with
  | nil =>
    rintro ⟨x, y, c, l⟩ h1 h2
    simp at h1 h2
    cases c <;> simp [h1, h2]
  | cons a w ih =>
    intro s h1 h2
    have ht := subStep_total s
    have hd := Bool.toNat_le (Bool.xor (Bool.xor s.1.bodd s.2.1.bodd) s.2.2.1)
    rw [List.length_cons, pow_succ] at h1 h2
    rw [List.foldl_cons, ih (subStep s) (by simp only [subStep, Nat.div2_val]; omega)
      (by simp only [subStep, Nat.div2_val]; omega)]
    omega

theorem foldl_subStep_val {β : Type*} (w : List β) : ∀ s : ℕ × ℕ × Bool × List Bool,
    s.1 < 2 ^ w.length → s.2.1 + s.2.2.1.toNat ≤ s.1 →
    (w.foldl (fun s _ => subStep s) s).2.2.2.foldl (fun n b => Nat.bit b n) 0 =
      s.2.2.2.foldl (fun n b => Nat.bit b n) (s.1 - (s.2.1 + s.2.2.1.toNat)) := by
  induction w with
  | nil => intro s h1 h2; simp at h1; simp [h1]
  | cons a w ih =>
    intro s h1 h2
    have ht := subStep_total s
    have hd := Bool.toNat_le (Bool.xor (Bool.xor s.1.bodd s.2.1.bodd) s.2.2.1)
    rw [List.length_cons, pow_succ] at h1
    rw [List.foldl_cons, ih (subStep s) (by simp only [subStep, Nat.div2_val]; omega) (by omega)]
    change List.foldl _ (Nat.bit (Bool.xor (Bool.xor s.1.bodd s.2.1.bodd) s.2.2.1) _) _ = _
    congr 1
    rw [Nat.bit_val]
    omega

theorem lt_two_pow_digits (m n : ℕ) (h : m ≤ n) (w : List Bool) :
    m < 2 ^ (w ++ n.bits).length := by
  rw [List.length_append, Nat.size_eq_bits_len]
  exact (h.trans_lt n.lt_size_self).trans_le (Nat.pow_le_pow_right (by omega) (by omega))

/-- One step of long division by `d`; the new digit is `b`. -/
def divStep (d : ℕ) (b : Bool) (s : ℕ × ℕ) : ℕ × ℕ :=
  if d ≤ Nat.bit b s.2 then (Nat.bit true s.1, Nat.bit b s.2 - d)
  else (Nat.bit false s.1, Nat.bit b s.2)

theorem foldr_divStep {d : ℕ} (hd : 0 < d) (n : ℕ) :
    n.bits.foldr (divStep d) (0, 0) = (n / d, n % d) := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hn ih =>
    rw [Nat.bits_append_bit n b hn, List.foldr_cons, ih]
    have h1 := Nat.div_add_mod n d
    have h2 := Nat.mod_lt n hd
    generalize n / d = q at *
    generalize n % d = r at *
    have hb : b.toNat ≤ 1 := Bool.toNat_le b
    have key : ∀ q' r', d * q' + r' = Nat.bit b n → r' < d →
        (q', r') = (Nat.bit b n / d, Nat.bit b n % d) := by
      intro q' r' h h'
      rw [← h, Nat.mul_add_div hd, Nat.div_eq_of_lt h', Nat.mul_add_mod, Nat.mod_eq_of_lt h']
      rfl
    unfold divStep
    simp only [Nat.bit_val] at *
    split_ifs with h
    · refine key _ _ ?_ ?_
      · simp only [Bool.toNat_true, mul_add, mul_one]
        rw [show d * (2 * q) = 2 * (d * q) by ring]; omega
      · omega
    · refine key _ _ ?_ ?_
      · simp only [Bool.toNat_false, add_zero]
        rw [show d * (2 * q) = 2 * (d * q) by ring]; omega
      · omega

/-- One step of the Euclidean algorithm. -/
def gcdStep (s : ℕ × ℕ) : ℕ × ℕ := if s.1 = 0 then s else (s.2 % s.1, s.1)

theorem gcdStep_iterate (n : ℕ) : ∀ s : ℕ × ℕ, s.1 ≤ s.2 → s.1 * s.2 < 2 ^ n →
    (gcdStep^[n] s).2 = Nat.gcd s.1 s.2 := by
  induction n with
  | zero =>
    rintro ⟨x, y⟩ h1 h2
    have hx : x = 0 := by
      by_contra hx
      have : 1 * 1 ≤ x * y := Nat.mul_le_mul (by omega) (by dsimp only at h1; omega)
      simp at h2; omega
    subst hx; simp
  | succ n ih =>
    rintro ⟨x, y⟩ h1 h2
    dsimp only at h1 h2
    rw [iterate_succ_apply]
    by_cases hx : x = 0
    · subst hx
      rw [show gcdStep (0, y) = (0, y) from rfl]
      exact ih _ (by simp) (by simp)
    · rw [show gcdStep (x, y) = (y % x, x) from if_neg hx]
      have hm := Nat.mod_lt y (Nat.pos_of_ne_zero hx)
      have h3 : 2 * (y % x) ≤ y := by
        have h4 := Nat.div_add_mod y x
        have h5 : x * 1 ≤ x * (y / x) :=
          Nat.mul_le_mul_left x (Nat.div_pos h1 (Nat.pos_of_ne_zero hx))
        omega
      rw [ih _ hm.le, Nat.gcd_rec x y]
      rw [pow_succ] at h2
      have := Nat.mul_le_mul_right x h3
      dsimp only
      nlinarith

namespace PolyTime
variable {α β γ : Type*} [Enc α] [Enc β] [Enc γ]

/-- The subtractor run on two functions. -/
theorem subFold {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) : PolyTime fun a =>
    ((g a).bits ++ (f a).bits).foldl (fun s _ => subStep s) (f a, g a, false, []) :=
  foldl (g := fun (_ : α) s (_ : Bool) => subStep s)
    (by unfold subStep; with_reducible_and_instances fun_prop)
    (by with_reducible_and_instances fun_prop)
        (by with_reducible_and_instances fun_prop) 6 fun a s x => by
      have h1 := size_div2_le s.1
      have h2 := size_div2_le s.2.1
      simp [subStep, size_prod s, size_prod s.2, size_prod s.2.2]; omega

@[fun_prop]
theorem decide_le {f g : α → ℕ} {_ : ∀ a, Decidable (f a ≤ g a)} (hf : PolyTime f)
    (hg : PolyTime g) : PolyTime fun a => decide (f a ≤ g a) :=
  (subFold hg hf).snd.snd.fst.not.congr fun a => by
    have h := foldl_subStep_le ((f a).bits ++ (g a).bits) (g a, f a, false, [])
      (lt_two_pow_digits _ _ le_rfl _) (by
        have := lt_two_pow_digits (f a) (f a) le_rfl (g a).bits
        rwa [List.length_append, add_comm, ← List.length_append] at this)
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.not_eq_true', h]
    simp

@[fun_prop]
theorem decide_lt {f g : α → ℕ} {_ : ∀ a, Decidable (f a < g a)} (hf : PolyTime f)
    (hg : PolyTime g) : PolyTime fun a => decide (f a < g a) :=
  decide_congr (p := fun a => ¬ g a ≤ f a) (decide_le hg hf).decide_not fun a => by omega

@[fun_prop]
theorem sub {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) : PolyTime fun a => f a - g a := by
  refine (branch (p := fun a => g a ≤ f a)
      (by with_reducible_and_instances fun_prop) (subFold hf hg).snd.snd.snd.ofDigits'
    (const' 0)).congr fun a => ?_
  split_ifs with h
  · rw [ofDigits, foldl_subStep_val _ _ (lt_two_pow_digits _ _ le_rfl _) (by simpa using h)]
    simp
  · omega

@[fun_prop]
theorem nat_max {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => max (f a) (g a) :=
  (branch (p := fun a => f a ≤ g a)
      (by with_reducible_and_instances fun_prop) hg hf).congr fun a => max_def _ _

@[fun_prop]
theorem nat_min {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => min (f a) (g a) :=
  (branch (p := fun a => f a ≤ g a)
      (by with_reducible_and_instances fun_prop) hf hg).congr fun a => min_def _ _

@[fun_prop]
theorem mul {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) : PolyTime fun a => f a * g a := by
  obtain ⟨q, hq⟩ := hg.size_le
  refine (foldr (g := fun a b n => Nat.bit false n + if b = true then g a else 0)
    (i := fun _ => 0)
        (by with_reducible_and_instances fun_prop) hf.bits (const' 0) (q + 7)
        fun a x s => ?_).congr fun a => ?_
  · have h1 := size_bit_le false s
    have h2 := size_add_le (Nat.bit false s) (if x = true then g a else 0)
    have h3 := hq a
    have h4 : q.eval (size a) ≤ q.eval (size a + size x) := eval_le (by omega)
    have h5 : size (0 : ℕ) = 1 := rfl
    simp only [Polynomial.eval_add, Polynomial.eval_ofNat]
    split_ifs at h2 ⊢ <;> omega
  · generalize f a = n
    induction n using Nat.binaryRec' with
    | zero => simp
    | bit b n hn ih =>
      rw [Nat.bits_append_bit n b hn, List.foldr_cons, ← ih]
      cases b <;> simp [Nat.bit_val] <;> ring

/-- Quotient and remainder. -/
theorem divMod {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => (f a / g a, f a % g a) := by
  have h : PolyTime fun a => (f a).bits.foldr (divStep (g a)) (0, 0) :=
    foldr (by unfold divStep; with_reducible_and_instances fun_prop) hf.bits (const' (0, 0)) 12
      fun a x s => by
      have h1 := size_bit_le true s.1
      have h2 := size_bit_le false s.1
      have h3 := size_bit_le x s.2
      have h4 := size_nat_mono (Nat.sub_le (Nat.bit x s.2) (g a))
      unfold divStep
      rw [size_prod s]
      split_ifs <;> simp only [size_pair, Polynomial.eval_ofNat] <;> omega
  refine (branch (p := fun a => g a = 0) (f := fun a => (0, f a))
      (by with_reducible_and_instances fun_prop) (by with_reducible_and_instances fun_prop)
    h).congr fun a => ?_
  split_ifs with h0
  · simp [h0]
  · rw [foldr_divStep (Nat.pos_of_ne_zero h0)]

@[fun_prop]
theorem div {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) : PolyTime fun a => f a / g a :=
  (divMod hf hg).fst

@[fun_prop]
theorem mod {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) : PolyTime fun a => f a % g a :=
  (divMod hf hg).snd

@[fun_prop]
theorem gcd {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => Nat.gcd (f a) (g a) := by
  refine (iterate (g := fun _ => gcdStep)
    (u := fun a => ⟨Nat.size (f a) + Nat.size (g a + f a)⟩) (i := fun a => (f a, g a + f a))
    (by unfold gcdStep; with_reducible_and_instances fun_prop)
        (by with_reducible_and_instances fun_prop)
        (by with_reducible_and_instances fun_prop) 0 fun a s => ?_).snd.congr
      fun a => ?_
  · have h := size_nat_mono (Nat.mod_le s.2 s.1)
    unfold gcdStep
    split_ifs
    · simp
    · simp [size_prod s]; omega
  · rw [gcdStep_iterate _ _ (by simp) (by
      rw [pow_add]; exact Nat.mul_lt_mul'' (Nat.lt_size_self _) (Nat.lt_size_self _))]
    simp

/-- Powers of two with a unary exponent. -/
@[fun_prop]
theorem two_pow {u : α → ℕ} (hu : PolyTime fun a => Unary.mk (u a)) :
    PolyTime fun a => 2 ^ u a :=
  (iterate (g := fun _ => Nat.bit false) (i := fun _ => 1)
      (by with_reducible_and_instances fun_prop) hu (const' 1) 6
    fun a s => by simpa using size_bit_le false s).congr fun a => by
      change _ = (Nat.bit false)^[u a] 1
      induction u a with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply', ← ih, pow_succ]; simp [Nat.bit_val]; ring

/-- Powers with a unary exponent. -/
@[fun_prop]
theorem pow {f u : α → ℕ} (hf : PolyTime f) (hu : PolyTime fun a => Unary.mk (u a)) :
    PolyTime fun a => f a ^ u a := by
  obtain ⟨q, hq⟩ := hf.size_le
  refine (iterate (g := fun a n => n * f a) (i := fun _ => 1)
      (by with_reducible_and_instances fun_prop) hu (const' 1) q
    fun a s => (size_mul_le _ _).trans (by have := hq a; omega)).congr fun a => ?_
  change _ = (fun n => n * f a)^[u a] 1
  induction u a with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ← ih, pow_succ]

/-! ## Integers -/

@[fun_prop]
theorem natAbs {x : α → ℤ} (hx : PolyTime x) : PolyTime fun a => (x a).natAbs :=
  snd (f := fun a => (decide (x a < 0), (x a).natAbs)) (hx.of_enc_eq fun _ => rfl)

/-- The sign bit. -/
theorem signBit {x : α → ℤ} (hx : PolyTime x) : PolyTime fun a => decide (x a < 0) :=
  fst (f := fun a => (decide (x a < 0), (x a).natAbs)) (hx.of_enc_eq fun _ => rfl)

@[fun_prop]
theorem decide_neg {x : α → ℤ} {_ : ∀ a, Decidable (x a < 0)} (hx : PolyTime x) :
    PolyTime fun a => decide (x a < 0) := hx.signBit.congr fun _ => by congr

/-- An integer from its sign and absolute value. -/
theorem ofSign {p : α → Prop} [DecidablePred p] {n : α → ℕ}
    (hp : PolyTime fun a => decide (p a)) (hn : PolyTime n) :
    PolyTime fun a => if p a then -(n a : ℤ) else n a := by
  have h : PolyTime fun a => (decide (p a ∧ ¬ n a = 0), n a) :=
    (hp.decide_and (decide_eq hn (const' 0)).decide_not).pair hn
  refine h.of_enc_eq fun a => congrArg (enc : Bool × ℕ → Tree)
    (?_ : (decide ((if p a then -(n a : ℤ) else n a) < 0),
      (if p a then -(n a : ℤ) else n a).natAbs) = _)
  split_ifs with h <;> simp [h, Nat.pos_iff_ne_zero]

@[fun_prop]
theorem intCast {n : α → ℕ} (hn : PolyTime n) : PolyTime fun a => (n a : ℤ) :=
  (ofSign (p := fun _ => False)
      (by with_reducible_and_instances fun_prop) hn).congr fun a => by simp

@[fun_prop]
theorem toNat {x : α → ℤ} (hx : PolyTime x) : PolyTime fun a => (x a).toNat :=
  (branch (p := fun a => x a < 0) hx.decide_neg (const' 0) hx.natAbs).congr fun a => by
    split_ifs <;> omega

@[fun_prop]
theorem int_neg {x : α → ℤ} (hx : PolyTime x) : PolyTime fun a => -x a :=
  (ofSign (p := fun a => ¬ x a < 0) hx.decide_neg.decide_not hx.natAbs).congr fun a => by
    split_ifs <;> omega

@[fun_prop]
theorem int_add {x y : α → ℤ} (hx : PolyTime x) (hy : PolyTime y) :
    PolyTime fun a => x a + y a := by
  have h1 := ofSign (p := fun a => x a < 0) (n := fun a => (x a).natAbs + (y a).natAbs)
    (by with_reducible_and_instances fun_prop) (by with_reducible_and_instances fun_prop)
  have h2 := ofSign (p := fun a => x a < 0) (n := fun a => (x a).natAbs - (y a).natAbs)
    (by with_reducible_and_instances fun_prop) (by with_reducible_and_instances fun_prop)
  have h3 := ofSign (p := fun a => y a < 0) (n := fun a => (y a).natAbs - (x a).natAbs)
    (by with_reducible_and_instances fun_prop) (by with_reducible_and_instances fun_prop)
  refine (branch (p := fun a => decide (x a < 0) = decide (y a < 0))
      (by with_reducible_and_instances fun_prop) h1
    (branch (p := fun a => (y a).natAbs ≤ (x a).natAbs)
        (by with_reducible_and_instances fun_prop) h2 h3)).congr fun a => ?_
  simp only [decide_eq_decide]
  split_ifs <;> omega

@[fun_prop]
theorem int_sub {x y : α → ℤ} (hx : PolyTime x) (hy : PolyTime y) :
    PolyTime fun a => x a - y a := (hx.int_add hy.int_neg).congr fun _ => sub_eq_add_neg _ _

@[fun_prop]
theorem int_mul {x y : α → ℤ} (hx : PolyTime x) (hy : PolyTime y) :
    PolyTime fun a => x a * y a := by
  refine (ofSign (p := fun a => ¬ decide (x a < 0) = decide (y a < 0))
    (n := fun a => (x a).natAbs * (y a).natAbs) (by with_reducible_and_instances fun_prop)
        (by with_reducible_and_instances fun_prop)).congr fun a => ?_
  have h : ∀ z : ℤ, (z.natAbs : ℤ) = if z < 0 then -z else z := fun z => by split_ifs <;> omega
  simp only [decide_eq_decide, Nat.cast_mul, h]
  by_cases h1 : x a < 0 <;> by_cases h2 : y a < 0 <;> simp [h1, h2]

@[fun_prop]
theorem int_decide_lt {x y : α → ℤ} {_ : ∀ a, Decidable (x a < y a)} (hx : PolyTime x)
    (hy : PolyTime y) : PolyTime fun a => decide (x a < y a) :=
  decide_congr (p := fun a => x a - y a < 0) (hx.int_sub hy).decide_neg fun a => by omega

@[fun_prop]
theorem int_decide_le {x y : α → ℤ} {_ : ∀ a, Decidable (x a ≤ y a)} (hx : PolyTime x)
    (hy : PolyTime y) : PolyTime fun a => decide (x a ≤ y a) :=
  decide_congr (p := fun a => ¬ y a < x a) (int_decide_lt hy hx).decide_not fun a => by omega

@[fun_prop]
theorem int_max {x y : α → ℤ} (hx : PolyTime x) (hy : PolyTime y) :
    PolyTime fun a => max (x a) (y a) :=
  (branch (p := fun a => x a ≤ y a)
      (by with_reducible_and_instances fun_prop) hy hx).congr fun a => max_def _ _

@[fun_prop]
theorem int_min {x y : α → ℤ} (hx : PolyTime x) (hy : PolyTime y) :
    PolyTime fun a => min (x a) (y a) :=
  (branch (p := fun a => x a ≤ y a)
      (by with_reducible_and_instances fun_prop) hx hy).congr fun a => min_def _ _

@[fun_prop]
theorem int_sum {l : α → List ℤ} (hl : PolyTime l) : PolyTime fun a => (l a).sum :=
  (foldr (g := fun _ x s => x + s) (i := fun _ => 0)
      (by with_reducible_and_instances fun_prop) hl (const' 0) .X
    fun a x s => by have := size_int_add_le x s; simp; omega).congr fun a => by
      induction l a <;> simp_all

/-! ## Rational numbers -/

@[fun_prop]
theorem num {x : α → ℚ} (hx : PolyTime x) : PolyTime fun a => (x a).num :=
  fst (f := fun a => ((x a).num, (x a).den)) (hx.of_enc_eq fun _ => rfl)

@[fun_prop]
theorem den {x : α → ℚ} (hx : PolyTime x) : PolyTime fun a => (x a).den :=
  snd (f := fun a => ((x a).num, (x a).den)) (hx.of_enc_eq fun _ => rfl)

/-- Reduction of a fraction. -/
@[fun_prop]
theorem mkRat' {p : α → ℤ} {q : α → ℕ} (hp : PolyTime p) (hq : PolyTime q) :
    PolyTime fun a => mkRat (p a) (q a) := by
  have h1 := ofSign (p := fun a => p a < 0)
    (n := fun a => (p a).natAbs / (p a).natAbs.gcd (q a)) (by with_reducible_and_instances fun_prop)
        (by with_reducible_and_instances fun_prop)
  have h : PolyTime fun a => if q a = 0 then ((0 : ℤ), 1) else
      (if p a < 0 then -(((p a).natAbs / (p a).natAbs.gcd (q a) : ℕ) : ℤ)
        else (((p a).natAbs / (p a).natAbs.gcd (q a) : ℕ) : ℤ),
        q a / (p a).natAbs.gcd (q a)) := by with_reducible_and_instances fun_prop
  refine h.of_enc_eq fun a => congrArg (enc : ℤ × ℕ → Tree)
    (?_ : ((mkRat (p a) (q a)).num, (mkRat (p a) (q a)).den) = _)
  rw [Rat.mkRat_def]
  split_ifs with h0 h1
  · rfl
  all_goals
    rw [Rat.normalize_eq]
    refine Prod.ext ?_ rfl
    generalize p a = z at *
    obtain ⟨c, hc⟩ := Nat.gcd_dvd_left z.natAbs (q a)
    have hg : 0 < z.natAbs.gcd (q a) := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero h0)
    change z / ((z.natAbs.gcd (q a) : ℕ) : ℤ) = _
    generalize z.natAbs.gcd (q a) = g at *
    rw [hc, Nat.mul_div_cancel_left _ hg]
    have hz : z = g * (if z < 0 then -(c : ℤ) else c) := by
      have : (z.natAbs : ℤ) = g * c := by exact_mod_cast hc
      split_ifs; all_goals (try simp only [mul_neg]); all_goals omega
    rw [hz, Int.mul_ediv_cancel_left _ (by exact_mod_cast hg.ne')]
    simp [h1]

@[fun_prop]
theorem ratCastInt {p : α → ℤ} (hp : PolyTime p) : PolyTime fun a => (p a : ℚ) :=
  (hp.mkRat' (const' 1)).congr fun a => by rw [Rat.mkRat_eq_div]; simp

@[fun_prop]
theorem ratCastNat {n : α → ℕ} (hn : PolyTime n) : PolyTime fun a => (n a : ℚ) :=
  hn.intCast.ratCastInt.congr fun a => by simp

@[fun_prop]
theorem rat_mul {x y : α → ℚ} (hx : PolyTime x) (hy : PolyTime y) :
    PolyTime fun a => x a * y a :=
  (mkRat' (p := fun a => (x a).num * (y a).num) (q := fun a => (x a).den * (y a).den)
    (by with_reducible_and_instances fun_prop)
        (by with_reducible_and_instances fun_prop)).congr fun _ => Rat.mul_def' _ _

@[fun_prop]
theorem rat_add {x y : α → ℚ} (hx : PolyTime x) (hy : PolyTime y) :
    PolyTime fun a => x a + y a :=
  (mkRat' (p := fun a => (x a).num * (y a).den + (y a).num * (x a).den)
    (q := fun a => (x a).den * (y a).den) (by with_reducible_and_instances fun_prop)
        (by with_reducible_and_instances fun_prop)).congr
      fun _ => Rat.add_def' _ _

@[fun_prop]
theorem rat_neg {x : α → ℚ} (hx : PolyTime x) : PolyTime fun a => -x a :=
  (rat_mul (const' (-1)) hx).congr fun a => by simp

@[fun_prop]
theorem rat_sub {x y : α → ℚ} (hx : PolyTime x) (hy : PolyTime y) :
    PolyTime fun a => x a - y a := (hx.rat_add hy.rat_neg).congr fun _ => sub_eq_add_neg _ _

@[fun_prop]
theorem rat_inv {x : α → ℚ} (hx : PolyTime x) : PolyTime fun a => (x a)⁻¹ := by
  refine (mkRat' (p := fun a => if (x a).num < 0 then -((x a).den : ℤ) else (x a).den)
    (q := fun a => (x a).num.natAbs) (by with_reducible_and_instances fun_prop)
        (by with_reducible_and_instances fun_prop)).congr fun a => ?_
  generalize x a = r
  rw [Rat.mkRat_eq_div]
  conv_lhs => rw [← Rat.num_div_den r, inv_div]
  have h : ((r.num.natAbs : ℕ) : ℚ) = if r.num < 0 then -(r.num : ℚ) else r.num := by
    have : (r.num.natAbs : ℤ) = if r.num < 0 then -r.num else r.num := by split_ifs <;> omega
    have := congrArg (Int.cast : ℤ → ℚ) this
    rw [Int.cast_natCast] at this
    rw [this]; split_ifs <;> simp
  rw [h]
  split_ifs <;> simp [neg_div_neg_eq]

@[fun_prop]
theorem rat_div {x y : α → ℚ} (hx : PolyTime x) (hy : PolyTime y) :
    PolyTime fun a => x a / y a := (hx.rat_mul hy.rat_inv).congr fun _ => div_eq_mul_inv _ _

@[fun_prop]
theorem rat_decide_le {x y : α → ℚ} {_ : ∀ a, Decidable (x a ≤ y a)} (hx : PolyTime x)
    (hy : PolyTime y) : PolyTime fun a => decide (x a ≤ y a) :=
  decide_congr (p := fun a => (x a).num * (y a).den ≤ (y a).num * (x a).den)
      (by with_reducible_and_instances fun_prop)
    fun a => Rat.le_iff _ _

@[fun_prop]
theorem rat_decide_lt {x y : α → ℚ} {_ : ∀ a, Decidable (x a < y a)} (hx : PolyTime x)
    (hy : PolyTime y) : PolyTime fun a => decide (x a < y a) :=
  decide_congr (p := fun a => (x a).num * (y a).den < (y a).num * (x a).den)
      (by with_reducible_and_instances fun_prop)
    fun a => Rat.lt_iff _ _

@[fun_prop]
theorem rat_max {x y : α → ℚ} (hx : PolyTime x) (hy : PolyTime y) :
    PolyTime fun a => max (x a) (y a) :=
  (branch (p := fun a => x a ≤ y a)
      (by with_reducible_and_instances fun_prop) hy hx).congr fun a => max_def _ _

@[fun_prop]
theorem rat_min {x y : α → ℚ} (hx : PolyTime x) (hy : PolyTime y) :
    PolyTime fun a => min (x a) (y a) :=
  (branch (p := fun a => x a ≤ y a)
      (by with_reducible_and_instances fun_prop) hx hy).congr fun a => min_def _ _

/-! ## Automation test -/

example : PolyTime fun a : List (ℕ × ℚ) × ℤ =>
    if (a.1.map fun x => x.1 * 2).sum ≤ 7 ∧ a.2 ≠ 0 then
      (a.1.filter fun x => decide (x.2 < (a.2 : ℚ))).length + 1
    else (a.1.getD (a.2.toNat % 5) (3, 1 / 2)).2.den := by with_reducible_and_instances fun_prop

end PolyTime
end ChordalToughnessUnderEdgeDeletions
end
end
