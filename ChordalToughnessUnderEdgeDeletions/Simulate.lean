/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChordalToughnessUnderEdgeDeletions.Feasible
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Finite.Lattice

/-! # Simulation of Turing machines

Every function on bit strings with a polynomial-time machine in the sense of Mathlib belongs to
the calculus `PolyTime`. The configurations of the machine are encoded as trees, one step is a
function of the calculus, and the machine runs for a polynomial number of steps.

Adapted from the package `TwoSidesColouringNumbersDeepen3` by the same author (Apache-2.0). -/
@[expose] public section
noncomputable section
open Function
namespace ChordalToughnessUnderEdgeDeletions

/-! ## Finite types -/

/-- A finite type has an encoding that determines the value. -/
theorem exists_lawfulEnc (F : Type) [Finite F] : ∃ _ : Enc F, LawfulEnc F := by
  obtain ⟨n, ⟨i⟩⟩ := Finite.exists_equiv_fin F
  refine ⟨⟨fun x => enc (i x)⟩, @LawfulEnc.mk _ (_) fun x y h => ?_⟩
  exact i.injective (LawfulEnc.inj (α := Fin n) h)

theorem exists_size_le (F : Type) [Finite F] [Enc F] : ∃ C : ℕ, ∀ x : F, size x ≤ C := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun x : F => size x).bddAbove
  exact ⟨C, fun x => hC ⟨x, rfl⟩⟩

namespace PolyTime
variable {α β F : Type} [Enc α] [Enc β] [Enc F]

/-- Case distinction on an element of a finite type. -/
theorem finiteCases [Finite F] [LawfulEnc F] {g : α → F → β}
    (h : ∀ x, PolyTime fun a => g a x) : PolyTime fun p : α × F => g p.1 p.2 := by
  classical
  rcases isEmpty_or_nonempty β with hβ | ⟨⟨b⟩⟩
  · exact ⟨.skip, 0, fun p => (hβ.false (g p.1 p.2)).elim⟩
  have := Fintype.ofFinite F
  have key : ∀ l : List F, ∃ f : α × F → β, PolyTime f ∧ ∀ p, p.2 ∈ l → f p = g p.1 p.2 := by
    intro l
    induction l with
    | nil => exact ⟨fun _ => b, const' b, fun p hp => absurd hp List.not_mem_nil⟩
    | cons x l ih =>
      obtain ⟨f, hf, h1⟩ := ih
      refine ⟨fun p => if p.2 = x then g p.1 x else f p,
        branch (decide_eq (snd id') (const' x)) ((h x).comp' (fst id')) hf, fun p hp => ?_⟩
      by_cases hx : p.2 = x
      · simp [hx]
      · simp only [hx, ite_false]
        exact h1 p ((List.mem_cons.1 hp).resolve_left hx)
  obtain ⟨f, hf, h1⟩ := key Finset.univ.toList
  exact hf.congr fun p => (h1 p (by simp)).symm

/-- Every function on a finite type. -/
theorem ofFinite [Finite F] [LawfulEnc F] (f : F → β) : PolyTime f :=
  (finiteCases (α := Unit) (g := fun _ x => f x) fun x => const' (f x)).comp'
    ((const' ()).pair id')

/-- The value of a polynomial at a unary number. -/
theorem mk_eval (p : Polynomial ℕ) {f : α → ℕ} (hf : PolyTime fun a => Unary.mk (f a)) :
    PolyTime fun a => Unary.mk (p.eval (f a)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact (mk_add hp hq).congr fun a => by rw [Polynomial.eval_add]
  | monomial n c =>
    have h : ∀ n : ℕ, PolyTime fun a => Unary.mk (f a ^ n) := by
      intro n
      induction n with
      | zero => exact (const' (⟨1⟩ : Unary)).congr fun a => by rw [pow_zero]
      | succ n ih => exact (mk_mul ih hf).congr fun a => by rw [pow_succ]
    exact (mk_mul (const' (⟨c⟩ : Unary)) (h n)).congr fun a => by rw [Polynomial.eval_monomial]

end PolyTime

/-! ## Stacks -/

/-- The stacks of a machine. -/
structure StackFam {K : Type} (Γ : K → Type) : Type where
  /-- The stack with a given name. -/
  fn : ∀ k, List (Γ k)

section stackFam
variable {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type} [∀ k, Enc (Γ k)]

/-- The trees of the stacks, in a fixed order. -/
def stackTrees (S : StackFam Γ) : List Tree :=
  (Finset.univ : Finset K).toList.map fun k => enc (S.fn k)

/-- The encoding of the stacks as a list of trees. -/
instance stackFamEnc : Enc (StackFam Γ) := ⟨fun S => enc (stackTrees S)⟩

omit [DecidableEq K] in
theorem polyTime_stackTrees : PolyTime (stackTrees : StackFam Γ → List Tree) :=
  PolyTime.id'.of_enc_eq fun _ => rfl

omit [DecidableEq K] in
theorem exists_index (k : K) : ∃ i, ∃ h : i < (Finset.univ : Finset K).toList.length,
    (Finset.univ : Finset K).toList[i] = k :=
  List.getElem_of_mem (by simp)

omit [DecidableEq K] in
theorem polyTime_stack (k : K) : PolyTime fun S : StackFam Γ => S.fn k := by
  obtain ⟨i, hi, h⟩ := exists_index k
  refine (polyTime_stackTrees.getD (PolyTime.const' i) (PolyTime.const' Tree.nil)).of_enc_eq
    fun S => ?_
  have : (stackTrees S).getD i Tree.nil = enc (S.fn k) := by
    rw [stackTrees, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, h]
  rw [this]; rfl

/-- The stacks with the stack `k` replaced. -/
def setStack (k : K) (S : StackFam Γ) (l : List (Γ k)) : StackFam Γ :=
  ⟨update S.fn k l⟩

omit [Fintype K] [∀ k, Enc (Γ k)] in
theorem setStack_self (k : K) (S : StackFam Γ) (l : List (Γ k)) : (setStack k S l).fn k = l :=
  update_self ..

omit [Fintype K] [∀ k, Enc (Γ k)] in
theorem setStack_of_ne {j k : K} (h : j ≠ k) (S : StackFam Γ) (l : List (Γ k)) :
    (setStack k S l).fn j = S.fn j :=
  update_of_ne h ..

theorem stackTrees_setStack {k : K} {i : ℕ} (hi : i < (Finset.univ : Finset K).toList.length)
    (h : (Finset.univ : Finset K).toList[i] = k) (S : StackFam Γ) (l : List (Γ k)) :
    stackTrees (setStack k S l) = (stackTrees S).set i (enc l) := by
  refine List.ext_getElem (by simp [stackTrees]) fun j h1 h2 => ?_
  simp only [stackTrees, List.length_map] at h1
  rw [List.getElem_set]
  simp only [stackTrees, List.getElem_map]
  split_ifs with hj
  · subst hj; subst h; rw [setStack_self]
  · have : (Finset.univ : Finset K).toList[j] ≠ k := fun e =>
      hj ((Finset.nodup_toList _).getElem_inj_iff.1 (h.trans e.symm))
    rw [setStack_of_ne this]

theorem polyTime_setStack (k : K) :
    PolyTime fun p : StackFam Γ × List (Γ k) => setStack k p.1 p.2 := by
  obtain ⟨i, hi, h⟩ := exists_index k
  exact ((polyTime_stackTrees.comp' (PolyTime.fst PolyTime.id')).set (PolyTime.const' i)
    (PolyTime.enc'.comp' (PolyTime.snd PolyTime.id'))).of_enc_eq fun p =>
      congrArg (enc : List Tree → Tree) (stackTrees_setStack hi h p.1 p.2)

omit [DecidableEq K] in
theorem size_stacks (S : StackFam Γ) : size S = 1 + ∑ k, (1 + size (S.fn k)) := by
  have h : ∀ l : List K, size (l.map fun k => enc (S.fn k)) =
      1 + (l.map fun k => 1 + size (S.fn k)).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons k l ih =>
      rw [List.map_cons, size_cons, ih, List.map_cons, List.sum_cons]
      change 1 + size (S.fn k) + _ = _
      omega
  rw [← Finset.sum_map_toList]
  exact h _

theorem size_setStack {k : K} {S : StackFam Γ} {l : List (Γ k)} {C : ℕ}
    (h : size l ≤ size (S.fn k) + C) : size (setStack k S l) ≤ size S + C := by
  rw [size_stacks, size_stacks]
  have h1 : ∑ j, (1 + size ((setStack k S l).fn j)) ≤
      ∑ j, (1 + size (S.fn j) + if j = k then C else 0) := by
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j = k
    · subst hj
      rw [setStack_self, ite_eq_left rfl]
      omega
    · rw [setStack_of_ne hj]
      omega
  have h2 : ∑ j, (1 + size (S.fn j) + if j = k then C else 0) =
      ∑ j, (1 + size (S.fn j)) + C := by
    rw [Finset.sum_add_distrib (f := fun j => 1 + size (S.fn j)), Finset.sum_ite_eq']
    simp
  omega

end stackFam

/-! ## One step of a machine -/

open Turing

section machine
variable {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type} [∀ k, Enc (Γ k)]
  [∀ k, LawfulEnc (Γ k)] [∀ k, Finite (Γ k)] {Λ σ : Type} [Enc Λ] [LawfulEnc Λ] [Finite Λ]
  [Enc σ] [LawfulEnc σ] [Finite σ]

/-- A configuration as a triple. -/
def triple {K : Type} {Γ : K → Type} {Λ σ : Type} (c : TM2.Cfg Γ Λ σ) :
    Option Λ × σ × StackFam Γ := (c.l, c.var, ⟨c.stk⟩)

/-- The value of a statement as a function of the state and the stacks. -/
def runStmt {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (q : TM2.Stmt Γ Λ σ)
    (p : σ × StackFam Γ) : Option Λ × σ × StackFam Γ := triple (TM2.stepAux q p.1 p.2.fn)

omit [DecidableEq K] [∀ k, LawfulEnc (Γ k)] [∀ k, Finite (Γ k)] [LawfulEnc σ] [Finite σ] in
theorem polyTime_top (k : K) : PolyTime fun p : σ × StackFam Γ => p.2.fn k :=
  (polyTime_stack k).comp' (f := fun p : σ × StackFam Γ => p.2) (PolyTime.snd PolyTime.id')

omit [DecidableEq K] in
theorem polyTime_update (k : K) (f : σ → Option (Γ k) → σ) :
    PolyTime fun p : σ × StackFam Γ => f p.1 (p.2.fn k).head? := by
  have h1 : PolyTime fun x : σ × Option (Γ k) => f x.1 x.2 := PolyTime.ofFinite _
  have h2 : PolyTime fun p : σ × StackFam Γ => (p.1, (p.2.fn k).head?) :=
    (PolyTime.fst PolyTime.id').pair (polyTime_top k).head?
  exact h1.comp' h2

omit [LawfulEnc Λ] [Finite Λ] in
theorem polyTime_runStmt (q : TM2.Stmt Γ Λ σ) :
    PolyTime (runStmt q) := by
  have h1 : PolyTime fun p : σ × StackFam Γ => p.1 := PolyTime.fst PolyTime.id'
  have h2 : PolyTime fun p : σ × StackFam Γ => p.2 := PolyTime.snd PolyTime.id'
  induction q with
  | push k f q ih =>
    have h3 : PolyTime fun p : σ × StackFam Γ => f p.1 := (PolyTime.ofFinite f).comp' h1
    have h4 : PolyTime fun p : σ × StackFam Γ => f p.1 :: p.2.fn k := h3.cons (polyTime_top k)
    have h5 : PolyTime fun p : σ × StackFam Γ => (p.2, f p.1 :: p.2.fn k) := h2.pair h4
    have h6 : PolyTime fun p : σ × StackFam Γ => setStack k p.2 (f p.1 :: p.2.fn k) :=
      (polyTime_setStack k).comp' h5
    exact (ih.comp' (h1.pair h6)).congr fun p => rfl
  | peek k f q ih => exact (ih.comp' ((polyTime_update k f).pair h2)).congr fun p => rfl
  | pop k f q ih =>
    have h4 : PolyTime fun p : σ × StackFam Γ => (p.2.fn k).tail := (polyTime_top k).tail
    have h5 : PolyTime fun p : σ × StackFam Γ => (p.2, (p.2.fn k).tail) := h2.pair h4
    have h6 : PolyTime fun p : σ × StackFam Γ => setStack k p.2 (p.2.fn k).tail :=
      (polyTime_setStack k).comp' h5
    exact (ih.comp' ((polyTime_update k f).pair h6)).congr fun p => rfl
  | load f q ih =>
    have h3 : PolyTime fun p : σ × StackFam Γ => f p.1 := (PolyTime.ofFinite f).comp' h1
    exact (ih.comp' (h3.pair h2)).congr fun p => rfl
  | branch f q₁ q₂ ih₁ ih₂ =>
    have h3 : PolyTime fun p : σ × StackFam Γ => f p.1 := (PolyTime.ofFinite f).comp' h1
    refine (PolyTime.cond h3 ih₁ ih₂).congr fun p => ?_
    have h : runStmt (.branch f q₁ q₂) p = triple (cond (f p.1) (TM2.stepAux q₁ p.1 p.2.fn)
      (TM2.stepAux q₂ p.1 p.2.fn)) := rfl
    rw [h]
    cases f p.1 <;> rfl
  | goto f =>
    have h3 : PolyTime fun p : σ × StackFam Γ => f p.1 := (PolyTime.ofFinite f).comp' h1
    exact (h3.some'.pair (h1.pair h2)).congr fun p => rfl
  | halt => exact ((PolyTime.const' (none : Option Λ)).pair (h1.pair h2)).congr fun p => rfl

omit [∀ k, LawfulEnc (Γ k)] [∀ k, Finite (Γ k)] [Enc Λ] [LawfulEnc Λ] [Finite Λ] [Enc σ]
  [LawfulEnc σ] in
theorem size_stepAux (q : TM2.Stmt Γ Λ σ) : ∃ C : ℕ, ∀ (v : σ) (S : StackFam Γ),
    size (StackFam.mk (TM2.stepAux q v S.fn).stk) ≤ size S + C := by
  induction q with
  | push k f q ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨D, hD⟩ := (Set.finite_range fun v => size (f v)).bddAbove
    refine ⟨1 + D + C, fun v S => (hC v (setStack k S (f v :: S.fn k))).trans ?_⟩
    have h1 : size (f v) ≤ D := hD ⟨v, rfl⟩
    have := size_setStack (k := k) (S := S) (l := f v :: S.fn k) (C := 1 + D)
      (by rw [size_cons]; omega)
    omega
  | peek k f q ih => obtain ⟨C, hC⟩ := ih; exact ⟨C, fun v S => hC _ S⟩
  | pop k f q ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨C, fun v S => (hC _ (setStack k S (S.fn k).tail)).trans ?_⟩
    have := size_setStack (k := k) (S := S) (l := (S.fn k).tail) (C := 0) (size_tail_le _)
    omega
  | load f q ih => obtain ⟨C, hC⟩ := ih; exact ⟨C, fun v S => hC _ S⟩
  | branch f q₁ q₂ ih₁ ih₂ =>
    obtain ⟨C, hC⟩ := ih₁
    obtain ⟨D, hD⟩ := ih₂
    refine ⟨C + D, fun v S => ?_⟩
    have h : TM2.stepAux (.branch f q₁ q₂) v S.fn =
      cond (f v) (TM2.stepAux q₁ v S.fn) (TM2.stepAux q₂ v S.fn) := rfl
    rw [h]
    cases f v
    · exact (hD v S).trans (by omega)
    · exact (hC v S).trans (by omega)
  | goto f => exact ⟨0, fun v S => le_rfl⟩
  | halt => exact ⟨0, fun v S => le_rfl⟩

/-- One step of the machine; a halted configuration stays as it is. -/
def totalStep {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (m : Λ → TM2.Stmt Γ Λ σ)
    (c : Option Λ × σ × StackFam Γ) : Option Λ × σ × StackFam Γ :=
  match c.1 with
  | none => c
  | some l => runStmt (m l) c.2

theorem polyTime_labels (m : Λ → TM2.Stmt Γ Λ σ) :
    PolyTime fun p : (σ × StackFam Γ) × Λ => runStmt (m p.2) p.1 :=
  PolyTime.finiteCases (g := fun p l => runStmt (m l) p) fun l => polyTime_runStmt (m l)

theorem polyTime_labels' (m : Λ → TM2.Stmt Γ Λ σ) :
    PolyTime fun p : (Option Λ × σ × StackFam Γ) × Λ => runStmt (m p.2) p.1.2 := by
  have h2 : PolyTime fun p : (Option Λ × σ × StackFam Γ) × Λ => (p.1.2, p.2) :=
    (PolyTime.snd (PolyTime.fst PolyTime.id')).pair (PolyTime.snd PolyTime.id')
  have h3 := (polyTime_labels m).comp' h2
  exact h3.congr fun p => rfl

theorem polyTime_totalStep (m : Λ → TM2.Stmt Γ Λ σ) : PolyTime (totalStep m) := by
  have h1 : PolyTime fun c : Option Λ × σ × StackFam Γ => c.1 := PolyTime.fst PolyTime.id'
  have h4 := PolyTime.optionCase (f := fun c => c) (g := fun c l => runStmt (m l) c.2) h1
    PolyTime.id' (polyTime_labels' m)
  refine h4.congr fun c => ?_
  obtain ⟨_ | l, v, S⟩ := c
  · rfl
  · rfl

omit [∀ k, LawfulEnc (Γ k)] [∀ k, Finite (Γ k)] [LawfulEnc Λ] [LawfulEnc σ] in
theorem size_totalStep (m : Λ → TM2.Stmt Γ Λ σ) : ∃ C : ℕ, ∀ c, size (totalStep m c) ≤
    size c + C := by
  obtain ⟨A, hA⟩ := exists_size_le (Option Λ)
  obtain ⟨B, hB⟩ := exists_size_le σ
  choose D hD using fun l => size_stepAux (m l)
  obtain ⟨E, hE⟩ := (Set.finite_range D).bddAbove
  refine ⟨A + B + E, fun c => ?_⟩
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => exact Nat.le_add_right _ _
  | some l =>
    change size (triple (TM2.stepAux (m l) v S.fn)) ≤ _
    have h1 := hA (TM2.stepAux (m l) v S.fn).l
    have h2 := hB (TM2.stepAux (m l) v S.fn).var
    have h3 := hD l v S
    have h4 : D l ≤ E := hE ⟨l, rfl⟩
    rw [triple, size_pair, size_pair, size_pair, size_pair]
    omega

/-- Running the machine for a number of steps given in unary. -/
theorem polyTime_run (m : Λ → TM2.Stmt Γ Λ σ) {α : Type} [Enc α] {u : α → Unary}
    {i : α → Option Λ × σ × StackFam Γ} (hu : PolyTime u) (hi : PolyTime i) :
    PolyTime fun a => (totalStep m)^[(u a).val] (i a) := by
  obtain ⟨C, hC⟩ := size_totalStep m
  exact PolyTime.iterate (g := fun _ c => totalStep m c)
    ((polyTime_totalStep m).comp' (PolyTime.snd PolyTime.id')) hu hi (.C C)
    fun a s => by simpa using hC s

end machine

section run
variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

theorem iterate_none {α : Type} (f : α → Option α) (n : ℕ) :
    (flip Bind.bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply]; exact ih

theorem totalStep_iterate (m : Λ → TM2.Stmt Γ Λ σ) (n : ℕ) : ∀ c c' : TM2.Cfg Γ Λ σ,
    (flip Bind.bind (TM2.step m))^[n] (some c) = some c' →
      (totalStep m)^[n] (triple c) = triple c' := by
  induction n with
  | zero => intro c c' h; exact congrArg triple (Option.some.inj h)
  | succ n ih =>
    intro c c' h
    rw [iterate_succ_apply] at h ⊢
    obtain ⟨l, v, S⟩ := c
    cases l with
    | none =>
      have : (flip Bind.bind (TM2.step m))^[n] none = some c' := h
      rw [iterate_none] at this
      exact absurd this (by simp)
    | some l => exact ih (TM2.stepAux (m l) v S) c' h

theorem totalStep_halted (m : Λ → TM2.Stmt Γ Λ σ) (n : ℕ) {c : Option Λ × σ × StackFam Γ}
    (h : c.1 = none) : (totalStep m)^[n] c = c := by
  refine iterate_fixed ?_ n
  rw [totalStep, h]

theorem totalStep_of_halts (m : Λ → TM2.Stmt Γ Λ σ) {n N : ℕ} {c c' : TM2.Cfg Γ Λ σ}
    (h : (flip Bind.bind (TM2.step m))^[n] (some c) = some c') (hl : c'.l = none) (hn : n ≤ N) :
    (totalStep m)^[N] (triple c) = triple c' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm, iterate_add_apply, totalStep_iterate m n c c' h]
  exact totalStep_halted m d hl

end run

/-! ## Restricting the alphabets to finite sets -/

section restrict
variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- The symbols that a statement pushes. -/
def pushed : TM2.Stmt Γ Λ σ → Set (Σ k, Γ k)
  | .push k f q => (Set.range fun v => ⟨k, f v⟩) ∪ pushed q
  | .peek _ _ q => pushed q
  | .pop _ _ q => pushed q
  | .load _ q => pushed q
  | .branch _ q₁ q₂ => pushed q₁ ∪ pushed q₂
  | .goto _ => ∅
  | .halt => ∅

omit [DecidableEq K] in
theorem finite_pushed [Finite σ] (q : TM2.Stmt Γ Λ σ) : (pushed q).Finite := by
  induction q with
  | push k f q ih => exact (Set.finite_range _).union ih
  | peek k f q ih => exact ih
  | pop k f q ih => exact ih
  | load f q ih => exact ih
  | branch f q₁ q₂ ih₁ ih₂ => exact ih₁.union ih₂
  | goto f => exact Set.finite_empty
  | halt => exact Set.finite_empty

/-- The alphabets restricted to a set of symbols. -/
abbrev SubAlphabet (A : Set (Σ k, Γ k)) (k : K) : Type := {g : Γ k // (⟨k, g⟩ : Σ k, Γ k) ∈ A}

/-- A statement as a statement over the restricted alphabets. -/
def restrict (A : Set (Σ k, Γ k)) : (q : TM2.Stmt Γ Λ σ) → (∀ x ∈ pushed q, x ∈ A) →
    TM2.Stmt (SubAlphabet A) Λ σ
  | .push k f q, h => .push k (fun v => ⟨f v, h _ (Or.inl ⟨v, rfl⟩)⟩)
      (restrict A q fun x hx => h x (Or.inr hx))
  | .peek k f q, h => .peek k (fun v o => f v (o.map Subtype.val)) (restrict A q fun x hx => h x hx)
  | .pop k f q, h => .pop k (fun v o => f v (o.map Subtype.val)) (restrict A q fun x hx => h x hx)
  | .load f q, h => .load f (restrict A q fun x hx => h x hx)
  | .branch f q₁ q₂, h => .branch f (restrict A q₁ fun x hx => h x (Or.inl hx))
      (restrict A q₂ fun x hx => h x (Or.inr hx))
  | .goto f, _ => .goto f
  | .halt, _ => .halt

/-- The configuration over the full alphabets. -/
def extend {A : Set (Σ k, Γ k)} (c : TM2.Cfg (SubAlphabet A) Λ σ) : TM2.Cfg Γ Λ σ :=
  ⟨c.l, c.var, fun k => (c.stk k).map Subtype.val⟩

theorem map_update {A : Set (Σ k, Γ k)} (S : ∀ k, List (SubAlphabet A k)) (k : K)
    (l : List (SubAlphabet A k)) : (fun j => (update S k l j).map Subtype.val) =
      update (fun j => (S j).map Subtype.val) k (l.map Subtype.val) :=
  funext fun j => apply_update (fun _ x => List.map Subtype.val x) S k l j

theorem stepAux_extend {A : Set (Σ k, Γ k)} (q : TM2.Stmt Γ Λ σ) (h : ∀ x ∈ pushed q, x ∈ A) :
    ∀ (v : σ) (S : ∀ k, List (SubAlphabet A k)),
      TM2.stepAux q v (fun k => (S k).map Subtype.val) =
        extend (TM2.stepAux (restrict A q h) v S) := by
  induction q with
  | push k f q ih =>
    intro v S
    have h1 := ih (fun x hx => h x (Or.inr hx)) v
      (update S k (⟨f v, h _ (Or.inl ⟨v, rfl⟩)⟩ :: S k))
    rw [map_update] at h1
    exact h1
  | peek k f q ih =>
    intro v S
    have h1 := ih (fun x hx => h x hx) (f v ((S k).head?.map Subtype.val)) S
    rw [← List.head?_map] at h1
    exact h1.trans (by rw [List.head?_map]; rfl)
  | pop k f q ih =>
    intro v S
    have h1 := ih (fun x hx => h x hx) (f v ((S k).head?.map Subtype.val))
      (update S k (S k).tail)
    rw [map_update, ← List.head?_map, List.map_tail] at h1
    exact h1.trans (by rw [List.head?_map]; rfl)
  | load f q ih => intro v S; exact ih h _ S
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v S
    have h1 := ih₁ (fun x hx => h x (Or.inl hx)) v S
    have h2 := ih₂ (fun x hx => h x (Or.inr hx)) v S
    simp only [restrict, TM2.stepAux]
    cases f v
    · exact h2
    · exact h1
  | goto f => intro v S; rfl
  | halt => intro v S; rfl

theorem iterate_extend {A : Set (Σ k, Γ k)} (m : Λ → TM2.Stmt Γ Λ σ)
    (h : ∀ l, ∀ x ∈ pushed (m l), x ∈ A) (n : ℕ) : ∀ o : Option (TM2.Cfg (SubAlphabet A) Λ σ),
      (flip Bind.bind (TM2.step m))^[n] (o.map extend) =
        ((flip Bind.bind (TM2.step fun l => restrict A (m l) (h l)))^[n] o).map extend := by
  induction n with
  | zero => intro o; rfl
  | succ n ih =>
    intro o
    rw [iterate_succ_apply, iterate_succ_apply, ← ih]
    congr 1
    rcases o with _ | ⟨_ | l, v, S⟩
    · rfl
    · rfl
    · exact congrArg some (stepAux_extend (m l) (h l) v S)

end restrict

/-! ## The simulation -/

theorem initList_stk (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    (initList tm s).stk = update (fun _ => []) tm.k₀ s := by
  funext k
  by_cases h : k = tm.k₀
  · subst h
    rw [update_self]
    exact dite_eq_left rfl
  · rw [update_of_ne h]
    exact dite_eq_right h

theorem haltList_stk (tm : FinTM2) (s : List (tm.Γ tm.k₁)) : (haltList tm s).stk tm.k₁ = s :=
  dite_eq_left rfl

/-- A function on bit strings with a polynomial-time machine belongs to the calculus. -/
theorem polyTime_of_computable {β : Type} {eb : β → List Bool} {g : List Bool → β}
    (M : TM2ComputableInPolyTime (fun x : List Bool => x) eb g) :
    PolyTime fun x : List Bool => eb (g x) := by
  obtain ⟨⟨tm, inp, out⟩, time, hrun⟩ := M
  have := tm.kFin
  have := tm.ΛFin
  have := tm.σFin
  have := tm.Γk₀Fin
  let A : Set (Σ k, tm.Γ k) := (⋃ l, pushed (tm.m l)) ∪ Set.range fun g => ⟨tm.k₀, g⟩
  have hA : A.Finite := (Set.finite_iUnion fun l => finite_pushed _).union (Set.finite_range _)
  have hm : ∀ l, ∀ x ∈ pushed (tm.m l), x ∈ A := fun l x hx => Or.inl (Set.mem_iUnion.2 ⟨l, hx⟩)
  have hf : ∀ k, Finite (SubAlphabet A k) := fun k =>
    (hA.preimage (f := fun g : tm.Γ k => (⟨k, g⟩ : Σ k, tm.Γ k))
      (sigma_mk_injective.injOn)).to_subtype
  obtain ⟨eΛ, lΛ⟩ := exists_lawfulEnc tm.Λ
  obtain ⟨eσ, lσ⟩ := exists_lawfulEnc tm.σ
  choose eΓ lΓ using fun k => exists_lawfulEnc (SubAlphabet A k)
  let i : Bool → SubAlphabet A tm.k₀ := fun b => ⟨inp.symm b, Or.inr ⟨_, rfl⟩⟩
  let c₀ : List Bool → TM2.Cfg (SubAlphabet A) tm.Λ tm.σ := fun x =>
    ⟨some tm.main, tm.initialState, (setStack tm.k₀ ⟨fun _ => []⟩ (x.map i)).fn⟩
  let m' : tm.Λ → TM2.Stmt (SubAlphabet A) tm.Λ tm.σ := fun l => restrict A (tm.m l) (hm l)
  have hc₀ : PolyTime fun x => triple (c₀ x) :=
    (PolyTime.const' _).pair ((PolyTime.const' _).pair ((polyTime_setStack tm.k₀).comp'
      ((PolyTime.const' _).pair (PolyTime.id'.map (f := fun _ b => i b)
        ((PolyTime.ofFinite i).comp' (PolyTime.snd PolyTime.id'))))))
  have hall := polyTime_run m' (PolyTime.mk_eval time (PolyTime.mk_length PolyTime.id')) hc₀
  have hout := ((polyTime_stack tm.k₁).comp' (PolyTime.snd (PolyTime.snd hall))).map
    (f := fun _ s => out s.1) ((PolyTime.ofFinite fun s : SubAlphabet A tm.k₁ => out s.1).comp'
      (PolyTime.snd PolyTime.id'))
  refine hout.congr fun x => ?_
  obtain ⟨⟨n, hn⟩, hle⟩ := hrun x
  have hinit : initList tm (List.map inp.invFun x) = extend (c₀ x) := by
    have h1 : (extend (c₀ x)).stk = (initList tm (List.map inp.invFun x)).stk := by
      rw [initList_stk]
      refine (map_update (fun _ => []) tm.k₀ (x.map i)).trans ?_
      rw [List.map_map]
      rfl
    change (⟨some tm.main, tm.initialState, (initList tm (List.map inp.invFun x)).stk⟩ :
      TM2.Cfg tm.Γ tm.Λ tm.σ) = ⟨some tm.main, tm.initialState, (extend (c₀ x)).stk⟩
    rw [h1]
  rw [hinit] at hn
  have h2 := (iterate_extend tm.m hm n (some (c₀ x))).symm.trans hn
  obtain ⟨c₁, h3, h4⟩ := Option.map_eq_some_iff.1 h2
  have h5 := totalStep_of_halts m' h3 (congrArg TM2.Cfg.l h4) hle
  have h6 := congrFun (congrArg TM2.Cfg.stk h4) tm.k₁
  have h7 : List.map Subtype.val (c₁.stk tm.k₁) = (eb (g x)).map out.invFun :=
    h6.trans (haltList_stk tm _)
  change _ = List.map _ (((totalStep m')^[time.eval x.length] (triple (c₀ x))).2.2.fn tm.k₁)
  rw [h5]
  have h8 := congrArg (List.map out) h7
  rw [List.map_map, List.map_map] at h8
  have h9 : (out ∘ out.invFun) = id := funext fun b => out.apply_symm_apply b
  rw [h9, List.map_id] at h8
  exact h8.symm

end ChordalToughnessUnderEdgeDeletions
end
end
