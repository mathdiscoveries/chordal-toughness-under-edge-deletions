/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Option
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # A structured language on four stacks of bits

Programs are built from pushes, pops, sequencing and a loop. The compiled code
reaches its exit label in exactly the step count of the big-step semantics,
and the `Turing.FinTM2` takes one more step to halt. Four stacks are enough
for every program in this package, because values are kept on top of an
arbitrary rest.

Adapted from the package `DynamicFlows` by the same author (Apache-2.0). -/
@[expose] public section
noncomputable section
open Function Turing
namespace ChordalToughnessUnderEdgeDeletions

/-- Stack programs.  `loop k c` pops stack `k`, runs `c` and repeats on
`true`, and exits on `false` or on an empty stack. -/
inductive Cmd
  | skip
  | push (k : Fin 4) (b : Bool)
  | seq (c d : Cmd)
  | pop (k : Fin 4) (c : Option Bool → Cmd)
  | loop (k : Fin 4) (c : Cmd)

/-- The contents of the four stacks. -/
abbrev Stacks := Fin 4 → List Bool

/-- `Run c S S' n`: program `c` turns `S` into `S'` in exactly `n` steps. -/
inductive Run : Cmd → Stacks → Stacks → ℕ → Prop
  | skip (S) : Run .skip S S 1
  | push (S k b) : Run (.push k b) S (update S k (b :: S k)) 1
  | seq {c d S S' S'' m n} (h : Run c S S' m) (h' : Run d S' S'' n) :
      Run (.seq c d) S S'' (n + m)
  | pop {k c S S' n} (h : Run (c (S k).head?) (update S k (S k).tail) S' n) :
      Run (.pop k c) S S' (n + 1)
  | stop {k c S} (h : (S k).head? ≠ some true) :
      Run (.loop k c) S (update S k (S k).tail) 1
  | again {k c S S' S'' m n} (h : (S k).head? = some true)
      (h' : Run c (update S k (S k).tail) S' m) (h'' : Run (.loop k c) S' S'' n) :
      Run (.loop k c) S S'' (n + m + 1)

/-- `Does c S S' n`: program `c` turns `S` into `S'` in at most `n` steps. -/
def Does (c : Cmd) (S S' : Stacks) (n : ℕ) : Prop := ∃ m ≤ n, Run c S S' m

namespace Cmd

/-- Control labels of a program. -/
def Lab : Cmd → Type
  | skip => Unit
  | push _ _ => Unit
  | seq c d => Lab c ⊕ Lab d
  | pop _ c => Option (Σ o, Lab (c o))
  | loop _ c => Option (Lab c)

instance finiteLab : ∀ c : Cmd, Finite (Lab c)
  | skip => inferInstanceAs (Finite Unit)
  | push _ _ => inferInstanceAs (Finite Unit)
  | seq c d =>
    have := finiteLab c
    have := finiteLab d
    inferInstanceAs (Finite (Lab c ⊕ Lab d))
  | pop _ c =>
    have := fun o => finiteLab (c o)
    inferInstanceAs (Finite (Option (Σ o, Lab (c o))))
  | loop _ c =>
    have := finiteLab c
    inferInstanceAs (Finite (Option (Lab c)))

/-- The first label of a program. -/
def entry : (c : Cmd) → Lab c
  | skip => ()
  | push _ _ => ()
  | seq c _ => Sum.inl (entry c)
  | pop _ _ => none
  | loop _ _ => none

/-- Statements of the compiled machine. -/
abbrev Code (Λ : Type) := TM2.Stmt (fun _ : Fin 4 => Bool) Λ (Option Bool)

/-- Reset the control state and jump. -/
def jump {Λ : Type} (l : Λ) : Code Λ := .load (fun _ => none) (.goto fun _ => l)

/-- The code at each label, for an embedding of the labels and an exit. -/
def compile {Λ : Type} : (c : Cmd) → (Lab c → Λ) → Λ → Lab c → Code Λ
  | skip, _, exit, _ => jump exit
  | push k b, _, exit, _ => .push k (fun _ => b) (jump exit)
  | seq c d, emb, exit, l =>
    match l with
    | Sum.inl l => compile c (emb ∘ Sum.inl) (emb (Sum.inr (entry d))) l
    | Sum.inr l => compile d (emb ∘ Sum.inr) exit l
  | pop k c, emb, exit, l =>
    match l with
    | none => .pop k (fun _ o => o) <|
        .branch (· == none) (jump (emb (some ⟨none, entry (c none)⟩))) <|
        .branch (· == some true) (jump (emb (some ⟨some true, entry (c (some true))⟩)))
          (jump (emb (some ⟨some false, entry (c (some false))⟩)))
    | some ⟨o, l⟩ => compile (c o) (fun l => emb (some ⟨o, l⟩)) exit l
  | loop k c, emb, exit, l =>
    match l with
    | none => .pop k (fun _ o => o) <|
        .branch (· == some true) (jump (emb (some (entry c)))) (jump exit)
    | some l => compile c (emb ∘ some) (emb none) l

end Cmd

open Cmd

/-- A run of a program is a run of the same length of its code. -/
theorem Run.steps {Λ : Type} (M : Λ → Code Λ) {c : Cmd} {S S' : Stacks} {n : ℕ}
    (h : Run c S S' n) : ∀ (emb : Lab c → Λ) (exit : Λ),
    (∀ l, M (emb l) = compile c emb exit l) →
    (flip bind (TM2.step M))^[n] (some ⟨some (emb (entry c)), none, S⟩) =
      some ⟨some exit, none, S'⟩ := by
  induction h with
  | skip S =>
    intro emb exit hM
    have := hM ()
    simp [flip, entry, TM2.step, this, compile, jump]
  | push S k b =>
    intro emb exit hM
    have := hM ()
    simp [flip, entry, TM2.step, this, compile, jump]
  | @seq c d S S' S'' m n h h' ih ih' =>
    intro emb exit hM
    rw [iterate_add_apply]
    have h1 := ih (emb ∘ Sum.inl) (emb (Sum.inr (entry d))) (fun l => hM (Sum.inl l))
    have h2 := ih' (emb ∘ Sum.inr) exit (fun l => hM (Sum.inr l))
    exact (congrArg _ h1).trans h2
  | @pop k c S S' n h ih =>
    intro emb exit hM
    rw [iterate_add_apply, iterate_one]
    have h0 := hM none
    have h1 := ih (fun l => emb (some ⟨_, l⟩)) exit (fun l => hM (some ⟨_, l⟩))
    refine Eq.trans (congrArg _ ?_) h1
    simp only [flip, entry, TM2.step, h0, compile, jump, Option.bind_eq_bind, Option.bind_some,
      TM2.stepAux]
    rcases (S k).head? with _ | _ | _ <;> rfl
  | @stop k c S h =>
    intro emb exit hM
    have h0 := hM none
    simp only [flip, entry, TM2.step, h0, compile, jump, Option.bind_eq_bind, Option.bind_some,
      TM2.stepAux, iterate_one]
    rcases hs : (S k).head? with _ | _ | _ <;> first | exact absurd hs h | rfl
  | @again k c S S' S'' m n h h' h'' ih ih' =>
    intro emb exit hM
    rw [iterate_add_apply, iterate_one, iterate_add_apply]
    have h0 := hM none
    have h1 := ih (emb ∘ some) (emb none) (fun l => hM (some l))
    have h2 := ih' emb exit hM
    refine Eq.trans (congrArg _ (Eq.trans (congrArg _ ?_) h1)) h2
    simp only [flip, entry, TM2.step, h0, compile, jump, Option.bind_eq_bind, Option.bind_some,
      TM2.stepAux, h]
    rfl

/-- The machine of a program, with input and output on stack `0`. -/
def Cmd.machine (c : Cmd) : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Option (Lab c)
  main := some (entry c)
  ΛFin := Fintype.ofFinite _
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m l := match l with
    | none => .halt
    | some l => compile c some none l

/-- Stacks holding one word on stack `0`. -/
def only (w : List Bool) : Stacks := fun k => if k = 0 then w else []

/-- A program that takes the input word on stack `0` to the output word on
stack `0`, all other stacks empty, in polynomial time gives a machine. -/
theorem Cmd.computable {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {g : α → β}
    (c : Cmd) (p : Polynomial ℕ)
    (h : ∀ a, Does c (only (ea a)) (only (eb (g a))) (p.eval (ea a).length)) :
    Nonempty (TM2ComputableInPolyTime ea eb g) := by
  refine ⟨{ tm := c.machine, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
            time := p + 1, outputsFun := fun a => ?_ }⟩
  refine ⟨⟨(h a).choose + 1, ?_⟩, ?_⟩
  · have hr := (h a).choose_spec.2.steps c.machine.m some none (fun l => rfl)
    have hi : initList c.machine (List.map (Equiv.refl Bool).invFun (ea a)) =
        ⟨some (some (entry c)), none, only (ea a)⟩ := by
      simp only [initList]
      congr 1
      funext k
      by_cases hk : k = (0 : Fin 4)
      · subst hk; exact (dite_eq_left rfl).trans (List.map_id _)
      · exact (dite_eq_right hk).trans (ite_eq_right hk).symm
    have hf : haltList c.machine (List.map (Equiv.refl Bool).invFun (eb (g a))) =
        ⟨none, none, only (eb (g a))⟩ := by
      simp only [haltList]
      congr 1
      funext k
      by_cases hk : k = (0 : Fin 4)
      · subst hk; exact (dite_eq_left rfl).trans (List.map_id _)
      · exact (dite_eq_right hk).trans (ite_eq_right hk).symm
    rw [hi, Option.map_some, hf, add_comm, iterate_add_apply, iterate_one]
    exact (congrArg _ hr).trans rfl
  · have := (h a).choose_spec.1
    simpa using this

/-! ## Bounded runs -/

theorem Does.mono {c S S' m n} (h : Does c S S' m) (hn : m ≤ n) : Does c S S' n :=
  let ⟨k, hk, hr⟩ := h
  ⟨k, hk.trans hn, hr⟩

theorem Does.seq {c d S S' S'' m n} (h : Does c S S' m) (h' : Does d S' S'' n) :
    Does (.seq c d) S S'' (m + n) := by
  obtain ⟨k, hk, hr⟩ := h
  obtain ⟨k', hk', hr'⟩ := h'
  exact ⟨_, by omega, hr.seq hr'⟩

/-- The total length of the stacks grows by at most one in each step. -/
theorem Run.length {c S S' n} (h : Run c S S' n) :
    ∑ k, (S' k).length ≤ ∑ k, (S k).length + n := by
  have key : ∀ (S : Stacks) (k : Fin 4),
      ∑ i, (update S k (S k).tail i).length ≤ ∑ i, (S i).length := by
    intro S k
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i = k
    · subst hi; simp
    · simp [hi]
  induction h with
  | skip S => omega
  | push S k b =>
    have : ∀ i, (update S k (b :: S k) i).length = (S i).length + if i = k then 1 else 0 := by
      intro i
      by_cases hi : i = k
      · subst hi; simp
      · simp [hi]
    simp [this, Finset.sum_add_distrib]
  | seq h h' ih ih' => omega
  | @pop k c S S' n h ih => have := key S k; omega
  | @stop k c S h => have := key S k; omega
  | @again k c S S' S'' m n h h' h'' ih ih' => have := key S k; omega

/-! ## Explicit stack contents -/

/-- The four stacks as an explicit tuple. -/
def st (a b c d : List Bool) : Stacks := ![a, b, c, d]

@[simp] theorem st_zero (a b c d) : st a b c d 0 = a := rfl
@[simp] theorem st_one (a b c d) : st a b c d 1 = b := rfl
@[simp] theorem st_two (a b c d) : st a b c d 2 = c := rfl
@[simp] theorem st_three (a b c d) : st a b c d 3 = d := rfl
@[simp] theorem update_st_zero (a b c d x) : update (st a b c d) 0 x = st x b c d := by
  ext i; fin_cases i <;> rfl
@[simp] theorem update_st_one (a b c d x) : update (st a b c d) 1 x = st a x c d := by
  ext i; fin_cases i <;> rfl
@[simp] theorem update_st_two (a b c d x) : update (st a b c d) 2 x = st a b x d := by
  ext i; fin_cases i <;> rfl
@[simp] theorem update_st_three (a b c d x) : update (st a b c d) 3 x = st a b c x := by
  ext i; fin_cases i <;> rfl

theorem only_eq (w) : only w = st w [] [] [] := by
  ext i; fin_cases i <;> rfl

theorem Does.skip (S) : Does .skip S S 1 := ⟨1, le_rfl, .skip S⟩

theorem Does.push (S k b) : Does (.push k b) S (update S k (b :: S k)) 1 :=
  ⟨1, le_rfl, .push S k b⟩

theorem Does.pop {k c S S' n} (h : Does (c (S k).head?) (update S k (S k).tail) S' n) :
    Does (.pop k c) S S' (n + 1) :=
  let ⟨m, hm, hr⟩ := h
  ⟨m + 1, by omega, hr.pop⟩

theorem Does.stop {k c S} (h : (S k).head? ≠ some true) :
    Does (.loop k c) S (update S k (S k).tail) 1 := ⟨1, le_rfl, .stop h⟩

theorem Does.again {k c S S' S'' m n} (h : (S k).head? = some true)
    (h' : Does c (update S k (S k).tail) S' m) (h'' : Does (.loop k c) S' S'' n) :
    Does (.loop k c) S S'' (m + n + 1) := by
  obtain ⟨a, ha, hr⟩ := h'
  obtain ⟨b, hb, hr'⟩ := h''
  exact ⟨_, by omega, .again h hr hr'⟩

end ChordalToughnessUnderEdgeDeletions
end
end
