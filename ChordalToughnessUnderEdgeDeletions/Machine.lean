/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChordalToughnessUnderEdgeDeletions.Main
public import ChordalToughnessUnderEdgeDeletions.Simulate

/-! # Machines built from the calculus

A loop with polynomial-time preparation, test, step and output, whose states have size polynomial
in the length `m` of the input, takes at most `C · (N + 1) · (m + 1)^k` steps for `N` rounds, with
constants `C` and `k`; a machine within a polynomial time bound gives a polynomial-time map on
words; polynomial-time maps on words give deciders, verifiers and reductions. -/
@[expose] public section
namespace ChordalToughnessUnderEdgeDeletions

/-- Every polynomial is bounded by `C · (m + 1)^k`. -/
theorem poly_le (p : Polynomial ℕ) : ∃ C k : ℕ, ∀ m, p.eval m ≤ C * (m + 1) ^ k := by
  refine ⟨p.eval 1, p.natDegree, fun m => ?_⟩
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [one_pow, mul_one]
  have hi : i ≤ p.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ m) i).trans
    (Nat.pow_le_pow_right (Nat.succ_pos m) hi))

namespace Machine

/-- Compute the flag `cont s` (by the program `kt` of `s ↦ (cont s, s)`) onto the side stack,
keeping `s` on the main stack. -/
noncomputable def test (kt : Cmd) : Cmd :=
  .seq kt (.pop 0 fun _ => readBit fun v => .push 1 v)

/-- The loop program: read the word, prepare the state, run the step while the flag is set,
and write the output word. -/
noncomputable def loopProg (kpre kt kstep kpost : Cmd) : Cmd :=
  .seq loadWord (.seq kpre (.seq (test kt) (.seq (.loop 1 (.seq kstep (test kt)))
    (.seq kpost dumpWord))))

end Machine

open Turing in
/-- A program run between single words is a machine run, with one more step to halt. -/
private theorem outputs_of_does (c : Cmd) {w w' : List Bool} {n T : ℕ}
    (h : Does c (only w) (only w') n) (hT : n + 1 ≤ T) :
    Nonempty (TM2OutputsInTime c.machine (List.map (Equiv.refl Bool).invFun w)
      (some (List.map (Equiv.refl Bool).invFun w')) T) := by
  obtain ⟨m, hm, hr⟩ := h
  refine ⟨⟨⟨m + 1, ?_⟩, ?_⟩⟩
  swap
  · show m + 1 ≤ T
    omega
  have hr := hr.steps c.machine.m some none (fun l => rfl)
  have hi : initList c.machine (List.map (Equiv.refl Bool).invFun w) =
      ⟨some (some (Cmd.entry c)), none, only w⟩ := by
    simp only [initList]
    congr 1
    funext k
    by_cases hk : k = (0 : Fin 4)
    · subst hk; exact (dite_eq_left rfl).trans (List.map_id _)
    · exact (dite_eq_right hk).trans (ite_eq_right hk).symm
  have hf : haltList c.machine (List.map (Equiv.refl Bool).invFun w') =
      ⟨none, none, only w'⟩ := by
    simp only [haltList]
    congr 1
    funext k
    by_cases hk : k = (0 : Fin 4)
    · subst hk; exact (dite_eq_left rfl).trans (List.map_id _)
    · exact (dite_eq_right hk).trans (ite_eq_right hk).symm
  rw [hi, Option.map_some, hf, add_comm, Function.iterate_add_apply, Function.iterate_one]
  exact (congrArg _ hr).trans rfl

private theorem does_test {σ : Type} [Enc σ] {kt : Cmd} {pt : Polynomial ℕ} {cont : σ → Bool}
    (ht : ∀ (s : σ) (x y c d : List Bool), Does kt (st ((enc s).code ++ x) y c d)
      (st ((enc (cont s, s)).code ++ x) y c d) (pt.eval (size s)))
    (s : σ) (x y c d : List Bool) :
    Does (Machine.test kt) (st ((enc s).code ++ x) y c d)
      (st ((enc s).code ++ x) (cont s :: y) c d) (pt.eval (size s) + 7) := by
  have h1 := ht s x y c d
  simp only [enc_pair, Tree.code, List.cons_append, List.append_assoc] at h1
  refine (h1.seq (Does.pop ?_)).mono (le_refl _)
  simp only [st_zero, update_st_zero, List.tail_cons]
  refine does_readBit ?_
  simpa using Does.push (st ((enc s).code ++ x) y c d) 1 (cont s)

private theorem does_loop {σ : Type} [Enc σ] {kt kstep : Cmd} {pt ps : Polynomial ℕ}
    {cont : σ → Bool} {step : σ → σ}
    (ht : ∀ (s : σ) (x y c d : List Bool), Does kt (st ((enc s).code ++ x) y c d)
      (st ((enc (cont s, s)).code ++ x) y c d) (pt.eval (size s)))
    (hs : ∀ (s : σ) (x y c d : List Bool), Does kstep (st ((enc s).code ++ x) y c d)
      (st ((enc (step s)).code ++ x) y c d) (ps.eval (size s)))
    (s0 : σ) (N Bz : ℕ) (hN : ∀ i, cont (step^[i] s0) = true ↔ i < N)
    (hB : ∀ i ≤ N, size (step^[i] s0) ≤ Bz) (x y c d : List Bool) :
    ∀ j i, i + j = N → Does (.loop 1 (.seq kstep (Machine.test kt)))
      (st ((enc (step^[i] s0)).code ++ x) (cont (step^[i] s0) :: y) c d)
      (st ((enc (step^[N] s0)).code ++ x) y c d) (j * (ps.eval Bz + pt.eval Bz + 8) + 1) := by
  intro j
  induction j with
  | zero =>
    intro i hi
    obtain rfl : i = N := by omega
    have hc : cont (step^[i] s0) = false := by
      have := (hN i).not.2 (lt_irrefl i)
      simpa using this
    have := Does.stop (k := 1) (c := .seq kstep (Machine.test kt))
      (S := st ((enc (step^[i] s0)).code ++ x) (cont (step^[i] s0) :: y) c d) (by simp [hc])
    simpa using this
  | succ j ih =>
    intro i hi
    have hc : cont (step^[i] s0) = true := (hN i).2 (by omega)
    have e : step^[i + 1] s0 = step (step^[i] s0) := Function.iterate_succ_apply' _ _ _
    have h2 := ih (i + 1) (by omega)
    rw [e] at h2
    have h1 := (hs (step^[i] s0) x y c d).seq (does_test ht (step (step^[i] s0)) x y c d)
    have hb1 := eval_le (p := ps) (hB i (by omega))
    have hb2 := eval_le (p := pt) (e ▸ hB (i + 1) (by omega))
    refine (Does.again (by simp [hc]) (by simpa using h1) h2).mono ?_
    rw [Nat.succ_mul]
    omega

/-- A loop: prepare a state from the input word, apply `step` while `cont` holds (exactly
`N a` rounds), then write the output word. With polynomial-time pieces and states of polynomial
size, one machine does it in `C · (N a + 1) · (|enc a| + 1)^k` steps. -/
theorem solvesWithin_loop {α σ : Type} [Enc σ] {enc : α → List Bool} {P : α → Prop}
    {R : α → List Bool → Prop} {pre : List Bool → σ} {step : σ → σ} {cont : σ → Bool}
    {post : σ → List Bool} (hpre : PolyTime pre) (hstep : PolyTime step)
    (hcont : PolyTime cont) (hpost : PolyTime post) (N : α → ℕ) (B : Polynomial ℕ)
    (hN : ∀ a, P a → ∀ i, cont (step^[i] (pre (enc a))) = true ↔ i < N a)
    (hB : ∀ a, P a → ∀ i ≤ N a, size (step^[i] (pre (enc a))) ≤ B.eval (enc a).length)
    (hR : ∀ a, P a → R a (post (step^[N a] (pre (enc a))))) :
    ∃ C k : ℕ, SolvesWithin enc P R fun a => C * (N a + 1) * ((enc a).length + 1) ^ k := by
  obtain ⟨kpre, ppre, hkpre⟩ := hpre
  obtain ⟨ks, ps, hks⟩ := hstep
  obtain ⟨kt, pt, hkt⟩ := hcont.pair PolyTime.id'
  obtain ⟨qpost, hqpost⟩ := hpost.size_le
  obtain ⟨kpost, ppost, hkpost⟩ := hpost
  obtain ⟨C, k, hC⟩ := poly_le (13 * .X + 38 + ppre.comp (6 * .X + 1) + 2 * pt.comp B +
    ps.comp B + ppost.comp B + 11 * qpost.comp B)
  refine ⟨C, k, ⟨(Machine.loopProg kpre kt ks kpost).machine, Equiv.refl Bool,
    Equiv.refl Bool⟩, fun a ha => ⟨post (step^[N a] (pre (enc a))), hR a ha, ?_⟩⟩
  set w := enc a with hw
  set s0 := pre w with hs0
  set sN := step^[N a] s0 with hsN
  have h1 := does_loadWord w
  have h2 := hkpre w [] [] [] []
  have h3 := does_test hkt s0 [] [] [] []
  have h4 := does_loop hkt hks s0 (N a) (B.eval w.length) (hN a ha) (hB a ha) [] [] [] []
    (N a) 0 (by omega)
  have h5 := hkpost sN [] [] [] []
  have h6 := does_dumpWord (post sN)
  simp only [List.append_nil] at h2 h3 h4 h5
  simp only [Function.iterate_zero, id] at h4
  have hd := h1.seq (h2.seq (h3.seq (h4.seq (h5.seq h6))))
  rw [← only_eq, ← only_eq] at hd
  refine outputs_of_does _ hd ?_
  have hb0 := eval_le (p := pt) (hB a ha 0 (Nat.zero_le _))
  have hbN := hB a ha (N a) le_rfl
  have hb1 := eval_le (p := ppost) hbN
  have hb2 : (post sN).length ≤ qpost.eval (B.eval w.length) :=
    (length_le_size _).le.trans ((hqpost sN).trans (eval_le hbN))
  have hC1 := Nat.mul_le_mul_left (N a + 1) (hC w.length)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one] at hC1
  show _ ≤ C * (N a + 1) * (w.length + 1) ^ k
  rw [size_word] at *
  simp only [Function.iterate_zero, id] at hb0
  have h8 : pt.eval (B.eval w.length) + 8 ≤ 13 * w.length + 38 + ppre.eval (6 * w.length + 1) +
      2 * pt.eval (B.eval w.length) + ppost.eval (B.eval w.length) +
      11 * qpost.eval (B.eval w.length) := by omega
  have hNX := Nat.mul_le_mul_left (N a) h8
  have e : C * (N a + 1) * (w.length + 1) ^ k = (N a + 1) * (C * (w.length + 1) ^ k) := by ring
  rw [e]
  refine le_trans ?_ hC1
  nlinarith

/-- A polynomial-time map on words gives a machine with a polynomial time bound. -/
theorem solvesWithin_of_word {α : Type} {enc : α → List Bool} {P : α → Prop}
    {R : α → List Bool → Prop} {F : List Bool → List Bool} (hF : PolyTime F)
    (hR : ∀ a, P a → R a (F (enc a))) :
    ∃ C k : ℕ, SolvesWithin enc P R fun a => C * ((enc a).length + 1) ^ k := by
  obtain ⟨M⟩ := PolyTime.computable (ea := enc) (eb := id) (g := fun a => F (enc a)) F
    (hF.comp' PolyTime.val') fun _ => rfl
  obtain ⟨C, k, hC⟩ := poly_le M.time
  refine ⟨C, k, M.toTM2ComputableAux, fun a ha => ⟨F (enc a), hR a ha, ?_⟩⟩
  have h := M.outputsFun a
  exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans (hC _)⟩⟩

/-- A machine within a polynomial time bound gives a polynomial-time map on words with the same
outputs. -/
theorem polyTime_of_solvesWithin {α : Type} {enc : α → List Bool} {P : α → Prop}
    {R : α → List Bool → Prop} {T : α → ℕ} (h : SolvesWithin enc P R T) (p : Polynomial ℕ)
    (hT : ∀ a, P a → T a ≤ p.eval (enc a).length) :
    ∃ F : List Bool → List Bool, PolyTime F ∧ ∀ a, P a → R a (F (enc a)) := by
  obtain ⟨⟨tm, inp, out⟩, hM⟩ := h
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
  let c₀ : List Bool → Turing.TM2.Cfg (SubAlphabet A) tm.Λ tm.σ := fun x =>
    ⟨some tm.main, tm.initialState, (setStack tm.k₀ ⟨fun _ => []⟩ (x.map i)).fn⟩
  let m' : tm.Λ → Turing.TM2.Stmt (SubAlphabet A) tm.Λ tm.σ := fun l =>
    restrict A (tm.m l) (hm l)
  have hc₀ : PolyTime fun x => triple (c₀ x) :=
    (PolyTime.const' _).pair ((PolyTime.const' _).pair ((polyTime_setStack tm.k₀).comp'
      ((PolyTime.const' _).pair (PolyTime.id'.map (f := fun _ b => i b)
        ((PolyTime.ofFinite i).comp' (PolyTime.snd PolyTime.id'))))))
  have hall := polyTime_run m' (PolyTime.mk_eval p (PolyTime.mk_length PolyTime.id')) hc₀
  have hout := ((polyTime_stack tm.k₁).comp' (PolyTime.snd (PolyTime.snd hall))).map
    (f := fun _ s => out s.1) ((PolyTime.ofFinite fun s : SubAlphabet A tm.k₁ => out s.1).comp'
      (PolyTime.snd PolyTime.id'))
  refine ⟨_, hout, fun a ha => ?_⟩
  obtain ⟨y, hy, ⟨hrun⟩⟩ := hM a ha
  obtain ⟨⟨n, hn⟩, hle⟩ := hrun
  suffices e : List.map (fun s : SubAlphabet A tm.k₁ => out s.1)
      (((totalStep m')^[p.eval (enc a).length] (triple (c₀ (enc a)))).2.2.fn tm.k₁) = y by
    exact e ▸ hy
  have hinit : Turing.initList tm (List.map inp.invFun (enc a)) = extend (c₀ (enc a)) := by
    have h1 : (extend (c₀ (enc a))).stk = (Turing.initList tm (List.map inp.invFun (enc a))).stk
        := by
      rw [initList_stk]
      refine (map_update (fun _ => []) tm.k₀ ((enc a).map i)).trans ?_
      rw [List.map_map]
      rfl
    change (⟨some tm.main, tm.initialState,
      (Turing.initList tm (List.map inp.invFun (enc a))).stk⟩ :
      Turing.TM2.Cfg tm.Γ tm.Λ tm.σ) = ⟨some tm.main, tm.initialState, (extend (c₀ (enc a))).stk⟩
    rw [h1]
  rw [hinit] at hn
  have h2 := (iterate_extend tm.m hm n (some (c₀ (enc a)))).symm.trans hn
  obtain ⟨c₁, h3, h4⟩ := Option.map_eq_some_iff.1 h2
  have h5 := totalStep_of_halts m' h3 (congrArg Turing.TM2.Cfg.l h4) (hle.trans (hT a ha))
  have h6 := congrFun (congrArg Turing.TM2.Cfg.stk h4) tm.k₁
  have h7 : List.map Subtype.val (c₁.stk tm.k₁) = y.map out.invFun :=
    h6.trans (haltList_stk tm _)
  rw [h5]
  have h8 := congrArg (List.map out) h7
  rw [List.map_map, List.map_map] at h8
  have h9 : (out ∘ out.invFun) = id := funext fun b => out.apply_symm_apply b
  rw [h9, List.map_id] at h8
  exact h8

/-- A polynomial-time test on words decides the problem in polynomial time. -/
theorem polyTimeDecidable_of_word {α : Type} {enc : α → List Bool} {P : α → Prop}
    {D : List Bool → Bool} (hD : PolyTime D) (h : ∀ a, P a ↔ D (enc a) = true) :
    PolyTimeDecidable enc P :=
  ⟨fun a => D (enc a), PolyTime.computable (fun w => [D w])
    ((hD.cons (PolyTime.const' [])).comp' PolyTime.val') fun _ => rfl, h⟩

/-- A polynomial-time verifier on words, with certificates of polynomial length. -/
theorem inNP_of_word {α : Type} {enc : α → List Bool} {P : α → Prop} {V : List Bool → Bool}
    (hV : PolyTime V) (p : Polynomial ℕ)
    (h : ∀ a, P a ↔ ∃ c : List Bool, c.length ≤ p.eval (enc a).length ∧
      V (pairCode (enc a) c) = true) :
    InNP enc P :=
  ⟨p, fun a => V (pairCode (enc a.1) a.2), PolyTime.computable (fun w => [V w])
    ((hV.cons (PolyTime.const' [])).comp' PolyTime.val') fun _ => rfl, h⟩

/-- A reduction given by a polynomial-time map on words carries NP-hardness. -/
theorem NPHard.of_word {α β : Type} {encA : α → List Bool} {encB : β → List Bool}
    {P : α → Prop} {Q : β → Prop} (h : NPHard encA P) {W : List Bool → List Bool}
    (hW : PolyTime W) (g : α → β) (hg : ∀ a, W (encA a) = encB (g a))
    (hPQ : ∀ a, P a ↔ Q (g a)) : NPHard encB Q := by
  intro L hL
  obtain ⟨f, ⟨M⟩, hf⟩ := h L hL
  have h1 : PolyTime fun x : List Bool => W (encA (f x)) := hW.comp' (polyTime_of_computable M)
  exact ⟨fun x => g (f x), PolyTime.computable (fun x => W (encA (f x))) (h1.comp' PolyTime.val')
    fun x => hg (f x), fun x => (hf x).trans (hPQ (f x))⟩

/-- A decider of a problem in polynomial time, read as a polynomial-time map on words. -/
theorem PolyTimeDecidable.word {L : List Bool → Prop} (h : PolyTimeDecidable (fun w => w) L) :
    ∃ D : List Bool → Bool, PolyTime D ∧ ∀ w, L w ↔ D w = true := by
  obtain ⟨f, ⟨M⟩, hf⟩ := h
  have h1 := polyTime_of_computable M
  exact ⟨f, (h1.headD (PolyTime.const' false)).congr fun w => rfl, hf⟩

end ChordalToughnessUnderEdgeDeletions
