/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChordalToughnessUnderEdgeDeletions.Defs
public import ChordalToughnessUnderEdgeDeletions.Tree

/-! # Basic facts

Edge deletion, counting components, toughness and scattering number from a single cut, graphs
with at most three vertices, machines with at most one output, and the closure properties of NP
and NP-hardness used later. -/
@[expose] public section
namespace ChordalToughnessUnderEdgeDeletions

variable {n : ℕ}

/-! ## Edge deletion -/

theorem del_adj (H : SimpleGraph (Fin n)) (F : Finset (Sym2 (Fin n))) (u v : Fin n) :
    (del H F).Adj u v ↔ H.Adj u v ∧ s(u, v) ∉ F := by
  simp [del]

theorem del_empty (H : SimpleGraph (Fin n)) : del H ∅ = H := by
  simp [del]

/-! ## Components -/

/-- The vertices outside `S` and the vertices of `S` together are all `n` vertices. -/
theorem ncard_out_add_card (S : Finset (Fin n)) :
    ({v | v ∉ S} : Set (Fin n)).ncard + S.card = n := by
  have h : ({v | v ∉ S} : Set (Fin n)) = (S : Set (Fin n))ᶜ := rfl
  have hS := S.card_le_univ
  rw [Fintype.card_fin] at hS
  rw [h, Set.ncard_compl, Set.ncard_coe_finset, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-- Every component of `H - S` contains a vertex outside `S`. -/
theorem comps_add_card_le (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    comps H S + S.card ≤ n := by
  have h1 : comps H S ≤ ({v | v ∉ S} : Set (Fin n)).ncard := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_surjective _ fun c => Quot.exists_rep c
  have h2 := ncard_out_add_card S
  omega

/-- `H - S` is connected and not empty if some vertex `c` outside `S` reaches every vertex
outside `S` in at most two steps outside `S`. -/
theorem comps_eq_one (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) (c : Fin n) (hc : c ∉ S)
    (h : ∀ v, v ∉ S → v = c ∨ H.Adj c v ∨ ∃ w, w ∉ S ∧ H.Adj c w ∧ H.Adj w v) :
    comps H S = 1 := by
  let G := H.induce {v | v ∉ S}
  have hr : ∀ v : ({v | v ∉ S} : Set (Fin n)), G.Reachable ⟨c, hc⟩ v := by
    rintro ⟨v, hv⟩
    rcases h v hv with rfl | h1 | ⟨w, hw, h1, h2⟩
    · exact SimpleGraph.Reachable.refl _
    · exact (show G.Adj ⟨c, hc⟩ ⟨v, hv⟩ from h1).reachable
    · exact (show G.Adj ⟨c, hc⟩ ⟨w, hw⟩ from h1).reachable.trans
        (show G.Adj ⟨w, hw⟩ ⟨v, hv⟩ from h2).reachable
  have hp : G.Preconnected := fun u v => (hr u).symm.trans (hr v)
  exact Nat.card_eq_one_iff_unique.2
    ⟨hp.subsingleton_connectedComponent, ⟨G.connectedComponentMk ⟨c, hc⟩⟩⟩

/-- If no two vertices outside `S` are adjacent, every vertex outside `S` is a component. -/
theorem comps_add_card_eq (H : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (h : ∀ u v, u ∉ S → v ∉ S → ¬ H.Adj u v) : comps H S + S.card = n := by
  have hbot : H.induce {v | v ∉ S} = ⊥ := by
    ext u v
    simp only [SimpleGraph.bot_adj, iff_false]
    exact h u v u.2 v.2
  have hb : Function.Bijective (H.induce {v | v ∉ S}).connectedComponentMk := by
    refine ⟨fun u v huv => ?_, fun c => Quot.exists_rep c⟩
    have hr := SimpleGraph.ConnectedComponent.exact huv
    rw [hbot] at hr
    exact SimpleGraph.reachable_bot.1 hr
  have h2 := ncard_out_add_card S
  unfold comps
  rw [← Nat.card_eq_of_bijective _ hb, Nat.card_coe_set_eq]
  exact h2

/-- In a complete graph, deleting any vertex set leaves at most one component. -/
theorem comps_top_le (S : Finset (Fin n)) : comps (⊤ : SimpleGraph (Fin n)) S ≤ 1 := by
  by_cases hS : ∃ c, c ∉ S
  · obtain ⟨c, hc⟩ := hS
    refine (comps_eq_one ⊤ S c hc fun v _ => ?_).le
    rcases eq_or_ne v c with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ((SimpleGraph.top_adj c v).2 h.symm))
  · simp only [not_exists, not_not] at hS
    obtain rfl := Finset.eq_univ_of_forall hS
    have h := comps_add_card_le (⊤ : SimpleGraph (Fin n)) Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at h
    omega

/-- A cut has a component. -/
theorem comps_pos_of_isCut {H : SimpleGraph (Fin n)} {S : Finset (Fin n)} (hS : IsCut H S) :
    0 < comps H S := by
  unfold IsCut at hS
  omega

/-- A cut separates the vertices outside it, so `H - S` is not connected; contrapositive form
used to rule out cuts. -/
theorem not_isCut_of_comps_le {H : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (h : comps H S ≤ 1) : ¬ IsCut H S := by
  unfold IsCut
  omega

/-- If every vertex set `S` either has at least half of the vertices or leaves a vertex that
reaches all other remaining vertices in at most two steps, then every cut `S` leaves at most
`|S|` components. -/
theorem comps_le_card_of_cover (H : SimpleGraph (Fin n))
    (h : ∀ S : Finset (Fin n), n ≤ 2 * S.card ∨ ∃ c, c ∉ S ∧ ∀ v, v ∉ S →
      v = c ∨ H.Adj c v ∨ ∃ w, w ∉ S ∧ H.Adj c w ∧ H.Adj w v)
    (S : Finset (Fin n)) (hS : IsCut H S) : comps H S ≤ S.card := by
  rcases h S with h1 | ⟨c, hc, h1⟩
  · have := comps_add_card_le H S
    omega
  · exact absurd hS (not_isCut_of_comps_le (comps_eq_one H S c hc h1).le)

/-! ## Toughness and scattering number from one cut -/

open Classical in
theorem tau_le (H : SimpleGraph (Fin n)) {S : Finset (Fin n)} (hS : IsCut H S) :
    tau H ≤ ((S.card / comps H S : ℚ) : WithTop ℚ) := by
  unfold tau
  exact Finset.inf_le (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS⟩)

theorem tau_ne_top (H : SimpleGraph (Fin n)) {S : Finset (Fin n)} (hS : IsCut H S) :
    tau H ≠ ⊤ :=
  ne_top_of_le_ne_top WithTop.coe_ne_top (tau_le H hS)

open Classical in
theorem tau_eq_top (H : SimpleGraph (Fin n)) (h : ∀ S, ¬ IsCut H S) : tau H = ⊤ := by
  unfold tau
  rw [Finset.filter_false_of_mem fun S _ => h S, Finset.inf_empty]

open Classical in
/-- The toughness is the value of a cut `T` whose value is at most that of every cut. -/
theorem tau_eq (H : SimpleGraph (Fin n)) {T : Finset (Fin n)} (hT : IsCut H T)
    (h : ∀ S, IsCut H S → (T.card / comps H T : ℚ) ≤ S.card / comps H S) :
    tau H = ((T.card / comps H T : ℚ) : WithTop ℚ) := by
  refine le_antisymm (tau_le H hT) ?_
  unfold tau
  exact Finset.le_inf fun S hS => WithTop.coe_le_coe.2 (h S (Finset.mem_filter.1 hS).2)

/-- `τ(H) = 1` if some cut `T` leaves exactly `|T|` components, and every cut `S` leaves at most
`|S|` components. -/
theorem tau_eq_one (H : SimpleGraph (Fin n)) {T : Finset (Fin n)} (hT : IsCut H T)
    (hT1 : comps H T = T.card) (h : ∀ S, IsCut H S → comps H S ≤ S.card) : tau H = 1 := by
  have hpos : ∀ S, IsCut H S → (0 : ℚ) < comps H S := fun S hS => by
    exact_mod_cast comps_pos_of_isCut hS
  have h1 : (T.card / comps H T : ℚ) = 1 := by
    rw [hT1]
    exact div_self (by rw [← hT1]; exact (hpos T hT).ne')
  have key : ∀ S, IsCut H S → (T.card / comps H T : ℚ) ≤ S.card / comps H S := by
    intro S hS
    rw [h1, le_div_iff₀ (hpos S hS), one_mul]
    exact_mod_cast h S hS
  rw [tau_eq H hT key, h1, WithTop.coe_one]

open Classical in
theorem sc_eq (H : SimpleGraph (Fin n)) {T : Finset (Fin n)} (hT : IsCut H T)
    (h : ∀ S, IsCut H S → (comps H S : ℤ) - S.card ≤ (comps H T : ℤ) - T.card) :
    sc H = (((comps H T : ℤ) - T.card : ℤ) : WithBot ℤ) := by
  unfold sc
  exact le_antisymm
    (Finset.sup_le fun S hS => WithBot.coe_le_coe.2 (h S (Finset.mem_filter.1 hS).2))
    (Finset.le_sup
      (f := fun S : Finset (Fin n) => (((comps H S : ℤ) - S.card : ℤ) : WithBot ℤ))
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hT⟩))

open Classical in
theorem sc_eq_bot (H : SimpleGraph (Fin n)) (h : ∀ S, ¬ IsCut H S) : sc H = ⊥ := by
  unfold sc
  rw [Finset.filter_false_of_mem fun S _ => h S, Finset.sup_empty]

/-- A complete graph has no cut. -/
theorem not_isCut_top (S : Finset (Fin n)) : ¬ IsCut (⊤ : SimpleGraph (Fin n)) S :=
  not_isCut_of_comps_le (comps_top_le S)

/-- Deleting all vertices except two non-adjacent ones leaves two components. -/
theorem isCut_of_not_adj (H : SimpleGraph (Fin n)) {u v : Fin n} (huv : u ≠ v)
    (h : ¬ H.Adj u v) : IsCut H ({u, v}ᶜ : Finset (Fin n)) := by
  have hm : ∀ x : Fin n, x ∉ ({u, v}ᶜ : Finset (Fin n)) → x = u ∨ x = v := fun x hx => by
    simpa [or_iff_not_imp_left] using hx
  have he := comps_add_card_eq H ({u, v}ᶜ : Finset (Fin n)) fun x y hx hy hxy => by
    rcases hm x hx with rfl | rfl <;> rcases hm y hy with rfl | rfl
    · exact H.loopless.irrefl _ hxy
    · exact h hxy
    · exact h hxy.symm
    · exact H.loopless.irrefl _ hxy
  have hc := Finset.card_add_card_compl ({u, v} : Finset (Fin n))
  rw [Finset.card_pair huv, Fintype.card_fin] at hc
  unfold IsCut
  omega

/-- The toughness is infinite exactly for the complete graphs. -/
theorem tau_eq_top_iff (H : SimpleGraph (Fin n)) : tau H = ⊤ ↔ H = ⊤ := by
  refine ⟨fun h => ?_, fun h => h ▸ tau_eq_top _ not_isCut_top⟩
  ext u v
  refine ⟨fun hu => hu.ne, fun hu => by_contra fun hn => ?_⟩
  exact tau_ne_top H (isCut_of_not_adj H hu hn) h

/-! ## Small graphs -/

/-- A graph with at most three vertices is chordal. -/
theorem chordal_of_le_three (hn : n ≤ 3) (H : SimpleGraph (Fin n)) : Chordal H := fun m hm =>
  ⟨fun f => by
    have h := Fintype.card_le_of_injective _ f.injective
    simp only [Fintype.card_fin] at h
    omega⟩

/-! ## Machines -/

theorem iterate_halt {σ : Type} (f : σ → Option σ) {a : Option σ} {b c : σ} {m n : ℕ}
    (hb : (flip bind f)^[m] a = some b) (hc : (flip bind f)^[n] a = some c)
    (fb : f b = none) (hmn : m ≤ n) : b = c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hmn
  rw [Function.iterate_add_apply, hb] at hc
  cases k with
  | zero => exact Option.some.inj hc
  | succ k =>
    have h1 : flip bind f (some b) = none := fb
    have h2 : ∀ k, (flip bind f)^[k] (none : Option σ) = none := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply]; exact ih
    rw [Function.iterate_succ_apply, h1, h2] at hc
    cases hc

/-- A machine has at most one output on every input. -/
theorem outputs_unique {tm : Turing.FinTM2} {l : List (tm.Γ tm.k₀)}
    {r s : List (tm.Γ tm.k₁)}
    (hr : Turing.TM2Outputs tm l (some r)) (hs : Turing.TM2Outputs tm l (some s)) : r = s := by
  have h : Turing.haltList tm r = Turing.haltList tm s := by
    rcases le_total hr.steps hs.steps with h | h
    · exact iterate_halt tm.step hr.evals_in_steps hs.evals_in_steps rfl h
    · exact (iterate_halt tm.step hs.evals_in_steps hr.evals_in_steps rfl h).symm
  have h1 := congrArg (fun c : tm.Cfg => c.stk tm.k₁) h
  simpa [Turing.haltList] using h1

/-- A machine that computes a function in polynomial time solves the relation "the output is the
bit string of the value" within its time bound. -/
theorem SolvesWithin.of_polyTime {α β : Type} {enc : α → List Bool} {eb : β → List Bool}
    {g : α → β} (m : Turing.TM2ComputableInPolyTime enc eb g) (P : α → Prop) :
    SolvesWithin enc P (fun a y => y = eb (g a)) fun a => m.time.eval (enc a).length :=
  ⟨m.toTM2ComputableAux, fun a _ => ⟨_, rfl, ⟨m.outputsFun a⟩⟩⟩

/-- No machine halts in `0` steps. -/
theorem not_outputsInTime_zero {tm : Turing.FinTM2} {l : List (tm.Γ tm.k₀)}
    {l' : List (tm.Γ tm.k₁)} (h : Turing.TM2OutputsInTime tm l (some l') 0) : False := by
  have h0 : h.steps = 0 := Nat.le_zero.1 h.steps_le_m
  have h1 := h.evals_in_steps
  rw [h0] at h1
  have h2 : (Turing.initList tm l).l = (Turing.haltList tm l').l :=
    congrArg Turing.TM2.Cfg.l (Option.some.inj h1)
  have h3 : (some tm.main : Option tm.Λ) = none := h2
  cases h3

/-! ## NP and coNP -/

theorem InNP.congr {α : Type} {enc : α → List Bool} {P Q : α → Prop} (h : InNP enc P)
    (hPQ : ∀ a, Q a ↔ P a) : InNP enc Q := by
  obtain ⟨p, V, m, hV⟩ := h
  exact ⟨p, V, m, fun a => (hPQ a).trans (hV a)⟩

/-- The same reduction works for the larger class of instances. -/
theorem NPHard.map {α β : Type} {enc : α → List Bool} {P : α → Prop} (i : β → α)
    (h : NPHard (fun b => enc (i b)) fun b => P (i b)) : NPHard enc P := by
  intro L hL
  obtain ⟨f, ⟨m⟩, hf⟩ := h L hL
  exact ⟨fun x => i (f x), ⟨⟨m.toTM2ComputableAux, m.time, m.outputsFun⟩⟩, hf⟩

theorem NPHard.congr {α : Type} {enc : α → List Bool} {P Q : α → Prop} (h : NPHard enc P)
    (hPQ : ∀ a, Q a ↔ P a) : NPHard enc Q := by
  intro L hL
  obtain ⟨f, m, hf⟩ := h L hL
  exact ⟨f, m, fun x => (hf x).trans (hPQ _).symm⟩

/-- Instances with the same bit string have the same answer in NP. -/
theorem InNP.same {α : Type} {enc : α → List Bool} {P : α → Prop} (h : InNP enc P) {a b : α}
    (hab : enc a = enc b) (ha : P a) : P b := by
  obtain ⟨p, V, ⟨m⟩, hV⟩ := h
  obtain ⟨c, hc, h1⟩ := (hV a).1 ha
  refine (hV b).2 ⟨c, hab ▸ hc, ?_⟩
  have ho := (m.outputsFun (a, c)).toTM2Outputs
  have ho' := (m.outputsFun (b, c)).toTM2Outputs
  dsimp only at ho ho'
  rw [hab] at ho
  have e := outputs_unique ho ho'
  have e' := List.map_injective_iff.2 m.outputAlphabet.symm.injective e
  rw [← h1]
  exact (List.cons.inj e').1.symm

/-- Instances with the same bit string have the same answer in P. -/
theorem PolyTimeDecidable.same {α : Type} {enc : α → List Bool} {P : α → Prop}
    (h : PolyTimeDecidable enc P) {a b : α} (hab : enc a = enc b) : P a ↔ P b := by
  obtain ⟨f, ⟨m⟩, hf⟩ := h
  have ho := (m.outputsFun a).toTM2Outputs
  have ho' := (m.outputsFun b).toTM2Outputs
  rw [hab] at ho
  have e := outputs_unique ho ho'
  have e' := List.map_injective_iff.2 m.outputAlphabet.symm.injective e
  have e'' : f a = f b := (List.cons.inj e').1
  rw [hf a, hf b, e'']

theorem inNP_false {α : Type} (enc : α → List Bool) : InNP enc fun _ => False :=
  ⟨0, fun _ => false, PolyTime.computable (fun _ => [false]) (PolyTime.const' _) fun _ => rfl,
    fun _ => by simp⟩

/-- A problem without no-instances is not NP-hard. -/
theorem npHard_true {α : Type} (enc : α → List Bool) : ¬ NPHard enc fun _ => True :=
  fun h => by
  obtain ⟨f, _, hf⟩ := h (fun _ => False) (inNP_false _)
  exact (hf []).2 trivial

/-- A problem without yes-instances is not NP-hard. -/
theorem npHard_false {α : Type} (enc : α → List Bool) : ¬ NPHard enc fun _ => False :=
  fun h => by
  have hL : InNP (fun x : List Bool => x) fun _ => True :=
    ⟨0, fun _ => true, PolyTime.computable (fun _ => [true]) (PolyTime.const' _) fun _ => rfl,
      fun _ => iff_of_true trivial ⟨[], by simp, rfl⟩⟩
  obtain ⟨f, _, hf⟩ := h _ hL
  exact (hf []).1 trivial

end ChordalToughnessUnderEdgeDeletions
end
