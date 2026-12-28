/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChordalToughnessUnderEdgeDeletions.Main
public import ChordalToughnessUnderEdgeDeletions.Results

/-! # Sanity checks

1. Witnesses. The compared theorems have no hypotheses other than the cited theorem
   `KatonaVarga`, which is left out of the witnesses. Their objects are not empty: the graph
   `K₄ - e` with the clique `{0, 1}` and `F = {01}` is a triple in the class `C`
   (`inC_dGraph`, `cTriple_pos`), and there are chordal instances of PRESERVE
   (`preserve_pos`).
2. For every definition used in the statements other than `KatonaVarga`, a test that holds and a
   test that fails. The test `isCoNPComplete_pos` has the hypothesis `KatonaVarga`.
3. `KatonaVarga` is one fixed statement. `katonaVarga_pos` draws a consequence from it, and
   `katonaVarga_neg` shows that the same assertion fails for another problem, the one with only
   yes-instances. -/
@[expose] public section
namespace ChordalToughnessUnderEdgeDeletions.Sanity
open ChordalToughnessUnderEdgeDeletions

/-! ## Test graphs -/

/-- The complete bipartite graph on `0, …, n - 1` with the parts `{v < k}` and `{v ≥ k}`. -/
def split (n k : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u.val < k ∧ k ≤ v.val) ∨ (k ≤ u.val ∧ v.val < k)
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inr ⟨h.2, h.1⟩) fun h => Or.inl ⟨h.2, h.1⟩⟩
  loopless := ⟨fun _ h => h.elim (fun h => absurd h.1 (not_lt.2 h.2))
    fun h => absurd h.2 (not_lt.2 h.1)⟩

instance (n k : ℕ) : DecidableRel (split n k).Adj := fun u v =>
  inferInstanceAs (Decidable ((u.val < k ∧ k ≤ v.val) ∨ (k ≤ u.val ∧ v.val < k)))

/-- `K₄` minus the edge `23`: the clique `{0, 1}`, and `2, 3` adjacent to both `0` and `1`. -/
def dGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ (u.val < 2 ∨ v.val < 2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel dGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (u.val < 2 ∨ v.val < 2)))

/-- Deleting `01` from `K₄ - 23` leaves the 4-cycle `0 2 1 3`. -/
theorem del_dGraph : del dGraph {s(0, 1)} = split 4 2 := by
  ext u v
  rw [del_adj]
  revert u v
  decide

/-- If `2` and `3` are not adjacent, deleting `{0, 1}` leaves two components. -/
theorem comps_four (H : SimpleGraph (Fin 4))
    (h0 : ∀ u v : Fin 4, u ∉ ({0, 1} : Finset (Fin 4)) → v ∉ ({0, 1} : Finset (Fin 4)) →
      ¬ H.Adj u v) : comps H {0, 1} = 2 := by
  have h := comps_add_card_eq H {0, 1} h0
  have h2 : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
  omega

/-- A graph on 4 vertices with the cut `{0, 1}` of value 1, in which every set of at most one
vertex leaves a vertex that reaches the others in two steps, has toughness 1. -/
theorem tau_four (H : SimpleGraph (Fin 4))
    (h0 : ∀ u v : Fin 4, u ∉ ({0, 1} : Finset (Fin 4)) → v ∉ ({0, 1} : Finset (Fin 4)) →
      ¬ H.Adj u v)
    (hc : ∀ S : Finset (Fin 4), 4 ≤ 2 * S.card ∨ ∃ c, c ∉ S ∧ ∀ v, v ∉ S →
      v = c ∨ H.Adj c v ∨ ∃ w, w ∉ S ∧ H.Adj c w ∧ H.Adj w v) : tau H = 1 :=
  tau_eq_one H (T := {0, 1}) (comps_four H h0).ge ((comps_four H h0).trans (by decide))
    (comps_le_card_of_cover H hc)

theorem isCut_dGraph : IsCut dGraph {0, 1} := (comps_four dGraph (by decide)).ge

theorem comps_le_dGraph (S : Finset (Fin 4)) (hS : IsCut dGraph S) :
    comps dGraph S ≤ S.card :=
  comps_le_card_of_cover dGraph (by decide +kernel) S hS

theorem tau_dGraph : tau dGraph = 1 := tau_four dGraph (by decide) (by decide +kernel)

theorem tau_cycle : tau (split 4 2) = 1 := tau_four (split 4 2) (by decide) (by decide +kernel)

theorem value_dGraph :
    (({0, 1} : Finset (Fin 4)).card / comps dGraph {0, 1} : ℚ) = 1 := by
  rw [comps_four dGraph (by decide), show ({0, 1} : Finset (Fin 4)).card = 2 by decide]
  exact div_self (Nat.cast_ne_zero.2 (by decide))

/-- `K₄ - 23` with the clique `{0, 1}` and `F = {01}` is in the class `C`. -/
theorem inC_dGraph : InC dGraph {0, 1} {s(0, 1)} where
  clique := by
    rw [Finset.coe_pair, SimpleGraph.isClique_pair]
    decide
  indep := by decide
  all_clique_edges e := by
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_singleton, SimpleGraph.mem_edgeSet, Sym2.mem_iff,
        forall_eq_or_imp, forall_eq]
      revert u v
      decide
  tau_one := tau_dGraph
  single e he := by
    rw [Finset.mem_singleton.1 he, del_dGraph]
    exact tau_cycle

/-! ## Toughness and scattering number -/

theorem comps_bot : comps (⊥ : SimpleGraph (Fin 2)) ∅ = 2 := by
  have h := comps_add_card_eq (⊥ : SimpleGraph (Fin 2)) ∅ fun _ _ _ _ h => h
  simpa using h

theorem comps_pos : comps (⊥ : SimpleGraph (Fin 2)) ∅ = 2 := comps_bot

theorem comps_neg : comps (⊤ : SimpleGraph (Fin 2)) ∅ ≠ 2 := by
  have h := comps_top_le (n := 2) ∅
  omega

theorem isCut_pos : IsCut (⊥ : SimpleGraph (Fin 2)) ∅ := comps_bot.ge

theorem isCut_neg : ¬ IsCut (⊤ : SimpleGraph (Fin 2)) ∅ := not_isCut_top ∅

theorem tau_pos : tau dGraph = 1 := tau_dGraph

/-- A complete graph has no cut, so its toughness is infinite. -/
theorem tau_neg : tau (⊤ : SimpleGraph (Fin 2)) ≠ 1 := by
  rw [tau_eq_top _ not_isCut_top]
  exact WithTop.top_ne_one

theorem sc_pos : sc dGraph = 0 := by
  have hc := comps_four dGraph (by decide)
  have h2 : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
  rw [sc_eq dGraph isCut_dGraph fun S hS => by have := comps_le_dGraph S hS; omega, hc, h2]; rfl

theorem sc_neg : sc (⊤ : SimpleGraph (Fin 2)) ≠ 0 := by
  rw [sc_eq_bot _ not_isCut_top]
  decide

theorem chordal_pos : Chordal (⊤ : SimpleGraph (Fin 3)) := chordal_of_le_three le_rfl _

/-- The 4-cycle is not chordal. -/
theorem chordal_neg : ¬ Chordal (SimpleGraph.cycleGraph 4) := fun h =>
  (h 4 le_rfl).false (SimpleGraph.Embedding.refl)

theorem del_pos : del (⊤ : SimpleGraph (Fin 2)) {s(0, 1)} = ⊥ := by
  ext u v
  rw [del_adj]
  revert u v
  decide

theorem del_neg : del (⊤ : SimpleGraph (Fin 2)) ∅ ≠ ⊥ := by
  rw [del_empty]
  exact top_ne_bot

theorem optimalCut_pos : OptimalCut dGraph (some {0, 1}) :=
  ⟨isCut_dGraph, by rw [tau_dGraph, value_dGraph, WithTop.coe_one]⟩

theorem optimalCut_neg : ¬ OptimalCut dGraph none := tau_ne_top dGraph isCut_dGraph

theorem inC_pos : InC dGraph {0, 1} {s(0, 1)} := inC_dGraph

/-- Two non-adjacent vertices: toughness `0`, not `1`. -/
theorem inC_neg : ¬ InC (⊥ : SimpleGraph (Fin 2)) ∅ ∅ := fun h => by
  have h1 := tau_le (⊥ : SimpleGraph (Fin 2)) isCut_pos
  rw [h.tau_one, Finset.card_empty, Nat.cast_zero, zero_div, ← WithTop.coe_one,
    WithTop.coe_le_coe] at h1
  exact (not_le.2 zero_lt_one) h1

/-! ## The problems -/

theorem preserve_pos : Preserve ⟨3, ⊤, ∅⟩ :=
  ⟨chordal_of_le_three le_rfl _, by simp, congrArg tau (del_empty _)⟩

/-- Deleting `01` from the triangle leaves the path `0 2 1` with the cut `{2}`. -/
theorem preserve_neg : ¬ Preserve ⟨3, ⊤, {s(0, 1)}⟩ := by
  rintro ⟨-, -, h⟩
  change tau (del (⊤ : SimpleGraph (Fin 3)) {s(0, 1)}) = tau ⊤ at h
  have hc : IsCut (del (⊤ : SimpleGraph (Fin 3)) {s(0, 1)}) {2} := by
    have h1 := comps_add_card_eq (del (⊤ : SimpleGraph (Fin 3)) {s(0, 1)}) {2} (by
      intro u v hu hv
      rw [del_adj]
      revert u v
      decide)
    have h2 : ({2} : Finset (Fin 3)).card = 1 := rfl
    unfold IsCut
    omega
  exact tau_ne_top _ hc (h.trans (tau_eq_top _ not_isCut_top))

theorem cTriple_pos : Nonempty CTriple := ⟨⟨⟨4, dGraph, {0, 1}, {s(0, 1)}⟩, inC_dGraph⟩⟩

/-- The class `C` has no graph without vertices: its toughness is infinite. -/
theorem cTriple_neg : ¬ ∃ x : CTriple, x.1.n = 0 := by
  rintro ⟨⟨⟨n, G, K, F⟩, h⟩, hn⟩
  change n = 0 at hn
  subst hn
  have h1 : tau G = 1 := h.tau_one
  rw [tau_eq_top G fun S hS => by
    have := comps_add_card_le G S
    unfold IsCut at hS
    omega] at h1
  exact WithTop.top_ne_one h1

private theorem split_regular (v : Fin 12) : ((split 12 6).neighborSet v).ncard = 6 := by
  rw [SimpleGraph.ncard_neighborSet]
  revert v
  decide +kernel

private theorem split_bipartite : (split 12 6).IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun v => if v.val < 6 then (0 : Fin 2) else 1) fun {u v} h => by
    revert u v
    decide +kernel⟩

/-- The complete bipartite graph `K_{6,6}` is 6-regular and bipartite. -/
theorem regBip_pos : Nonempty RegBip :=
  ⟨⟨⟨12, split 12 6⟩, split_regular, split_bipartite⟩⟩

/-- A graph with one vertex is not 6-regular. -/
theorem regBip_neg : ¬ ∃ B : RegBip, B.1.n = 1 := by
  rintro ⟨⟨⟨n, G⟩, h, _⟩, hn⟩
  change n = 1 at hn
  subst hn
  have h1 : (G.neighborSet 0).ncard = 6 := h 0
  have h2 := Set.ncard_le_ncard (Set.subset_univ (G.neighborSet 0))
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h2
  omega

/-! ## Instances and their bit strings -/

theorem finGraph_pos : (⟨2, ⊤⟩ : FinGraph).graph.Adj (0 : Fin 2) (1 : Fin 2) := by
  change (⊤ : SimpleGraph (Fin 2)).Adj 0 1; simp

theorem finGraph_neg : ¬ (⟨2, ⊥⟩ : FinGraph).graph.Adj (0 : Fin 2) (1 : Fin 2) := by
  change ¬ (⊥ : SimpleGraph (Fin 2)).Adj 0 1; simp

theorem deletion_pos : (⟨2, ⊤, {s(0, 1)}⟩ : Deletion).F.card = 1 := rfl

theorem deletion_neg : (⟨2, ⊤, ∅⟩ : Deletion).F.card ≠ 1 := by decide

theorem triple_pos : (⟨2, ⊤, {0}, ∅⟩ : Triple).K.card = 1 := rfl

theorem triple_neg : (⟨2, ⊤, ∅, ∅⟩ : Triple).K.card ≠ 1 := by decide

theorem rows_pos : rows (fun u v : Fin 2 => u ≠ v) = [false, true, true, false] := by
  simp [rows, List.finRange_succ]

theorem rows_neg : rows (fun u v : Fin 1 => u = v) ≠ rows fun u v : Fin 1 => u ≠ v := by
  simp [rows, List.finRange_succ]

theorem marks_pos : marks (fun v : Fin 2 => v = 1) = [false, true] := by
  simp [marks, List.finRange_succ]

theorem marks_neg : marks (fun v : Fin 2 => v = 1) ≠ [true, false] := by
  simp [marks, List.finRange_succ]

/-- One edge: two ones, a zero, and the rows `01` and `10`. -/
theorem encGraph_pos : encGraph ⟨2, ⊤⟩ = [true, true, false, false, true, true, false] := by
  simp [encGraph, rows, List.finRange_succ]

theorem encGraph_neg : encGraph ⟨2, ⊤⟩ ≠ encGraph ⟨2, ⊥⟩ := by
  simp [encGraph, rows, List.finRange_succ]

theorem encDel_pos : encDel ⟨1, ⊥, ∅⟩ = [true, false, false, false] := by
  simp [encDel, encGraph, rows, List.finRange_succ]

theorem encDel_neg : encDel ⟨1, ⊥, ∅⟩ ≠ encDel ⟨1, ⊥, {s(0, 0)}⟩ := by
  simp [encDel, encGraph, rows, List.finRange_succ]

theorem encTriple_pos : encTriple ⟨1, ⊥, {0}, ∅⟩ = [true, false, false, true, false] := by
  simp [encTriple, encGraph, rows, marks, List.finRange_succ]

theorem encTriple_neg : encTriple ⟨1, ⊥, {0}, ∅⟩ ≠ encTriple ⟨1, ⊥, ∅, ∅⟩ := by
  simp [encTriple, encGraph, rows, marks, List.finRange_succ]

theorem encC_pos : encC ⟨⟨4, dGraph, {0, 1}, {s(0, 1)}⟩, inC_dGraph⟩ =
    encTriple ⟨4, dGraph, {0, 1}, {s(0, 1)}⟩ := rfl

theorem encC_neg : encC ⟨⟨4, dGraph, {0, 1}, {s(0, 1)}⟩, inC_dGraph⟩ ≠ [] := by
  simp [encC, encTriple, encGraph]

theorem encRegBip_pos (B : RegBip) : encRegBip B = encGraph B.1 := rfl

theorem encRegBip_neg (B : RegBip) : encRegBip B ≠ [] := by
  simp [encRegBip, encGraph]

/-! ## Answers and their bit strings -/

theorem natCode_zero : natCode 0 = [false] := by
  rw [natCode, Nat.zero_bits]; rfl

theorem natCode_one : natCode 1 = [true, false, true] := by
  rw [natCode, Nat.one_bits]; rfl

theorem natCode_pos : natCode 1 = [true, false, true] := natCode_one

theorem natCode_neg : natCode 0 ≠ natCode 1 := by
  rw [natCode_zero, natCode_one]; decide

theorem intCode_pos : intCode (-1) = [true, true, false, true] := by
  rw [intCode, show (-1 : ℤ).natAbs = 1 from rfl, natCode_one]; decide

theorem intCode_neg : intCode 1 ≠ intCode (-1) := fun h => by
  have := congrArg List.head? h
  revert this
  decide

theorem ratCode_pos : ratCode 1 = [false, true, false, true, true, false, true] := by
  rw [ratCode, Rat.num_one, Rat.den_one,
    show (1 : ℤ).natAbs = 1 from rfl, natCode_one]; decide

theorem ratCode_neg : ratCode 1 ≠ ratCode (-1) := fun h => by
  have := congrArg List.head? h
  revert this
  decide

theorem tauCode_pos : tauCode 1 = true :: ratCode 1 := rfl

theorem tauCode_neg : tauCode ⊤ ≠ tauCode 1 := fun h => by
  have := congrArg List.head? h
  revert this
  decide

theorem scCode_pos : scCode 0 = true :: intCode 0 := rfl

theorem scCode_neg : scCode ⊥ ≠ scCode 0 := fun h => by
  have := congrArg List.head? h
  revert this
  decide

theorem cutCode_pos : cutCode (some ({0} : Finset (Fin 2))) = [true, true, false] := by
  simp [cutCode, marks, List.finRange_succ]

theorem cutCode_neg :
    cutCode (none : Option (Finset (Fin 2))) ≠ cutCode (some (∅ : Finset (Fin 2))) := by
  simp [cutCode]

theorem pairCode_pos : pairCode [true, false] [false, true] =
    [true, true, true, false, false, false, true] := rfl

theorem pairCode_neg : pairCode [] [false] ≠ pairCode [false] [] := by decide

/-! ## Running time, P, NP and coNP -/

/-- The identity machine copies its input within its time bound. -/
theorem solvesWithin_pos :
    ∃ T, SolvesWithin (fun x : List Bool => x) (fun _ => True) (fun a y => y = a) T :=
  ⟨_, SolvesWithin.of_polyTime (Turing.idComputableInPolyTime fun x : List Bool => x) _⟩

/-- No machine halts in `0` steps. -/
theorem solvesWithin_neg :
    ¬ SolvesWithin (fun x : List Bool => x) (fun _ => True) (fun _ _ => True) fun _ => 0 :=
  fun ⟨_, h⟩ => by
    obtain ⟨_, -, ⟨ho⟩⟩ := h [] trivial
    exact not_outputsInTime_zero ho

theorem polyTimeDecidable_pos : PolyTimeDecidable (fun x : List Bool => x) fun _ => True :=
  ⟨fun _ => true, PolyTime.computable (fun _ => [true]) (PolyTime.const' _) fun _ => rfl,
    fun _ => iff_of_true trivial rfl⟩

/-- A problem is not decidable if a yes-instance and a no-instance have the same bit string. -/
theorem polyTimeDecidable_neg : ¬ PolyTimeDecidable (fun _ : Bool => []) fun b => b = true :=
  fun h => absurd ((h.same (a := true) (b := false) rfl).1 rfl) (by decide)

theorem inNP_pos : InNP (fun x : List Bool => x) fun _ => False := inNP_false _

/-- A problem is not in NP if a yes-instance and a no-instance have the same bit string. -/
theorem inNP_neg : ¬ InNP (fun _ : Bool => []) fun b => b = true := fun h =>
  absurd (InNP.same h (a := true) (b := false) rfl rfl) (by decide)

/-- A problem that contains every language in NP is NP-hard. -/
theorem npHard_pos : NPHard
    (fun a : {L : List Bool → Prop // InNP (fun x => x) L} × List Bool => a.2)
    fun a => a.1.1 a.2 := by
  intro L hL
  let m := Turing.idComputableInPolyTime fun x : List Bool => x
  exact ⟨fun x => (⟨L, hL⟩, x), ⟨⟨m.toTM2ComputableAux, m.time, m.outputsFun⟩⟩,
    fun _ => Iff.rfl⟩

theorem npHard_neg : ¬ NPHard (fun x : List Bool => x) fun _ => True := npHard_true _

theorem inCoNP_pos : InCoNP (fun x : List Bool => x) fun _ => True :=
  (inNP_false _).congr fun _ => not_true

theorem inCoNP_neg : ¬ InCoNP (fun _ : Bool => []) fun b => b = true := fun h =>
  absurd rfl (InNP.same h (a := false) (b := true) rfl (by decide))

/-- With the cited theorem, recognizing 1-tough 6-regular bipartite graphs is coNP-complete. -/
theorem isCoNPComplete_pos (h : KatonaVarga) :
    IsCoNPComplete encRegBip fun B => (1 : WithTop ℚ) ≤ tau B.1.graph := h

/-- A problem without no-instances is not coNP-complete, although it is in coNP. -/
theorem isCoNPComplete_neg : ¬ IsCoNPComplete (fun x : List Bool => x) fun _ => True :=
  fun h => npHard_false _ (h.2.congr fun _ => not_true.symm)

/-- The cited theorem places 1-toughness of 6-regular bipartite graphs in coNP. -/
theorem katonaVarga_pos (h : KatonaVarga) :
    InCoNP encRegBip fun B => (1 : WithTop ℚ) ≤ tau B.1.graph := h.1

/-- The statement of the cited theorem fails for the problem with only yes-instances. -/
theorem katonaVarga_neg : ¬ IsCoNPComplete encRegBip fun _ => True :=
  fun h => npHard_false _ (h.2.congr fun _ => not_true.symm)

end ChordalToughnessUnderEdgeDeletions.Sanity
end
