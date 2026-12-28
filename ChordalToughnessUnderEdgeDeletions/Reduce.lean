/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChordalToughnessUnderEdgeDeletions.Gadget
public import ChordalToughnessUnderEdgeDeletions.Machine
public import ChordalToughnessUnderEdgeDeletions.Codec
public import ChordalToughnessUnderEdgeDeletions.ReduceSide

/-! # Hardness

The reduction from recognizing 1-tough 6-regular bipartite graphs. It sends a connected graph `B`
to `(G(B), X, E(X))`, and the graph without vertices and the graphs that are not connected to two
fixed triples. Under the hypothesis `KatonaVarga` it follows that no machine computes the answers
of part (1) on the pairs `(G, F)` with `(G, K, F)` in `C` for some `K` within
`C · (|F| + 1)^k · (n + 1)^k` steps unless every language of bit strings in coNP is decidable in
polynomial time. -/
@[expose] public section
namespace ChordalToughnessUnderEdgeDeletions

namespace Reduce

/-! ## The reduction -/

/-- The triple `(G(B), X, E(X))`. -/
noncomputable def splitTriple {n : ℕ} (B : SimpleGraph (Fin n)) (X : Finset (Fin n)) : Triple :=
  ⟨n, gadget B X, X, cliqueEdges X⟩

/-- A triple `(G, K, F)` as the instance `(G, F)` of PRESERVE. -/
def toDel (x : Triple) : Deletion := ⟨x.n, x.graph, x.F⟩

open Classical in
/-- The reduction: the yes-instance from `K_{6,6}` for the graph without vertices, the triple
`(G(B), X, E(X))` for a connected `B`, and the no-instance from `B₀` otherwise. -/
noncomputable def red (Γ : FinGraph) : Triple :=
  if Γ.n = 0 then splitTriple K66 X66 else
    if Γ.graph.Connected then splitTriple Γ.graph (side Γ.graph) else splitTriple B0 X0

/-- The reduction on decoded graphs, with the tables of `(G, K, F)` written by `out` and the two
fixed answers `yes` and `no`. -/
noncomputable def redWord
    (out : Unary × List (List Bool) × List Bool × List (List Bool) → List Bool)
    (yes no : List Bool) (d : Unary × List (List Bool)) : List Bool :=
  bif d.2.isEmpty then yes else
    bif reached d.1.val (search d) then
      out (d.1, gadgetRows d.1.val d.2 (search d).1, (search d).1,
        cliqueRows d.1.val (search d).1)
    else no

theorem polyTime_redWord
    {out : Unary × List (List Bool) × List Bool × List (List Bool) → List Bool}
    (ho : PolyTime out) (yes no : List Bool) : PolyTime (redWord out yes no) := by
  have h1 : PolyTime fun d : Unary × List (List Bool) => d.1 := PolyTime.id'.fst
  have h2 : PolyTime fun d : Unary × List (List Bool) => d.2 := PolyTime.id'.snd
  have h3 := polyTime_search.fst
  exact h2.isEmpty.cond (.const' yes) ((polyTime_reached h1 polyTime_search).cond
    (ho.comp' (h1.pair ((polyTime_gadgetRows h1 h2 h3).pair (h3.pair
      (polyTime_cliqueRows h1 h3))))) (.const' no))

theorem redWord_eq {out : Unary × List (List Bool) × List Bool × List (List Bool) → List Bool}
    {enc : Triple → List Bool}
    (h : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (K : Finset (Fin n)) (F : Finset (Sym2 (Fin n))),
      out (Unary.mk n, adjTable G, mask K, pairTable F) = enc ⟨n, G, K, F⟩) (Γ : FinGraph) :
    redWord out (enc (splitTriple K66 X66)) (enc (splitTriple B0 X0)) (decodeGraph (encGraph Γ)) =
      enc (red Γ) := by
  obtain ⟨n, G⟩ := Γ
  rw [decodeGraph_enc]
  unfold redWord red
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [adjTable]
  · have he : (adjTable G).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff]
      simpa [adjTable] using hn
    simp only [he, Bool.cond_false, ite_eq_right hn.ne']
    by_cases hc : G.Connected
    · rw [(reached_iff hn).2 hc, ite_eq_left hc, Bool.cond_true, search_eq,
        gadgetRows_eq, cliqueRows_eq, h]
      rfl
    · have : reached n (search (Unary.mk n, adjTable G)) = false := by
        rw [← Bool.not_eq_true, reached_iff hn]; exact hc
      rw [this, ite_eq_right hc, Bool.cond_false]

/-! ## Correctness -/

section facts
variable {n : ℕ} {B : SimpleGraph (Fin n)} {X : Finset (Fin n)}

private theorem triple_inC (hreg : ∀ v, (B.neighborSet v).ncard = 6) (hX : IsSide B X)
    (hc : B.Connected) : InC (splitTriple B X).graph (splitTriple B X).K (splitTriple B X).F :=
  gadget_inC hreg hX hc

private theorem triple_iff (hreg : ∀ v, (B.neighborSet v).ncard = 6) (hX : IsSide B X)
    (hc : B.Connected) :
    tau (del (splitTriple B X).graph (splitTriple B X).F) = tau (splitTriple B X).graph ↔
      1 ≤ tau B := by
  have hn : 0 < n := by
    obtain ⟨v⟩ := hc.nonempty
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt
  have h1 : tau (splitTriple B X).graph = 1 := (triple_inC hreg hX hc).tau_one
  have h2 : del (splitTriple B X).graph (splitTriple B X).F = B := del_gadget hX
  rw [h1, h2]
  exact ⟨fun h => h.ge, fun h => le_antisymm (tau_le_one hreg hX hn) h⟩

end facts

/-- Every output of the reduction comes from a connected 6-regular bipartite graph that is
1-tough exactly when the input is. -/
private theorem red_spec (B : RegBip) : ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (X : Finset (Fin m)),
    (∀ v, (H.neighborSet v).ncard = 6) ∧ IsSide H X ∧ H.Connected ∧ red B.1 = splitTriple H X ∧
      (1 ≤ tau H ↔ 1 ≤ tau B.1.graph) := by
  obtain ⟨⟨n, G⟩, hreg, hb⟩ := B
  change ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (X : Finset (Fin m)),
    (∀ v, (H.neighborSet v).ncard = 6) ∧ IsSide H X ∧ H.Connected ∧ red ⟨n, G⟩ = splitTriple H X ∧
      (1 ≤ tau H ↔ 1 ≤ tau G)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨12, K66, X66, K66_regular, K66_side, K66_connected, ite_eq_left rfl,
      iff_of_true K66_tau ?_⟩
    rw [tau_fin_zero]
    exact le_top
  · by_cases hc : G.Connected
    · exact ⟨n, G, side G, hreg, side_isSide hb hc, hc,
        (ite_eq_right hn.ne').trans (ite_eq_left hc), Iff.rfl⟩
    · exact ⟨74, B0, X0, B0_regular, B0_side, B0_connected,
        (ite_eq_right hn.ne').trans (ite_eq_right hc),
        iff_of_false (not_le.2 B0_tau) (not_le.2 (tau_lt_one_of_not_connected hn hc))⟩

theorem red_inC (B : RegBip) : InC (red B.1).graph (red B.1).K (red B.1).F := by
  obtain ⟨m, H, X, h1, h2, h3, h4, -⟩ := red_spec B
  rw [h4]
  exact triple_inC h1 h2 h3

theorem red_iff (B : RegBip) :
    tau (del (red B.1).graph (red B.1).F) = tau (red B.1).graph ↔ 1 ≤ tau B.1.graph := by
  obtain ⟨m, H, X, h1, h2, h3, h4, h5⟩ := red_spec B
  rw [h4, triple_iff h1 h2 h3, h5]

/-- On the class `C`, PRESERVE is the equality of the two toughness values. -/
theorem preserve_iff {x : Triple} (h : InC x.graph x.K x.F) :
    Preserve (toDel x) ↔ tau (del x.graph x.F) = tau x.graph :=
  ⟨fun hp => hp.2.2, fun ht => ⟨chordal_of_split h.clique h.indep,
    fun e he => ((h.all_clique_edges e).1 (Finset.mem_coe.1 he)).1, ht⟩⟩

/-- The tables of a triple written as an instance of PRESERVE. -/
noncomputable def dropK (x : Unary × List (List Bool) × List Bool × List (List Bool)) :
    List Bool := encodeDel (x.1, x.2.1, x.2.2.2)

theorem polyTime_dropK : PolyTime dropK :=
  encodeDel_polyTime.comp' (PolyTime.id'.fst.pair
    (PolyTime.id'.snd.fst.pair PolyTime.id'.snd.snd.snd))

theorem dropK_eq (n : ℕ) (G : SimpleGraph (Fin n)) (K : Finset (Fin n))
    (F : Finset (Sym2 (Fin n))) :
    dropK (Unary.mk n, adjTable G, mask K, pairTable F) = encDel (toDel ⟨n, G, K, F⟩) :=
  encodeDel_eq G F

/-! ## Recognizing the code of the toughness `1` at the start of a word -/

private theorem replicate_inj : ∀ (a b : ℕ) (x y : List Bool),
    List.replicate a true ++ false :: x = List.replicate b true ++ false :: y → a = b ∧ x = y
  | 0, 0, x, y, h => by simpa using h
  | 0, b + 1, x, y, h => by simp [List.replicate_succ] at h
  | a + 1, 0, x, y, h => by simp [List.replicate_succ] at h
  | a + 1, b + 1, x, y, h => by
    rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append] at h
    have := replicate_inj a b x y (List.cons.inj h).2
    exact ⟨by omega, this.2⟩

private theorem natCode_inj {a b : ℕ} {x y : List Bool} (h : natCode a ++ x = natCode b ++ y) :
    a = b ∧ x = y := by
  simp only [natCode, List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨h1, h2⟩ := replicate_inj _ _ _ _ h
  obtain ⟨h3, h4⟩ := List.append_inj h2 h1
  exact ⟨by rw [← ofBits_bits a, h3, ofBits_bits], h4⟩

private theorem tauCode_one {t : WithTop ℚ} {x y : List Bool}
    (h : tauCode t ++ x = tauCode ((1 : ℚ) : WithTop ℚ) ++ y) : t = 1 := by
  induction t using WithTop.recTopCoe with
  | top => simp [tauCode] at h
  | coe q =>
    simp only [tauCode, ratCode, List.append_assoc, List.cons_append, List.nil_append,
      List.cons.injEq, true_and] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨h3, h4⟩ := natCode_inj h2
    obtain ⟨h5, -⟩ := natCode_inj h4
    have h6 : ¬ q.num < 0 := by simpa using h1
    have h7 : q.num = 1 := by
      have : (1 : ℚ).num.natAbs = 1 := rfl
      omega
    rw [← WithTop.coe_one]
    exact congrArg _ (Rat.ext h7 h5)

/-- The test whether a word starts with the code of `1`. -/
def startsOne (y : List Bool) : Bool :=
  decide (y.take (tauCode ((1 : ℚ) : WithTop ℚ)).length = tauCode ((1 : ℚ) : WithTop ℚ))

theorem polyTime_startsOne : PolyTime startsOne :=
  PolyTime.decide_eq (PolyTime.id'.take (.const' _)) (.const' _)

theorem startsOne_iff (t : WithTop ℚ) (x : List Bool) :
    startsOne (tauCode t ++ x) = true ↔ t = 1 := by
  rw [startsOne, decide_eq_true_iff]
  constructor
  · intro h
    refine tauCode_one (x := x) (y := (tauCode t ++ x).drop
      (tauCode ((1 : ℚ) : WithTop ℚ)).length) ?_
    conv_lhs => rw [← List.take_append_drop (tauCode ((1 : ℚ) : WithTop ℚ)).length
      (tauCode t ++ x), h]
  · rintro rfl
    exact List.take_left

/-! ## Time bounds on the class `C` -/

private theorem card_le {n : ℕ} (F : Finset (Sym2 (Fin n))) : F.card ≤ n * n := by
  refine (Finset.card_le_univ F).trans ?_
  simpa using Fintype.card_le_of_surjective (fun p : Fin n × Fin n => s(p.1, p.2))
    fun e => by induction e with | h a b => exact ⟨(a, b), rfl⟩

private theorem length_rows {n : ℕ} (p : Fin n → Fin n → Prop) :
    (rows p).length = n * n := by
  simp [rows, List.length_flatMap]

private theorem length_encGraph (Γ : FinGraph) :
    (encGraph Γ).length = Γ.n + (Γ.n * Γ.n + 1) := by
  simp [encGraph, length_rows]

private theorem time_le {f n m L : ℕ} (hf : f ≤ n * n) (hL : n + (n * n + 1) ≤ L)
    (hm : m = L) (C k : ℕ) : C * (f + 1) ^ k * (n + 1) ^ k ≤
      (Polynomial.C C * (Polynomial.X + 1) ^ k * (Polynomial.X + 1) ^ k).eval m := by
  subst hm
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left (by omega) k))
    (Nat.pow_le_pow_left (by omega) k)

/-- A polynomial-time test on the words of the triples in `C` that decides PRESERVE there gives
polynomial-time deciders for all of coNP. -/
private theorem coNP_of_test (h : NPHard encC fun x => ¬ tau (del x.1.graph x.1.F) = tau x.1.graph)
    {D : List Bool → Bool} (hD : PolyTime D)
    (hx : ∀ x : Triple, InC x.graph x.K x.F →
      (D (encTriple x) = true ↔ tau (del x.graph x.F) = tau x.graph)) :
    ∀ L : List Bool → Prop, InCoNP (fun w => w) L → PolyTimeDecidable (fun w => w) L := by
  intro L hL
  obtain ⟨f, ⟨M⟩, hf⟩ := h (fun a => ¬ L a) hL
  refine polyTimeDecidable_of_word (D := fun w => D (encC (f w)))
    (hD.comp' (polyTime_of_computable M)) fun w => ?_
  exact (not_iff_not.1 (hf w)).trans (hx (f w).1 (f w).2).symm

end Reduce

open Reduce

theorem preserve_npHard (h : KatonaVarga) : NPHard encDel fun x => ¬ Preserve x := by
  refine NPHard.of_word h.2 (W := fun w => redWord dropK (encDel (toDel (splitTriple K66 X66)))
    (encDel (toDel (splitTriple B0 X0))) (decodeGraph w))
    ((polyTime_redWord polyTime_dropK _ _).comp' decodeGraph_polyTime)
    (fun B => toDel (red B.1))
    (fun B => redWord_eq (enc := fun x => encDel (toDel x)) dropK_eq B.1) fun B => ?_
  exact not_congr ((red_iff B).symm.trans (preserve_iff (red_inC B)).symm)

theorem preserveC_npHard (h : KatonaVarga) :
    NPHard encTriple fun x =>
      ¬ (InC x.graph x.K x.F ∧ tau (del x.graph x.F) = tau x.graph) := by
  refine NPHard.of_word h.2 (W := fun w => redWord encodeTriple (encTriple (splitTriple K66 X66))
    (encTriple (splitTriple B0 X0)) (decodeGraph w))
    ((polyTime_redWord encodeTriple_polyTime _ _).comp' decodeGraph_polyTime)
    (fun B => red B.1)
    (fun B => redWord_eq (fun _ => encodeTriple_eq) B.1) fun B => ?_
  exact not_congr ((red_iff B).symm.trans (and_iff_right (red_inC B)).symm)

theorem preserveCP_npHard (h : KatonaVarga) :
    NPHard encC fun x => ¬ tau (del x.1.graph x.1.F) = tau x.1.graph := by
  refine NPHard.of_word h.2 (W := fun w => redWord encodeTriple (encTriple (splitTriple K66 X66))
    (encTriple (splitTriple B0 X0)) (decodeGraph w))
    ((polyTime_redWord encodeTriple_polyTime _ _).comp' decodeGraph_polyTime)
    (fun B => (⟨red B.1, red_inC B⟩ : CTriple))
    (fun B => redWord_eq (fun _ => encodeTriple_eq) B.1) fun B => ?_
  exact not_congr (red_iff B).symm

theorem no_polynomial_factor_of (h : KatonaVarga) :
    ¬ ((∃ C k : ℕ, SolvesWithin encDel (fun x => ∃ K, InC x.graph K x.F)
      (fun x y => ∃ S, OptimalCut (del x.graph x.F) S ∧
        y = tauCode (tau (del x.graph x.F)) ++ scCode (sc (del x.graph x.F)) ++ cutCode S)
      (fun x => C * (x.F.card + 1) ^ k * (x.n + 1) ^ k)) ∧
    ¬ ∀ L : List Bool → Prop, InCoNP (fun w => w) L → PolyTimeDecidable (fun w => w) L) := by
  rintro ⟨⟨C, k, hM⟩, hn⟩
  obtain ⟨M, hM, hR⟩ := polyTime_of_solvesWithin hM _ fun x _ =>
    time_le (L := (encDel x).length) (card_le x.F)
      (by rw [encDel, List.length_append, length_encGraph]; exact Nat.le_add_right _ _) rfl C k
  refine hn (coNP_of_test (preserveCP_npHard h)
    (D := fun w => startsOne (M (dropK (decodeTriple w))))
    (polyTime_startsOne.comp' (hM.comp' (polyTime_dropK.comp' decodeTriple_polyTime)))
    fun x hx => ?_)
  obtain ⟨S, -, hy⟩ := hR (toDel x) ⟨x.K, hx⟩
  rw [decodeTriple_enc, dropK_eq, hy, List.append_assoc, startsOne_iff, hx.tau_one]
  rfl

theorem no_polynomial_decision_of (h : KatonaVarga) :
    ¬ ((∃ C k : ℕ, SolvesWithin encTriple (fun x => InC x.graph x.K x.F)
      (fun x y => ∃ b : Bool, y = [b] ∧ (b = true ↔ tau (del x.graph x.F) = tau x.graph))
      (fun x => C * (x.F.card + 1) ^ k * (x.n + 1) ^ k)) ∧
    ¬ ∀ L : List Bool → Prop, InCoNP (fun w => w) L → PolyTimeDecidable (fun w => w) L) := by
  rintro ⟨⟨C, k, hM⟩, hn⟩
  obtain ⟨M, hM, hR⟩ := polyTime_of_solvesWithin hM _ fun x _ =>
    time_le (L := (encTriple x).length) (card_le x.F)
      (by
        rw [encTriple, List.append_assoc, List.length_append, length_encGraph]
        exact Nat.le_add_right _ _) rfl C k
  refine hn (coNP_of_test (preserveCP_npHard h) (D := fun w => (M w).headD false)
    (hM.headD (.const' false)) fun x hx => ?_)
  obtain ⟨b, hy, hb⟩ := hR x hx
  rw [hy]
  exact hb

end ChordalToughnessUnderEdgeDeletions
