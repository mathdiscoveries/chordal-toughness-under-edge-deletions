/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChordalToughnessUnderEdgeDeletions.Solver
public import ChordalToughnessUnderEdgeDeletions.Gadget

/-! # Verifiers and the membership test of `C`

A cut of `G - F` of ratio below `τ(G)` certifies a no-instance of PRESERVE; chordality and
`F ⊆ E(G)` are tested directly. Membership in `C` is tested with the algorithm of part (1) for
single edges. -/
@[expose] public section
noncomputable section
namespace ChordalToughnessUnderEdgeDeletions

namespace Verifier

/-! ## The tests on tables -/

/-- The entry `(u, v)` of a table of bits (`false` outside the table). -/
def at2 (A : List (List Bool)) (u v : ℕ) : Bool := (A.getD u []).getD v false

/-- All pairs `(u, v)` with `u, v < n`. -/
def pairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun u => (List.range n).map fun v => (u, v)

/-- The table of `G - F` from the table `A` of `G` and the table `T` of `F`. -/
def delTab (A T : List (List Bool)) : List (List Bool) :=
  List.zipWith (List.zipWith fun a t => a && !t) A T

/-- If the pair `p` is in the table `x.2`, it is in the table `x.1`. -/
def subOk (x : List (List Bool) × List (List Bool)) (p : ℕ × ℕ) : Bool :=
  !at2 x.2 p.1 p.2 || at2 x.1 p.1 p.2

/-- Every pair of the table `T` is an edge of the table `A`. -/
def subB (n : Unary) (A T : List (List Bool)) : Bool :=
  (pairs n.val).all (subOk (A, T))

/-- The certificate read as the `n` bits of a vertex set (bit `v` is `c.getD v false`). -/
def certMask (n : Unary) (c : List Bool) : List Bool :=
  (List.range n.val).map fun v => c.getD v false

/-- `r < o`, with `none` read as infinity. -/
def ltTop (r : ℚ) (o : Option ℚ) : Bool :=
  match o with
  | none => true
  | some q => decide (r < q)

/-- For a chordal graph `G`, the test that the certificate is a cut of `G - F` whose ratio
`|S| / c(G - F - S)` is below `τ(G)`. The data are `n`, the table of `G` and the table of `F`. -/
def cutB (x : (Unary × List (List Bool) × List (List Bool)) × List Bool) : Bool :=
  decide (2 ≤ compsAlg (x.1.1, delTab x.1.2.1 x.1.2.2, certMask x.1.1 x.2)) &&
    ltTop ((((certMask x.1.1 x.2).filter fun b => b).length : ℚ) /
      (compsAlg (x.1.1, delTab x.1.2.1 x.1.2.2, certMask x.1.1 x.2) : ℚ)) (tauAlg (x.1.1, x.1.2.1))

/-- The verifier of the complement of PRESERVE on the decoded instance and the certificate:
`G` is not chordal, or `F` is not a set of edges of `G`, or the certificate is a cut of `G - F`
of ratio below `τ(G)`. -/
def delCheck (x : (Unary × List (List Bool) × List (List Bool)) × List Bool) : Bool :=
  !chordalB (x.1.1, x.1.2.1) || !subB x.1.1 x.1.2.1 x.1.2.2 || cutB x

/-- The verifier of the complement of PRESERVE on words. -/
def delV (w : List Bool) : Bool := delCheck (decodeDel (unpair w).1, (unpair w).2)

/-- The tests of `C` on one pair `(u, v)`: the clique, the independent set, the table of `F`
and the toughness after deleting the edge `uv` of `F` (for `u < v`). -/
def pairOk (d : Unary × List (List Bool) × List Bool × List (List Bool)) (p : ℕ × ℕ) : Bool :=
  (!(d.2.2.1.getD p.1 false && d.2.2.1.getD p.2 false) || decide (p.1 = p.2) ||
      at2 d.2.1 p.1 p.2) &&
    (d.2.2.1.getD p.1 false || d.2.2.1.getD p.2 false || !at2 d.2.1 p.1 p.2) &&
    (!at2 d.2.2.2 p.1 p.2 ||
      (at2 d.2.1 p.1 p.2 && d.2.2.1.getD p.1 false && d.2.2.1.getD p.2 false)) &&
    (!(at2 d.2.1 p.1 p.2 && d.2.2.1.getD p.1 false && d.2.2.1.getD p.2 false) ||
      at2 d.2.2.2 p.1 p.2) &&
    (!(decide (p.1 < p.2) && at2 d.2.2.2 p.1 p.2) ||
      decide (tauEdgeAlg (d.1, d.2.1, p.1, p.2) = some 1))

/-- The membership test of `C` on a decoded triple. -/
def inCB (d : Unary × List (List Bool) × List Bool × List (List Bool)) : Bool :=
  decide (tauAlg (d.1, d.2.1) = some 1) && (pairs d.1.val).all (pairOk d)

/-- The verifier of the complement of `C ∩ PRESERVE` on the decoded triple and the
certificate. -/
def triCheck (x : (Unary × List (List Bool) × List Bool × List (List Bool)) × List Bool) :
    Bool :=
  !inCB x.1 || cutB ((x.1.1, x.1.2.1, x.1.2.2.2), x.2)

/-- The verifier of the complement of `C ∩ PRESERVE` on words. -/
def triV (w : List Bool) : Bool := triCheck (decodeTriple (unpair w).1, (unpair w).2)

/-! ## Polynomial time -/

section poly
variable {α : Type} [Enc α]

@[fun_prop]
theorem polyTime_at2 {r : α → List (List Bool)} {i j : α → ℕ} (hr : PolyTime r)
    (hi : PolyTime i) (hj : PolyTime j) : PolyTime fun a => at2 (r a) (i a) (j a) := by
  unfold at2; fun_prop

@[fun_prop]
theorem polyTime_pairs {n : α → Unary} (hn : PolyTime n) :
    PolyTime fun a => pairs (n a).val := by
  unfold pairs
  refine PolyTime.flatMap (f := fun a u => (List.range (n a).val).map fun v => (u, v))
    (hf := ?_) (hl := by fun_prop)
  exact PolyTime.map (f := fun (p : α × ℕ) v => (p.2, v)) (hf := by fun_prop)
    (hl := by fun_prop)

@[fun_prop]
theorem polyTime_delTab {A T : α → List (List Bool)} (hA : PolyTime A) (hT : PolyTime T) :
    PolyTime fun a => delTab (A a) (T a) := by
  unfold delTab
  exact PolyTime.zipWith (f := fun _ r s => List.zipWith (fun a t => a && !t) r s) hA hT
    (PolyTime.zipWith (f := fun _ a t => a && !t) (by fun_prop) (by fun_prop) (by fun_prop))

@[fun_prop]
theorem polyTime_certMask {n : α → Unary} {c : α → List Bool} (hn : PolyTime n)
    (hc : PolyTime c) : PolyTime fun a => certMask (n a) (c a) := by
  unfold certMask
  exact PolyTime.map (f := fun a v => (c a).getD v false) (hl := by fun_prop)
    (hf := by fun_prop)

@[fun_prop]
theorem polyTime_ltTop {r : α → ℚ} {o : α → Option ℚ} (hr : PolyTime r) (ho : PolyTime o) :
    PolyTime fun a => ltTop (r a) (o a) := by
  refine (PolyTime.optionCase (o := o) (f := fun _ => true)
    (g := fun a q => decide (r a < q)) ho (PolyTime.const' true) (by fun_prop)).congr
    fun a => ?_
  unfold ltTop
  cases o a <;> rfl

@[fun_prop]
theorem polyTime_compsAlg {f : α → Unary × List (List Bool) × List Bool} (hf : PolyTime f) :
    PolyTime fun a => compsAlg (f a) := compsAlg_polyTime.comp' hf

@[fun_prop]
theorem polyTime_tauAlg {f : α → Unary × List (List Bool)} (hf : PolyTime f) :
    PolyTime fun a => tauAlg (f a) := tauAlg_polyTime.comp' hf

@[fun_prop]
theorem polyTime_tauEdgeAlg {f : α → Unary × List (List Bool) × ℕ × ℕ} (hf : PolyTime f) :
    PolyTime fun a => tauEdgeAlg (f a) := tauEdgeAlg_polyTime.comp' hf

@[fun_prop]
theorem polyTime_chordalB {f : α → Unary × List (List Bool)} (hf : PolyTime f) :
    PolyTime fun a => chordalB (f a) := chordalB_polyTime.comp' hf

@[fun_prop]
theorem polyTime_unpair {f : α → List Bool} (hf : PolyTime f) :
    PolyTime fun a => unpair (f a) := unpair_polyTime.comp' hf

@[fun_prop]
theorem polyTime_decodeDel {f : α → List Bool} (hf : PolyTime f) :
    PolyTime fun a => decodeDel (f a) := decodeDel_polyTime.comp' hf

@[fun_prop]
theorem polyTime_decodeTriple {f : α → List Bool} (hf : PolyTime f) :
    PolyTime fun a => decodeTriple (f a) := decodeTriple_polyTime.comp' hf

theorem polyTime_subOk : PolyTime fun x : (List (List Bool) × List (List Bool)) × (ℕ × ℕ) =>
    subOk x.1 x.2 := by
  unfold subOk; fun_prop

@[fun_prop]
theorem polyTime_subB {n : α → Unary} {A T : α → List (List Bool)} (hn : PolyTime n)
    (hA : PolyTime A) (hT : PolyTime T) : PolyTime fun a => subB (n a) (A a) (T a) := by
  have h1 : PolyTime fun x : α × (ℕ × ℕ) => x.1 := by fun_prop
  have h2 : PolyTime fun x : α × (ℕ × ℕ) => x.2 := by fun_prop
  have hA' : PolyTime fun x : α × (ℕ × ℕ) => A x.1 := PolyTime.comp' (g := A) hA h1
  have hT' : PolyTime fun x : α × (ℕ × ℕ) => T x.1 := PolyTime.comp' (g := T) hT h1
  have hp : PolyTime fun x : α × (ℕ × ℕ) => subOk (A x.1, T x.1) x.2 :=
    PolyTime.comp' (f := fun x : α × (ℕ × ℕ) => ((A x.1, T x.1), x.2)) polyTime_subOk
      ((hA'.pair hT').pair h2)
  exact PolyTime.all (p := fun a => subOk (A a, T a)) (polyTime_pairs hn) hp

end poly

theorem cutB_polyTime : PolyTime cutB := by
  unfold cutB
  have hm : PolyTime fun x : (Unary × List (List Bool) × List (List Bool)) × List Bool =>
      ((certMask x.1.1 x.2).filter fun b => b).length :=
    (PolyTime.filter (p := fun _ b => b) (by fun_prop) (by fun_prop)).length
  fun_prop

theorem delV_polyTime : PolyTime delV := by
  have h : PolyTime delCheck := by
    unfold delCheck
    exact PolyTime.or (PolyTime.or (by fun_prop) (by fun_prop)) cutB_polyTime
  unfold delV
  exact h.comp' (by fun_prop)

theorem inCB_polyTime : PolyTime inCB := by
  unfold inCB
  have hp : PolyTime fun x : (Unary × List (List Bool) × List Bool × List (List Bool)) ×
      (ℕ × ℕ) => pairOk x.1 x.2 := by
    unfold pairOk; fun_prop
  exact PolyTime.and (by fun_prop) (PolyTime.all (by fun_prop) hp)

theorem triV_polyTime : PolyTime triV := by
  have h : PolyTime triCheck := by
    unfold triCheck
    exact PolyTime.or (inCB_polyTime.comp' (by fun_prop)).not
      (cutB_polyTime.comp' (by fun_prop))
  unfold triV
  exact h.comp' (by fun_prop)

/-! ## Correctness of the tests -/

variable {n : ℕ}

private theorem getD_map_finRange {β : Type} (f : Fin n → β) (d : β) (u : Fin n) :
    ((List.finRange n).map f).getD u d = f u := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simp)]
  simp

private theorem at2_map (f : Fin n → Fin n → Bool) (u v : Fin n) :
    at2 ((List.finRange n).map fun u => (List.finRange n).map (f u)) u v = f u v := by
  simp only [at2, getD_map_finRange]

open Classical in
private theorem at2_adj (G : SimpleGraph (Fin n)) (u v : Fin n) :
    at2 (adjTable G) u v = decide (G.Adj u v) :=
  at2_map (fun u v => decide (G.Adj u v)) u v

private theorem at2_pair (F : Finset (Sym2 (Fin n))) (u v : Fin n) :
    at2 (pairTable F) u v = decide (s(u, v) ∈ F) :=
  at2_map (fun u v => decide (s(u, v) ∈ F)) u v

private theorem mask_getD (K : Finset (Fin n)) (u : Fin n) :
    (mask K).getD u false = decide (u ∈ K) :=
  getD_map_finRange (fun v => decide (v ∈ K)) false u

private theorem all_pairs (q : ℕ × ℕ → Bool) :
    (pairs n).all q = true ↔ ∀ u v : Fin n, q (u, v) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h u v
    exact h _ (List.mem_flatMap.2 ⟨u, List.mem_range.2 u.2,
      List.mem_map.2 ⟨v, List.mem_range.2 v.2, rfl⟩⟩)
  · rintro h ⟨a, b⟩ hp
    obtain ⟨u, hu, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨v, hv, he⟩ := List.mem_map.1 hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact h ⟨u, List.mem_range.1 hu⟩ ⟨v, List.mem_range.1 hv⟩

open Classical in
private theorem delTab_eq (G : SimpleGraph (Fin n)) (F : Finset (Sym2 (Fin n))) :
    delTab (adjTable G) (pairTable F) = adjTable (del G F) := by
  unfold delTab adjTable pairTable
  rw [List.zipWith_map, List.zipWith_self]
  refine List.map_congr_left fun u _ => ?_
  rw [List.zipWith_map, List.zipWith_self]
  refine List.map_congr_left fun v _ => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_iff, del_adj]
  simp

private theorem subB_iff (G : SimpleGraph (Fin n)) (F : Finset (Sym2 (Fin n))) :
    subB (Unary.mk n) (adjTable G) (pairTable F) = true ↔
      (F : Set (Sym2 (Fin n))) ⊆ G.edgeSet := by
  unfold subB
  dsimp only
  rw [all_pairs]
  simp only [subOk, at2_adj, at2_pair, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq]
  constructor
  · intro h e
    induction e using Sym2.ind with
    | h u v => exact fun he => (h u v).resolve_left (not_not.2 (Finset.mem_coe.1 he))
  · intro h u v
    by_cases he : s(u, v) ∈ F
    · exact Or.inr (h (Finset.mem_coe.2 he))
    · exact Or.inl he

/-- The vertex set whose bits are the certificate. -/
private def cutSet (c : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun v => c.getD v false = true

private theorem certMask_eq (c : List Bool) :
    certMask (Unary.mk n) c = mask (cutSet (n := n) c) := by
  unfold certMask mask cutSet
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

private theorem cutSet_mask (S : Finset (Fin n)) : cutSet (mask S) = S := by
  ext v
  rw [cutSet, Finset.mem_filter, mask_getD]
  simp

private theorem length_filter_mask (S : Finset (Fin n)) :
    ((mask S).filter fun b => b).length = S.card := by
  unfold mask
  rw [List.filter_map, List.length_map]
  have hnd : ((List.finRange n).filter
      ((fun b => b) ∘ fun v => decide (v ∈ S))).Nodup := (List.nodup_finRange n).filter _
  have h : ((List.finRange n).filter ((fun b => b) ∘ fun v => decide (v ∈ S))).toFinset = S := by
    ext v; simp
  rw [← List.toFinset_card_of_nodup hnd, h]

private theorem ltTop_iff (r : ℚ) (o : Option ℚ) :
    ltTop r o = true ↔ (r : WithTop ℚ) < (o : WithTop ℚ) := by
  cases o with
  | none => exact iff_of_true rfl (WithTop.coe_lt_top r)
  | some q =>
    simp only [ltTop, decide_eq_true_eq]
    exact WithTop.coe_lt_coe.symm

private theorem cutB_iff {G : SimpleGraph (Fin n)} (hG : Chordal G) (F : Finset (Sym2 (Fin n)))
    (c : List Bool) :
    cutB ((Unary.mk n, adjTable G, pairTable F), c) = true ↔
      IsCut (del G F) (cutSet c) ∧
        ((((cutSet (n := n) c).card : ℚ) / (comps (del G F) (cutSet c) : ℚ) : ℚ) : WithTop ℚ) <
          tau G := by
  unfold cutB
  dsimp only
  rw [certMask_eq, delTab_eq, compsAlg_spec, length_filter_mask, Bool.and_eq_true,
    decide_eq_true_eq, ltTop_iff, tauAlg_spec hG]
  rfl

private theorem exists_of_inf_ne_top {ι : Type} (s : Finset ι) (f : ι → WithTop ℚ)
    (h : s.inf f ≠ ⊤) : ∃ i ∈ s, s.inf f = f i := by
  have hne : s.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 fun h0 => h (by rw [h0, Finset.inf_empty])
  exact Finset.exists_mem_eq_inf s hne f

open Classical in
/-- For chordal `G`, the toughness drops exactly when some certificate of length at most any
bound `m ≥ n` is a cut of `G - F` of ratio below `τ(G)`. -/
private theorem ne_iff_exists {G : SimpleGraph (Fin n)} (hG : Chordal G)
    (F : Finset (Sym2 (Fin n))) {m : ℕ} (hm : n ≤ m) :
    tau (del G F) ≠ tau G ↔
      ∃ c : List Bool, c.length ≤ m ∧ cutB ((Unary.mk n, adjTable G, pairTable F), c) = true := by
  constructor
  · intro h
    have hlt : tau (del G F) < tau G := lt_of_le_of_ne (tau_del_le G F) h
    have htop : tau (del G F) ≠ ⊤ := ne_top_of_lt hlt
    obtain ⟨S, hS, heq⟩ : ∃ S, IsCut (del G F) S ∧
        tau (del G F) = (((S.card : ℚ) / (comps (del G F) S : ℚ) : ℚ) : WithTop ℚ) := by
      unfold tau at htop ⊢
      obtain ⟨S, hS, heq⟩ := exists_of_inf_ne_top _ _ htop
      exact ⟨S, (Finset.mem_filter.1 hS).2, heq⟩
    refine ⟨mask S, by simpa [mask] using hm, ?_⟩
    rw [cutB_iff hG, cutSet_mask]
    exact ⟨hS, heq ▸ hlt⟩
  · rintro ⟨c, -, hc⟩
    rw [cutB_iff hG] at hc
    exact ne_of_lt (lt_of_le_of_lt (tau_le _ hc.1) hc.2)

private theorem pair_logic (a k l f e o t : Prop) [Decidable a] [Decidable k] [Decidable l]
    [Decidable f] [Decidable e] [Decidable o] [Decidable t] :
    ((!(decide k && decide l) || decide e || decide a) &&
      (decide k || decide l || !decide a) &&
      (!decide f || (decide a && decide k && decide l)) &&
      (!(decide a && decide k && decide l) || decide f) &&
      (!(decide o && decide f) || decide t)) = true ↔
    (k → l → ¬ e → a) ∧ (¬ k → ¬ l → ¬ a) ∧ (f ↔ a ∧ k ∧ l) ∧ (o → f → t) := by
  by_cases a <;> by_cases k <;> by_cases l <;> by_cases f <;> by_cases e <;>
    by_cases o <;> by_cases t <;> simp [*]

private theorem pairOk_iff (G : SimpleGraph (Fin n)) (K : Finset (Fin n))
    (F : Finset (Sym2 (Fin n))) (u v : Fin n) :
    pairOk (Unary.mk n, adjTable G, mask K, pairTable F) (u, v) = true ↔
      (u ∈ K → v ∈ K → u ≠ v → G.Adj u v) ∧ (u ∉ K → v ∉ K → ¬ G.Adj u v) ∧
        (s(u, v) ∈ F ↔ G.Adj u v ∧ u ∈ K ∧ v ∈ K) ∧
        (u < v → s(u, v) ∈ F → tauEdgeAlg (Unary.mk n, adjTable G, (u : ℕ), (v : ℕ)) = some 1) := by
  simp only [pairOk, at2_adj, at2_pair, mask_getD]
  rw [pair_logic]
  simp only [Fin.val_inj, Fin.val_fin_lt, ne_eq]

private theorem edge_iff {G : SimpleGraph (Fin n)} {K : Finset (Fin n)} (u v : Fin n) :
    (s(u, v) ∈ G.edgeSet ∧ ∀ w ∈ s(u, v), w ∈ K) ↔ G.Adj u v ∧ u ∈ K ∧ v ∈ K := by
  simp [Sym2.mem_iff]

private theorem inCB_iff (G : SimpleGraph (Fin n)) (K : Finset (Fin n))
    (F : Finset (Sym2 (Fin n))) :
    inCB (Unary.mk n, adjTable G, mask K, pairTable F) = true ↔ InC G K F := by
  unfold inCB
  dsimp only
  rw [Bool.and_eq_true, decide_eq_true_eq, all_pairs]
  simp only [pairOk_iff]
  constructor
  · rintro ⟨hτ, h⟩
    have hK : G.IsClique (K : Set (Fin n)) := fun u hu v hv huv => (h u v).1 hu hv huv
    have hI : ∀ u v : Fin n, u ∉ K → v ∉ K → ¬ G.Adj u v := fun u v => (h u v).2.1
    have hc := chordal_of_split hK hI
    have hF : ∀ u v, s(u, v) ∈ F ↔ G.Adj u v ∧ u ∈ K ∧ v ∈ K := fun u v => (h u v).2.2.1
    refine ⟨hK, hI, ?_, ?_, ?_⟩
    · intro e
      induction e using Sym2.ind with
      | h u v => rw [hF, edge_iff]
    · rw [← tauAlg_spec hc, hτ]
      rfl
    · intro e
      induction e using Sym2.ind with
      | h u v =>
        intro he
        have hadj := ((hF u v).1 he).1
        rcases lt_or_gt_of_ne (G.ne_of_adj hadj) with huv | huv
        · rw [← tauEdgeAlg_spec hc hadj, (h u v).2.2.2 huv he]
          rfl
        · have he' : s(v, u) ∈ F := by rwa [Sym2.eq_swap] at he
          rw [Sym2.eq_swap, ← tauEdgeAlg_spec hc hadj.symm, (h v u).2.2.2 huv he']
          rfl
  · intro hC
    have hc := chordal_of_split hC.clique hC.indep
    have hF : ∀ u v, s(u, v) ∈ F ↔ G.Adj u v ∧ u ∈ K ∧ v ∈ K := fun u v => by
      rw [hC.all_clique_edges, edge_iff]
    refine ⟨?_, fun u v => ⟨fun hu hv huv => hC.clique hu hv huv, hC.indep u v, hF u v,
      fun _ he => ?_⟩⟩
    · have h1 := tauAlg_spec hc
      rw [hC.tau_one] at h1
      exact h1
    · have h1 := tauEdgeAlg_spec hc ((hF u v).1 he).1
      rw [hC.single _ he] at h1
      exact h1

private theorem n_le_encDel (x : Deletion) : x.n ≤ (encDel x).length := by
  simp [encDel, encGraph]

private theorem n_le_encTriple (x : Triple) : x.n ≤ (encTriple x).length := by
  simp [encTriple, encGraph]

private theorem triV_eq (x : Triple) (c : List Bool) :
    triV (pairCode (encTriple x) c) =
      (!inCB (Unary.mk x.n, adjTable x.graph, mask x.K, pairTable x.F) ||
        cutB ((Unary.mk x.n, adjTable x.graph, pairTable x.F), c)) := by
  simp only [triV, triCheck, unpair_pairCode, decodeTriple_enc]

end Verifier

open Verifier

theorem preserve_inCoNP_of : InCoNP encDel Preserve := by
  refine inNP_of_word delV_polyTime Polynomial.X fun x => ?_
  have hV : ∀ c, delV (pairCode (encDel x) c) =
      delCheck ((Unary.mk x.n, adjTable x.graph, pairTable x.F), c) := fun c => by
    simp only [delV, unpair_pairCode, decodeDel_enc]
  simp only [hV, Polynomial.eval_X, Preserve]
  by_cases hc : Chordal x.graph
  · have hcb : chordalB (Unary.mk x.n, adjTable x.graph) = true := (chordalB_iff _).2 hc
    by_cases hs : (x.F : Set (Sym2 (Fin x.n))) ⊆ x.graph.edgeSet
    · have hsb := (subB_iff x.graph x.F).2 hs
      have hD : ∀ c, delCheck ((Unary.mk x.n, adjTable x.graph, pairTable x.F), c) =
          cutB ((Unary.mk x.n, adjTable x.graph, pairTable x.F), c) := fun c => by
        simp only [delCheck, hcb, hsb, Bool.not_true, Bool.false_or]
      simp only [hD, hc, hs, true_and]
      exact ne_iff_exists hc x.F (n_le_encDel x)
    · have hsb : subB (Unary.mk x.n) (adjTable x.graph) (pairTable x.F) = false :=
        Bool.eq_false_iff.2 fun h => hs ((subB_iff x.graph x.F).1 h)
      refine iff_of_true (fun h => hs h.2.1) ⟨[], by simp, ?_⟩
      simp [delCheck, hsb]
  · have hcb : chordalB (Unary.mk x.n, adjTable x.graph) = false :=
      Bool.eq_false_iff.2 fun h => hc ((chordalB_iff _).1 h)
    refine iff_of_true (fun h => hc h.1) ⟨[], by simp, ?_⟩
    simp [delCheck, hcb]

theorem inC_polyTime_of : PolyTimeDecidable encTriple fun x => InC x.graph x.K x.F := by
  refine polyTimeDecidable_of_word (D := fun w => inCB (decodeTriple w))
    (inCB_polyTime.comp' decodeTriple_polyTime) fun x => ?_
  simp only [decodeTriple_enc]
  exact (inCB_iff x.graph x.K x.F).symm

theorem preserveC_inCoNP :
    InCoNP encTriple fun x => InC x.graph x.K x.F ∧ tau (del x.graph x.F) = tau x.graph := by
  refine inNP_of_word triV_polyTime Polynomial.X fun x => ?_
  simp only [triV_eq, Polynomial.eval_X]
  by_cases hI : InC x.graph x.K x.F
  · have hb := (inCB_iff x.graph x.K x.F).2 hI
    simp only [hb, hI, true_and, Bool.not_true, Bool.false_or]
    exact ne_iff_exists (chordal_of_split hI.clique hI.indep) x.F (n_le_encTriple x)
  · have hb : inCB (Unary.mk x.n, adjTable x.graph, mask x.K, pairTable x.F) = false :=
      Bool.eq_false_iff.2 fun h => hI ((inCB_iff x.graph x.K x.F).1 h)
    refine iff_of_true (fun h => hI h.1) ⟨[], by simp, ?_⟩
    simp [hb]

theorem preserveCP_inCoNP : InCoNP encC fun x => tau (del x.1.graph x.1.F) = tau x.1.graph := by
  refine inNP_of_word triV_polyTime Polynomial.X fun x => ?_
  have hI := x.2
  have hb := (inCB_iff x.1.graph x.1.K x.1.F).2 hI
  simp only [encC, triV_eq, Polynomial.eval_X, hb, Bool.not_true, Bool.false_or]
  exact ne_iff_exists (chordal_of_split hI.clique hI.indep) x.1.F (n_le_encTriple x.1)

end ChordalToughnessUnderEdgeDeletions
