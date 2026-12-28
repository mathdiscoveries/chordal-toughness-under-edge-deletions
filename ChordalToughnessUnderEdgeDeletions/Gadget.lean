/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChordalToughnessUnderEdgeDeletions.Main
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Tactic.LinearCombination

/-! # The graphs of the reduction

`G(B)` is a bipartite graph `B` with all edges inside the side `X` added. For a connected
6-regular bipartite `B` the triple `(G(B), X, E(X))` lies in the class `C`, and deleting `E(X)`
gives back `B`. Split graphs are chordal. The fixed graphs `B₀` (74 vertices, not 1-tough) and
`K_{6,6}` (1-tough) handle the inputs outside the main case. -/
@[expose] public section
namespace ChordalToughnessUnderEdgeDeletions

variable {n : ℕ}

/-- `G(B)`: the edges of `B` and all pairs of distinct vertices of `X`. -/
def gadget (B : SimpleGraph (Fin n)) (X : Finset (Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => B.Adj u v ∨ (u ∈ X ∧ v ∈ X)

/-- `E(X)`: the pairs of distinct vertices of `X`. -/
def cliqueEdges (X : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter fun e => ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ X

/-- `X` is one side of a proper 2-colouring of `B`. -/
def IsSide (B : SimpleGraph (Fin n)) (X : Finset (Fin n)) : Prop :=
  ∀ u v, B.Adj u v → (u ∈ X ↔ v ∉ X)

/-! ## Counting components -/

private theorem radj {H : SimpleGraph (Fin n)} {S : Finset (Fin n)} {u v : Fin n}
    (hu : u ∉ S) (hv : v ∉ S) (h : H.Adj u v) :
    (H.induce {v | v ∉ S}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  SimpleGraph.Adj.reachable (show (H.induce {v | v ∉ S}).Adj ⟨u, hu⟩ ⟨v, hv⟩ from h)

/-- If every vertex outside `S` is reached from a vertex of `T`, there are at most `|T|`
components. -/
private theorem comps_le_reps (H : SimpleGraph (Fin n)) (S T : Finset (Fin n))
    (h : ∀ v (hv : v ∉ S), ∃ t ∈ T, ∃ ht : t ∉ S,
      (H.induce {v | v ∉ S}).Reachable ⟨t, ht⟩ ⟨v, hv⟩) : comps H S ≤ T.card := by
  have hf : ∀ c : (H.induce {v | v ∉ S}).ConnectedComponent, ∃ t : T, ∃ ht : (t : Fin n) ∉ S,
      (H.induce {v | v ∉ S}).connectedComponentMk ⟨t, ht⟩ = c := by
    intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h v =>
      obtain ⟨t, htT, ht, hr⟩ := h v.1 v.2
      exact ⟨⟨t, htT⟩, ht, SimpleGraph.ConnectedComponent.sound hr⟩
  choose f hf using hf
  have hinj : Function.Injective f := by
    intro c d hcd
    obtain ⟨h1, e1⟩ := hf c
    obtain ⟨h2, e2⟩ := hf d
    have e : (⟨(f c : Fin n), h1⟩ : ({v | v ∉ S} : Set (Fin n))) = ⟨f d, h2⟩ :=
      Subtype.ext (congrArg (fun t : T => (t : Fin n)) hcd)
    exact e1.symm.trans ((congrArg _ e).trans e2)
  have h1 := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_eq_fintype_card (α := T), Fintype.card_coe] at h1
  exact h1

/-- If a labelling is constant along the edges outside `S`, then vertices outside `S` with distinct
labels lie in distinct components of `H - S`, so `k` such vertices give at least `k` components. -/
private theorem le_comps (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) (col : Fin n → ℕ)
    (hcol : ∀ a b, a ∉ S → b ∉ S → H.Adj a b → col a = col b) (k : ℕ) (g : Fin k → Fin n)
    (hg : ∀ i, g i ∉ S) (hinj : ∀ i j, col (g i) = col (g j) → i = j) : k ≤ comps H S := by
  have hr : ∀ a b : ({v | v ∉ S} : Set (Fin n)),
      (H.induce {v | v ∉ S}).Reachable a b → col a = col b := by
    intro a b h
    have h' := (SimpleGraph.reachable_iff_reflTransGen a b).1 h
    induction h' with
    | refl => rfl
    | @tail b c hab hbc ih =>
      exact (ih ((SimpleGraph.reachable_iff_reflTransGen a b).2 hab)).trans
        (hcol b.1 c.1 b.2 c.2 hbc)
  have hi : Function.Injective fun i =>
      (H.induce {v | v ∉ S}).connectedComponentMk ⟨g i, hg i⟩ := fun i j hij =>
    hinj i j (hr _ _ (SimpleGraph.ConnectedComponent.exact hij))
  have h1 := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin] at h1
  exact h1

/-- A property that holds at one vertex of a connected graph and passes along its edges holds
everywhere. -/
private theorem closed_all {B : SimpleGraph (Fin n)} (hc : B.Connected) (P : Fin n → Prop)
    (hP : ∀ u v, B.Adj u v → P u → P v) {a : Fin n} (ha : P a) (b : Fin n) : P b := by
  have hr := (SimpleGraph.reachable_iff_reflTransGen a b).1 (hc.preconnected a b)
  induction hr with
  | refl => exact ha
  | tail _ hbc ih => exact hP _ _ hbc ih

open Classical in
private theorem one_le_tau {H : SimpleGraph (Fin n)}
    (h : ∀ S, IsCut H S → comps H S ≤ S.card) : 1 ≤ tau H := by
  unfold tau
  refine Finset.le_inf fun S hS => ?_
  have hS' := (Finset.mem_filter.1 hS).2
  have hp : (0 : ℚ) < comps H S := by exact_mod_cast comps_pos_of_isCut hS'
  rw [← WithTop.coe_one, WithTop.coe_le_coe, le_div_iff₀ hp, one_mul]
  exact_mod_cast h S hS'

/-! ## Split graphs -/

open Fin.CommRing in
/-- Split graphs are chordal. -/
theorem chordal_of_split {G : SimpleGraph (Fin n)} {K : Finset (Fin n)}
    (hK : G.IsClique (K : Set (Fin n))) (hI : ∀ u v : Fin n, u ∉ K → v ∉ K → ¬ G.Adj u v) :
    Chordal G := by
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 + 2 := ⟨m - 4, by omega⟩
  refine ⟨fun f => ?_⟩
  have hadj : ∀ a b : Fin (k + 2 + 2), G.Adj (f a) (f b) ↔
      (SimpleGraph.cycleGraph (k + 2 + 2)).Adj a b := fun a b => f.map_rel_iff
  have h2 : (2 : Fin (k + 2 + 2)) ≠ 0 := by
    intro h
    have h' : 2 % (k + 2 + 2) = 0 := congrArg Fin.val h
    rw [Nat.mod_eq_of_lt (by omega)] at h'
    omega
  have h3 : (3 : Fin (k + 2 + 2)) ≠ 0 := by
    intro h
    have h' : 3 % (k + 2 + 2) = 0 := congrArg Fin.val h
    rw [Nat.mod_eq_of_lt (by omega)] at h'
    omega
  have h1 : (1 : Fin (k + 2 + 2)) ≠ 0 := by
    intro h
    have h' : 1 % (k + 2 + 2) = 0 := congrArg Fin.val h
    rw [Nat.mod_eq_of_lt (by omega)] at h'
    omega
  have one_in : ∀ a, f a ∉ K → f (a + 1) ∈ K := by
    intro a ha
    by_contra hb
    exact hI _ _ ha hb ((hadj a (a + 1)).2
      (SimpleGraph.cycleGraph_adj.2 (Or.inr (add_sub_cancel_left a 1))))
  have not_both : ∀ a, f a ∈ K → f (a + 2) ∉ K := by
    intro a ha hb
    have hne : f a ≠ f (a + 2) := fun h =>
      h2 (by linear_combination (f.injective h).symm)
    rcases SimpleGraph.cycleGraph_adj.1 ((hadj a (a + 2)).1 (hK ha hb hne)) with hc | hc
    · exact h3 (by linear_combination -hc)
    · exact h1 (by linear_combination hc)
  obtain ⟨i, hi⟩ : ∃ i, f i ∈ K := by
    by_cases h : f 0 ∈ K
    · exact ⟨0, h⟩
    · exact ⟨_, one_in 0 h⟩
  have hi2 := not_both i hi
  have hi1 : f (i + 1) ∈ K := by
    by_contra h
    have h' := one_in _ h
    rw [show i + 1 + 1 = i + 2 by ring] at h'
    exact hi2 h'
  have hi3 := one_in _ hi2
  rw [show i + 2 + 1 = i + 1 + 2 by ring] at hi3
  exact not_both _ hi1 hi3

/-! ## The graph `G(B)` -/

private theorem gadget_adj {B : SimpleGraph (Fin n)} {X : Finset (Fin n)} {u v : Fin n} :
    (gadget B X).Adj u v ↔ B.Adj u v ∨ (u ≠ v ∧ u ∈ X ∧ v ∈ X) := by
  unfold gadget
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨huv, (h | ⟨hu, hv⟩) | (h | ⟨hv, hu⟩)⟩
    · exact Or.inl h
    · exact Or.inr ⟨huv, hu, hv⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨huv, hu, hv⟩
  · rintro (h | ⟨huv, hu, hv⟩)
    · exact ⟨h.ne, Or.inl (Or.inl h)⟩
    · exact ⟨huv, Or.inl (Or.inr ⟨hu, hv⟩)⟩

private theorem mem_cliqueEdges {X : Finset (Fin n)} {u v : Fin n} :
    s(u, v) ∈ cliqueEdges X ↔ u ≠ v ∧ u ∈ X ∧ v ∈ X := by
  simp [cliqueEdges]

/-- Deleting `E(X)` from `G(B)` gives `B`. -/
theorem del_gadget {B : SimpleGraph (Fin n)} {X : Finset (Fin n)} (hX : IsSide B X) :
    del (gadget B X) (cliqueEdges X) = B := by
  ext u v
  rw [del_adj, gadget_adj, mem_cliqueEdges]
  constructor
  · rintro ⟨h | h, hn⟩
    · exact h
    · exact absurd h hn
  · exact fun h => ⟨Or.inl h, fun hm => (hX u v h).1 hm.2.1 hm.2.2⟩

private theorem side_indep {B : SimpleGraph (Fin n)} {X : Finset (Fin n)} (hX : IsSide B X) :
    ∀ u v, u ∉ X → v ∉ X → ¬ B.Adj u v := fun u v hu hv h => hu ((hX u v h).2 hv)

private theorem gadget_indep {B : SimpleGraph (Fin n)} {X : Finset (Fin n)}
    (hX : IsSide B X) : ∀ u v, u ∉ X → v ∉ X → ¬ (gadget B X).Adj u v := by
  intro u v hu hv h
  rcases gadget_adj.1 h with h | ⟨-, h, -⟩
  · exact side_indep hX u v hu hv h
  · exact hu h

/-! ## Counting edges -/

private theorem nbr_card {B : SimpleGraph (Fin n)} (hreg : ∀ v, (B.neighborSet v).ncard = 6)
    (v : Fin n) {N : Finset (Fin n)} (hN : ∀ w, w ∈ N ↔ B.Adj v w) : N.card = 6 := by
  rw [← hreg v, ← Set.ncard_coe_finset]
  congr 1
  ext w
  exact hN w

private theorem side_card {B : SimpleGraph (Fin n)} {X : Finset (Fin n)}
    (hreg : ∀ v, (B.neighborSet v).ncard = 6) (hX : IsSide B X) : X.card = Xᶜ.card := by
  classical
  have h := Finset.card_mul_eq_card_mul B.Adj (s := X) (t := Xᶜ) (m := 6) (n := 6)
    (fun a ha => nbr_card hreg a fun w => by
      rw [Finset.mem_bipartiteAbove, Finset.mem_compl]
      exact ⟨fun h => h.2, fun h => ⟨(hX a w h).1 ha, h⟩⟩)
    (fun b hb => nbr_card hreg b fun w => by
      rw [Finset.mem_bipartiteBelow]
      rw [Finset.mem_compl] at hb
      exact ⟨fun h => h.2.symm,
        fun h => ⟨by_contra fun hw => hb ((hX b w h).2 hw), h.symm⟩⟩)
  omega

private theorem side_big {B : SimpleGraph (Fin n)} {X : Finset (Fin n)}
    (hreg : ∀ v, (B.neighborSet v).ncard = 6) (hX : IsSide B X) (v : Fin n) :
    6 ≤ X.card := by
  classical
  have hc := side_card hreg hX
  have hN := nbr_card hreg v (N := Finset.univ.filter (B.Adj v)) fun w => by simp
  by_cases hv : v ∈ X
  · have h : Finset.univ.filter (B.Adj v) ⊆ Xᶜ := fun w hw =>
      Finset.mem_compl.2 ((hX v w (Finset.mem_filter.1 hw).2).1 hv)
    have := Finset.card_le_card h
    omega
  · have h : Finset.univ.filter (B.Adj v) ⊆ X := fun w hw =>
      by_contra fun hw' => hv ((hX v w (Finset.mem_filter.1 hw).2).2 hw')
    have := Finset.card_le_card h
    omega

/-- Deleting the side `X` leaves `|X|` isolated vertices. -/
private theorem side_comps {B : SimpleGraph (Fin n)} {X : Finset (Fin n)}
    (hreg : ∀ v, (B.neighborSet v).ncard = 6) (hX : IsSide B X) {H : SimpleGraph (Fin n)}
    (hY : ∀ u v, u ∉ X → v ∉ X → ¬ H.Adj u v) : comps H X = X.card := by
  have h1 := comps_add_card_eq H X hY
  have h2 := side_card hreg hX
  have h3 := Finset.card_add_card_compl X
  rw [Fintype.card_fin] at h3
  omega

/-- Let `B` be connected, 6-regular and bipartite with side `X`, let `S` miss a vertex of `X`, and
let `I` be the set of the vertices outside `X` and `S` whose neighbours all lie in `S`. If `I` is
nonempty, it has fewer vertices than `X ∩ S`. -/
private theorem count_lt {B : SimpleGraph (Fin n)} {X : Finset (Fin n)}
    (hreg : ∀ v, (B.neighborSet v).ncard = 6) (hX : IsSide B X) (hc : B.Connected)
    {S I : Finset (Fin n)} {r : Fin n} (hrX : r ∈ X) (hrS : r ∉ S)
    (hmem : ∀ y, y ∈ I ↔ y ∉ X ∧ y ∉ S ∧ ∀ w, B.Adj y w → w ∈ S) (hI : I.Nonempty) :
    I.card < (X ∩ S).card := by
  classical
  have hsum := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow B.Adj
    (s := I) (t := X ∩ S)
  have hl : ∀ a ∈ I, ((X ∩ S).bipartiteAbove B.Adj a).card = 6 := by
    intro a ha
    obtain ⟨haX, -, haS⟩ := (hmem a).1 ha
    refine nbr_card hreg a fun w => ?_
    rw [Finset.mem_bipartiteAbove, Finset.mem_inter]
    exact ⟨fun h => h.2,
      fun h => ⟨⟨by_contra fun hw => haX ((hX a w h).2 hw), haS w h⟩, h⟩⟩
  have hsub : ∀ b, I.bipartiteBelow B.Adj b ⊆ Finset.univ.filter (B.Adj b) := fun b w hw =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, ((Finset.mem_bipartiteBelow _).1 hw).2.symm⟩
  have hN : ∀ b, (Finset.univ.filter (B.Adj b)).card = 6 := fun b =>
    nbr_card hreg b fun w => by simp
  have hr : ∀ b ∈ X ∩ S, (I.bipartiteBelow B.Adj b).card ≤ 6 := fun b _ =>
    (Finset.card_le_card (hsub b)).trans (hN b).le
  have hlt : ∃ b ∈ X ∩ S, (I.bipartiteBelow B.Adj b).card < 6 := by
    by_contra hno
    have hP : ∀ u v, B.Adj u v → (u ∈ X ∩ S ∨ u ∈ I) → (v ∈ X ∩ S ∨ v ∈ I) := by
      rintro u v huv (hu | hu)
      · right
        by_contra hv
        refine hno ⟨u, hu, ?_⟩
        rw [← hN u]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub u, fun h => hv ?_⟩)
        have : v ∈ I.bipartiteBelow B.Adj u := by
          rw [h]
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, huv⟩
        exact ((Finset.mem_bipartiteBelow _).1 this).1
      · obtain ⟨huX, -, huS⟩ := (hmem u).1 hu
        exact Or.inl (Finset.mem_inter.2
          ⟨by_contra fun hv => huX ((hX u v huv).2 hv), huS v huv⟩)
    obtain ⟨i, hi⟩ := hI
    rcases closed_all hc _ hP (Or.inr hi) r with h | h
    · exact hrS (Finset.mem_inter.1 h).2
    · exact ((hmem r).1 h).1 hrX
  have h1 := Finset.sum_congr rfl hl
  have h2 := Finset.sum_lt_sum hr hlt
  rw [Finset.sum_const, smul_eq_mul] at h1 h2
  omega

/-! ## Lemmas E1 and E2 -/

/-- Let `H` contain the edges of `B`, with `Y` independent and with `X` outside `S` dominated
by one of its vertices. Then the cut `S` leaves at most `|S|` components. -/
private theorem core {B : SimpleGraph (Fin n)} {X : Finset (Fin n)}
    (hreg : ∀ v, (B.neighborSet v).ncard = 6) (hX : IsSide B X) (hc : B.Connected)
    {H : SimpleGraph (Fin n)} (hB : ∀ u v, B.Adj u v → H.Adj u v)
    (hY : ∀ u v, u ∉ X → v ∉ X → ¬ H.Adj u v) (S : Finset (Fin n)) (hS : IsCut H S)
    (hub : ∀ r ∈ X, r ∉ S → ∃ z ∈ X, z ∉ S ∧ ∀ v ∈ X, v ∉ S → v = z ∨ H.Adj z v) :
    comps H S ≤ S.card := by
  classical
  by_cases hR : ∃ r ∈ X, r ∉ S
  · obtain ⟨r, hrX, hrS⟩ := hR
    obtain ⟨z, hzX, hzS, hz⟩ := hub r hrX hrS
    obtain ⟨I, hI⟩ : ∃ I : Finset (Fin n),
        ∀ y, y ∈ I ↔ y ∉ X ∧ y ∉ S ∧ ∀ w, B.Adj y w → w ∈ S :=
      ⟨Finset.univ.filter fun y => y ∉ X ∧ y ∉ S ∧ ∀ w, B.Adj y w → w ∈ S,
        fun y => by simp⟩
    have hcomp : comps H S ≤ (insert z I).card := by
      refine comps_le_reps H S _ fun v hv => ?_
      by_cases hvX : v ∈ X
      · rcases hz v hvX hv with h | h
        · exact ⟨v, by rw [h]; exact Finset.mem_insert_self _ _, hv,
            SimpleGraph.Reachable.refl _⟩
        · exact ⟨z, Finset.mem_insert_self _ _, hzS, radj hzS hv h⟩
      · by_cases hvI : v ∈ I
        · exact ⟨v, Finset.mem_insert_of_mem hvI, hv, SimpleGraph.Reachable.refl _⟩
        · obtain ⟨w, hvw, hwS⟩ : ∃ w, B.Adj v w ∧ w ∉ S := by
            by_contra hno
            exact hvI ((hI v).2 ⟨hvX, hv, fun w hw => by_contra fun h => hno ⟨w, hw, h⟩⟩)
          have hwX : w ∈ X := by_contra fun hw => hvX ((hX v w hvw).2 hw)
          have hwv := hB _ _ hvw.symm
          refine ⟨z, Finset.mem_insert_self _ _, hzS, ?_⟩
          rcases hz w hwX hwS with h | h
          · exact radj hzS hv (h ▸ hwv)
          · exact (radj hzS hwS h).trans (radj hwS hv hwv)
    have h1 := Finset.card_insert_le z I
    unfold IsCut at hS
    have hlt := count_lt hreg hX hc hrX hrS hI (Finset.card_pos.1 (by omega))
    have h2 : (X ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
    omega
  · have hXS : X ⊆ S := fun v hv => by_contra fun h => hR ⟨v, hv, h⟩
    have h1 := comps_add_card_eq H S fun u v hu hv =>
      hY u v (fun h => hu (hXS h)) (fun h => hv (hXS h))
    have h2 := side_card hreg hX
    have h3 := Finset.card_add_card_compl X
    rw [Fintype.card_fin] at h3
    have h4 := Finset.card_le_card hXS
    omega

/-- The case of Lemma E2 in which only the two ends of the deleted edge survive in `X`. -/
private theorem two_left {B : SimpleGraph (Fin n)} {X : Finset (Fin n)}
    (hreg : ∀ v, (B.neighborSet v).ncard = 6) (hX : IsSide B X)
    {H : SimpleGraph (Fin n)} (hB : ∀ u v, B.Adj u v → H.Adj u v) (S : Finset (Fin n))
    {x y : Fin n} (hx : x ∈ X) (hxS : x ∉ S) (hyS : y ∉ S)
    (hall : ∀ v ∈ X, v ∉ S → v = x ∨ v = y) : comps H S ≤ S.card := by
  classical
  obtain ⟨I, hI⟩ : ∃ I : Finset (Fin n),
      ∀ v, v ∈ I ↔ v ∉ X ∧ ¬ B.Adj x v ∧ ¬ B.Adj y v :=
    ⟨Finset.univ.filter fun v => v ∉ X ∧ ¬ B.Adj x v ∧ ¬ B.Adj y v, fun v => by simp⟩
  have hcomp : comps H S ≤ (insert x (insert y I)).card := by
    refine comps_le_reps H S _ fun v hv => ?_
    by_cases hvX : v ∈ X
    · refine ⟨v, ?_, hv, SimpleGraph.Reachable.refl _⟩
      rcases hall v hvX hv with h | h <;> simp [h]
    · by_cases h1 : B.Adj x v
      · exact ⟨x, by simp, hxS, radj hxS hv (hB _ _ h1)⟩
      · by_cases h2 : B.Adj y v
        · exact ⟨y, by simp, hyS, radj hyS hv (hB _ _ h2)⟩
        · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            ((hI v).2 ⟨hvX, h1, h2⟩)), hv, SimpleGraph.Reachable.refl _⟩
  have hN := nbr_card hreg x (N := Finset.univ.filter (B.Adj x)) fun w => by simp
  have hdisj : Disjoint I (Finset.univ.filter (B.Adj x)) := Finset.disjoint_left.2
    fun v hv hv' => ((hI v).1 hv).2.1 (Finset.mem_filter.1 hv').2
  have hsub : I ∪ Finset.univ.filter (B.Adj x) ⊆ Xᶜ := by
    intro v hv
    rw [Finset.mem_compl]
    rcases Finset.mem_union.1 hv with hv | hv
    · exact ((hI v).1 hv).1
    · exact (hX x v (Finset.mem_filter.1 hv).2).1 hx
  have h0 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hN] at h0
  have hXS : X ⊆ insert x (insert y S) := fun v hv => by
    by_cases hvS : v ∈ S
    · simp [hvS]
    · rcases hall v hv hvS with h | h <;> simp [h]
  have h1 := Finset.card_le_card hXS
  have h2 := Finset.card_insert_le x (insert y S)
  have h3 := Finset.card_insert_le y S
  have h4 := Finset.card_insert_le x (insert y I)
  have h5 := Finset.card_insert_le y I
  have h6 := side_card hreg hX
  omega

/-- For a connected 6-regular bipartite graph with side `X`, the triple `(G(B), X, E(X))` is
in `C`. -/
theorem gadget_inC {B : SimpleGraph (Fin n)} {X : Finset (Fin n)}
    (hreg : ∀ v, (B.neighborSet v).ncard = 6) (hX : IsSide B X) (hc : B.Connected) :
    InC (gadget B X) X (cliqueEdges X) := by
  have h6 := side_big hreg hX hc.nonempty.some
  have hGB : ∀ u v, B.Adj u v → (gadget B X).Adj u v := fun u v h => gadget_adj.2 (Or.inl h)
  have hGY := gadget_indep hX
  refine ⟨fun u hu v hv huv => gadget_adj.2 (Or.inr ⟨huv, hu, hv⟩), hGY, ?_, ?_, ?_⟩
  · intro e
    induction e using Sym2.ind with
    | h u v =>
      rw [mem_cliqueEdges, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨huv, hu, hv⟩
        refine ⟨gadget_adj.2 (Or.inr ⟨huv, hu, hv⟩), fun w hw => ?_⟩
        rcases Sym2.mem_iff.1 hw with h | h
        · exact h ▸ hu
        · exact h ▸ hv
      · rintro ⟨h, hw⟩
        exact ⟨h.ne, hw u (Sym2.mem_mk_left u v), hw v (Sym2.mem_mk_right u v)⟩
  · have hcX := side_comps hreg hX hGY
    refine tau_eq_one _ (T := X) (by unfold IsCut; omega) hcX fun S hS =>
      core hreg hX hc hGB hGY S hS fun r hrX hrS => ⟨r, hrX, hrS, fun v hv _ => ?_⟩
    exact (eq_or_ne v r).imp id fun h => gadget_adj.2 (Or.inr ⟨h.symm, hrX, hv⟩)
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨-, hx, hy⟩ := mem_cliqueEdges.1 he
      have hHB : ∀ u v, B.Adj u v → (del (gadget B X) {s(x, y)}).Adj u v := by
        intro u v h
        refine (del_adj _ _ _ _).2 ⟨hGB u v h, fun hm => ?_⟩
        rcases Sym2.eq_iff.1 (Finset.mem_singleton.1 hm) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (hX u v h).1 (h1 ▸ hx) (h2 ▸ hy)
        · exact (hX u v h).1 (h1 ▸ hy) (h2 ▸ hx)
      have hHY : ∀ u v, u ∉ X → v ∉ X → ¬ (del (gadget B X) {s(x, y)}).Adj u v :=
        fun u v hu hv h => hGY u v hu hv ((del_adj _ _ _ _).1 h).1
      have hcX := side_comps hreg hX hHY
      refine tau_eq_one _ (T := X) (by unfold IsCut; omega) hcX fun S hS => ?_
      by_cases hxy : x ∉ S ∧ y ∉ S ∧ ∀ v ∈ X, v ∉ S → v = x ∨ v = y
      · exact two_left hreg hX hHB S hx hxy.1 hxy.2.1 hxy.2.2
      refine core hreg hX hc hHB hHY S hS fun r hrX hrS => ?_
      by_cases hz : ∃ z ∈ X, z ∉ S ∧ z ≠ x ∧ z ≠ y
      · obtain ⟨z, hzX, hzS, hzx, hzy⟩ := hz
        refine ⟨z, hzX, hzS, fun v hv _ => (eq_or_ne v z).imp id fun h => ?_⟩
        refine (del_adj _ _ _ _).2 ⟨gadget_adj.2 (Or.inr ⟨h.symm, hzX, hv⟩), fun hm => ?_⟩
        rcases Sym2.eq_iff.1 (Finset.mem_singleton.1 hm) with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hzx h1
        · exact hzy h1
      · have hz' : ∀ v ∈ X, v ∉ S → v = x ∨ v = y := fun v hv hvS =>
          or_iff_not_imp_left.2 fun h => by_contra fun h' => hz ⟨v, hv, hvS, h, h'⟩
        refine ⟨r, hrX, hrS, fun v hv hvS => Or.inl (by_contra fun hvr => hxy ?_)⟩
        rcases hz' r hrX hrS with h | h <;> rcases hz' v hv hvS with h' | h'
        · exact absurd (h'.trans h.symm) hvr
        · exact ⟨h ▸ hrS, h' ▸ hvS, hz'⟩
        · exact ⟨h' ▸ hvS, h ▸ hrS, hz'⟩
        · exact absurd (h'.trans h.symm) hvr

/-! ## Toughness of `B` -/

/-- A nonempty 6-regular bipartite graph with side `X` has toughness at most `1`. -/
theorem tau_le_one {B : SimpleGraph (Fin n)} {X : Finset (Fin n)}
    (hreg : ∀ v, (B.neighborSet v).ncard = 6) (hX : IsSide B X) (hn : 0 < n) :
    tau B ≤ 1 := by
  have h1 := side_comps hreg hX (side_indep hX)
  have h6 := side_big hreg hX ⟨0, hn⟩
  have hcut : IsCut B X := by
    unfold IsCut
    omega
  have h2 : (X.card : ℚ) / (comps B X : ℚ) = 1 := by
    rw [h1]
    exact div_self (Nat.cast_ne_zero.2 (by omega))
  have h3 := tau_le B hcut
  rw [h2, WithTop.coe_one] at h3
  exact h3

/-- A graph with at least one vertex that is not connected has toughness below `1`: the empty set
is a cut. -/
theorem tau_lt_one_of_not_connected {B : SimpleGraph (Fin n)} (hn : 0 < n)
    (hc : ¬ B.Connected) : tau B < 1 := by
  classical
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨a, b, hab⟩ : ∃ a b, ¬ B.Reachable a b := by
    by_contra h
    exact hc ⟨fun a b => by_contra fun h' => h ⟨a, b, h'⟩⟩
  have hcut : IsCut B ∅ := by
    refine le_comps B ∅ (fun v => if B.Reachable a v then 0 else 1) ?_ 2
      (fun i => if i = 0 then a else b) (fun _ => Finset.notMem_empty _) ?_
    · intro u v _ _ huv
      have h : B.Reachable a u ↔ B.Reachable a v :=
        ⟨fun h => h.trans huv.reachable, fun h => h.trans huv.symm.reachable⟩
      simp only [h]
    · simp [Fin.forall_fin_two, hab]
  have h := tau_le B hcut
  rw [Finset.card_empty, Nat.cast_zero, zero_div] at h
  refine lt_of_le_of_lt h ?_
  rw [← WithTop.coe_one, WithTop.coe_lt_coe]
  exact zero_lt_one

/-- The graph with no vertices has no cut. -/
theorem tau_fin_zero (B : SimpleGraph (Fin 0)) : tau B = ⊤ := by
  refine tau_eq_top B fun S hS => ?_
  have := comps_add_card_le B S
  unfold IsCut at hS
  omega

/-! ## The two fixed graphs -/

/-- The edges of `B₀` on vertex numbers, from the side of `u` to the side of `w`. In copy `c`
the vertex `p_j` is `12 c + j` and `q_j` is `12 c + 6 + j`; `u` is `72` and `w` is `73`. -/
def Gadget.rel (a b : ℕ) : Bool :=
  (decide (a < 72) && decide (b < 72) && a / 12 == b / 12 && decide (a % 12 < 6) &&
    decide (6 ≤ b % 12) && !(a % 12 == 0 && b % 12 == 6)) ||
  (a == 72 && decide (b < 72) && b % 12 == 6) ||
  (decide (a < 72) && a % 12 == 0 && b == 73)

/-- `B₀`: six copies of `K_{6,6}` minus an edge `p₀q₀`, a vertex `u` adjacent to every `q₀`
and a vertex `w` adjacent to every `p₀`. -/
def B0 : SimpleGraph (Fin 74) :=
  SimpleGraph.fromRel fun a b => Gadget.rel a.val b.val = true

/-- The side of `B₀` holding the `p` vertices and `u`. -/
def X0 : Finset (Fin 74) :=
  Finset.univ.filter fun a => a.val < 72 ∧ a.val % 12 < 6 ∨ a.val = 72

instance Gadget.decB0 : DecidableRel B0.Adj := fun a b =>
  decidable_of_iff (a ≠ b ∧ (Gadget.rel a.val b.val = true ∨ Gadget.rel b.val a.val = true))
    (SimpleGraph.fromRel_adj (fun a b : Fin 74 => Gadget.rel a.val b.val = true) a b).symm

private theorem ncard_nbr (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    (G.neighborSet v).ncard = (Finset.univ.filter fun w => G.Adj v w).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp

private theorem connected_of_hub {G : SimpleGraph (Fin n)} (c : Fin n)
    (h : ∀ v, G.Reachable v c) : G.Connected :=
  have : Nonempty (Fin n) := ⟨c⟩
  ⟨fun u v => (h u).trans (h v).symm⟩

theorem B0_regular : ∀ v, (B0.neighborSet v).ncard = 6 := by
  have h : ∀ v, (Finset.univ.filter fun w => B0.Adj v w).card = 6 := by decide +kernel
  exact fun v => (ncard_nbr B0 v).trans (h v)

theorem B0_side : IsSide B0 X0 := by
  have h : ∀ u v : Fin 74, B0.Adj u v → ((u.val < 72 ∧ u.val % 12 < 6 ∨ u.val = 72) ↔
      ¬ (v.val < 72 ∧ v.val % 12 < 6 ∨ v.val = 72)) := by decide +kernel
  intro u v huv
  simp only [X0, Finset.mem_filter, Finset.mem_univ, true_and]
  exact h u v huv

/-- The next vertex on a path of `B₀` to `u`. -/
private def next (a : Fin 74) : Fin 74 :=
  if a.val = 72 ∨ a.val % 12 = 6 then 72 else
  if a.val = 73 then 0 else
  if a.val % 12 = 0 then Fin.ofNat 74 (a.val + 7) else
  if a.val % 12 < 6 then Fin.ofNat 74 (a.val / 12 * 12 + 6) else
  Fin.ofNat 74 (a.val / 12 * 12 + 1)

theorem B0_connected : B0.Connected := by
  have h1 : ∀ v, v = next v ∨ B0.Adj v (next v) := by decide +kernel
  have h5 : ∀ v, next (next (next (next (next v)))) = 72 := by decide +kernel
  have hr : ∀ v, B0.Reachable v (next v) := fun v => by
    rcases h1 v with h | h
    · rw [← h]
    · exact h.reachable
  refine connected_of_hub 72 fun v => ?_
  rw [← h5 v]
  exact (hr _).trans ((hr _).trans ((hr _).trans ((hr _).trans (hr _))))

theorem B0_tau : tau B0 < 1 := by
  have h6 : 6 ≤ comps B0 {72, 73} :=
    le_comps B0 _ (fun v => v.val / 12) (by decide +kernel) 6
      (fun i => ⟨12 * i.val, by have := i.isLt; omega⟩) (by decide) (by decide)
  have hcut : IsCut B0 {72, 73} := by
    unfold IsCut
    omega
  refine lt_of_le_of_lt (tau_le B0 hcut) ?_
  have hc : (6 : ℚ) ≤ comps B0 {72, 73} := by exact_mod_cast h6
  have h2 : ({72, 73} : Finset (Fin 74)).card = 2 := by decide
  rw [← WithTop.coe_one, WithTop.coe_lt_coe, div_lt_iff₀ (by linarith), h2, one_mul]
  push_cast
  linarith

/-- `K_{6,6}` on `Fin 12`, with sides `{0, …, 5}` and `{6, …, 11}`. -/
def K66 : SimpleGraph (Fin 12) :=
  SimpleGraph.fromRel fun a b => a.val < 6 ∧ 6 ≤ b.val

/-- The side `{0, …, 5}` of `K_{6,6}`. -/
def X66 : Finset (Fin 12) := Finset.univ.filter fun a => a.val < 6

instance Gadget.decK66 : DecidableRel K66.Adj := fun a b =>
  decidable_of_iff (a ≠ b ∧ (a.val < 6 ∧ 6 ≤ b.val ∨ b.val < 6 ∧ 6 ≤ a.val))
    (SimpleGraph.fromRel_adj (fun a b : Fin 12 => a.val < 6 ∧ 6 ≤ b.val) a b).symm

private theorem K66_adj : ∀ a b : Fin 12, a.val < 6 → 6 ≤ b.val → K66.Adj a b := by
  decide +kernel

theorem K66_regular : ∀ v, (K66.neighborSet v).ncard = 6 := by
  have h : ∀ v, (Finset.univ.filter fun w => K66.Adj v w).card = 6 := by decide +kernel
  exact fun v => (ncard_nbr K66 v).trans (h v)

theorem K66_side : IsSide K66 X66 := by
  unfold IsSide
  decide +kernel

theorem K66_connected : K66.Connected := by
  have h : ∀ v, K66.Adj v 0 ∨ (K66.Adj v 6 ∧ K66.Adj 6 0) := by decide +kernel
  refine connected_of_hub 0 fun v => ?_
  rcases h v with h | ⟨h, h'⟩
  · exact h.reachable
  · exact h.reachable.trans h'.reachable

theorem K66_tau : 1 ≤ tau K66 := by
  refine one_le_tau (comps_le_card_of_cover K66 fun S => ?_)
  by_cases ha : ∃ a : Fin 12, a ∉ S ∧ a.val < 6
  · by_cases hb : ∃ b : Fin 12, b ∉ S ∧ 6 ≤ b.val
    · obtain ⟨a, haS, ha⟩ := ha
      obtain ⟨b, hbS, hb⟩ := hb
      refine Or.inr ⟨a, haS, fun v _ => ?_⟩
      rcases Nat.lt_or_ge v.val 6 with hv | hv
      · exact Or.inr (Or.inr ⟨b, hbS, K66_adj a b ha hb, (K66_adj v b hv hb).symm⟩)
      · exact Or.inr (Or.inl (K66_adj a v ha hv))
    · left
      have h : X66ᶜ ⊆ S := fun v hv => by_contra fun h => hb ⟨v, h, by
        simpa [X66] using hv⟩
      have h1 := Finset.card_le_card h
      have h2 : X66ᶜ.card = 6 := by decide
      omega
  · left
    have h : X66 ⊆ S := fun v hv => by_contra fun h => ha ⟨v, h, by simpa [X66] using hv⟩
    have h1 := Finset.card_le_card h
    have h2 : X66.card = 6 := by decide
    omega

end ChordalToughnessUnderEdgeDeletions
