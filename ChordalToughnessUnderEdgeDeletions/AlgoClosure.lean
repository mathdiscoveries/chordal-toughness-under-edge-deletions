/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChordalToughnessUnderEdgeDeletions.AlgoReach

/-! # Closure problems by minimum cuts

For disjoint `P` and `N`, the closure problem `clo W K β R q P N` is solved by one minimum cut in
a network with a node for every reward, a node for every vertex, a source and a sink. A cut of
value below `big` gives an allowed set whose cost, the rewards it misses plus its price, is at
most the value of the cut. The cut with an allowed set and exactly the rewards it earns on the
source side has the cost of the set as its value, which is the total reward minus the gain of the
set. -/
@[expose] public section
namespace ChordalToughnessUnderEdgeDeletions
namespace Algo

open Classical

/-! ## The network and the routine -/

/-- A capacity larger than every cut that uses only bounded arcs. -/
def big (n : ℕ) (β : List ℕ) (q : ℕ) : ℕ :=
  ((List.range n).map fun k => β.getD k 0).sum + q * (n + 1) + 1

/-- The capacities. Node `k < n` is the reward `k`, node `n + v` is the vertex `v`, node `2 * n`
is the source and node `2 * n + 1` is the sink; `c` is the capacity of the arcs that a cheapest cut
must avoid, and `net` takes `big` for it. -/
def cap (n : ℕ) (W K : List Bool) (β : List ℕ) (R : List (List Bool)) (q : ℕ) (P N : List Bool)
    (c i j : ℕ) : ℕ :=
  if i < n then
    if (n ≤ j ∧ j < 2 * n) ∧ K.getD i false = true ∧ adj R i (j - n) = true then c else 0
  else if i < 2 * n then
    if j = 2 * n + 1 then
      if W.getD (i - n) false = true ∧ N.getD (i - n) false = false then q else c
    else 0
  else if i = 2 * n then
    if j < n then
      if K.getD j false = true then β.getD j 0 else 0
    else if j < 2 * n ∧ P.getD (j - n) false = true ∧ W.getD (j - n) false = true then c else 0
  else 0

/-- The network as a matrix. -/
def net (n : ℕ) (W K : List Bool) (β : List ℕ) (R : List (List Bool)) (q : ℕ) (P N : List Bool) :
    List (List ℕ) :=
  table (2 * n + 2) (cap n W K β R q P N (big n β q))

/-- The source side of a minimum cut of the network. -/
def cloSide (n : ℕ) (W K : List Bool) (β : List ℕ) (R : List (List Bool)) (q : ℕ)
    (P N : List Bool) : List Bool :=
  minCut (2 * n + 2) (Nat.size (big n β q)) (net n W K β R q P N) (2 * n) (2 * n + 1)

/-- The value of the vertex set whose bits are the entries `n + v` of `T`. -/
def gainOf (n : ℕ) (K : List Bool) (β : List ℕ) (R : List (List Bool)) (q : ℕ) (T : List Bool) :
    ℤ :=
  ((((List.range n).map fun k => if K.getD k false = true ∧
      ((List.range n).all fun v => !adj R k v || T.getD (n + v) false) = true
      then β.getD k 0 else 0).sum : ℕ) : ℤ) -
    (q : ℤ) * (((List.range n).filter fun v => T.getD (n + v) false).length : ℕ)

/-- The value of the closure problem when the forced sets `P` and `N` are disjoint. -/
def cloRun (n : ℕ) (W K : List Bool) (β : List ℕ) (R : List (List Bool)) (q : ℕ)
    (P N : List Bool) : ℤ :=
  gainOf n K β R q (cloSide n W K β R q P N)

/-! ## Correctness -/

/-- One term of the weight of a cut. -/
def term (w : List (List ℕ)) (S : ℕ → Bool) (i j : ℕ) : ℕ :=
  if S i = true ∧ S j = false then at2 w i j else 0

/-- The arcs from the source to the rewards and from the vertices to the sink. -/
def arcs (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.univ.image fun k : Fin n => (2 * n, (k : ℕ))) ∪
    Finset.univ.image fun v : Fin n => (n + (v : ℕ), 2 * n + 1)

theorem sum_arcs (n : ℕ) (f : ℕ → ℕ → ℕ) : ∑ x ∈ arcs n, f x.1 x.2 =
    (∑ k : Fin n, f (2 * n) k) + ∑ v : Fin n, f (n + v) (2 * n + 1) := by
  rw [arcs, Finset.sum_union, Finset.sum_image, Finset.sum_image]
  · intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    exact Fin.ext (by omega)
  · intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    exact Fin.ext (by omega)
  · rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨a, rfl⟩ := h1
    obtain ⟨b, hb⟩ := h2
    simp only [Prod.mk.injEq] at hb
    omega

theorem arcs_subset (n : ℕ) :
    arcs n ⊆ Finset.range (2 * n + 2) ×ˢ Finset.range (2 * n + 2) := by
  intro x hx
  simp only [arcs, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
  rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    simp only [Finset.mem_product, Finset.mem_range] <;> omega

theorem cut_eq_sum (m : ℕ) (w : List (List ℕ)) (S : ℕ → Bool) :
    cut m w S = ∑ x ∈ Finset.range m ×ˢ Finset.range m, term w S x.1 x.2 := by
  rw [Finset.sum_product]; rfl

theorem arcs_le_cut (n : ℕ) (w : List (List ℕ)) (S : ℕ → Bool) :
    (∑ k : Fin n, term w S (2 * n) k) + ∑ v : Fin n, term w S (n + v) (2 * n + 1) ≤
      cut (2 * n + 2) w S := by
  rw [← sum_arcs, cut_eq_sum]
  exact Finset.sum_le_sum_of_subset (arcs_subset n)

theorem cut_eq_arcs (n : ℕ) (w : List (List ℕ)) (S : ℕ → Bool)
    (h : ∀ i < 2 * n + 2, ∀ j < 2 * n + 2, term w S i j ≠ 0 →
      (i = 2 * n ∧ j < n) ∨ ((n ≤ i ∧ i < 2 * n) ∧ j = 2 * n + 1)) :
    cut (2 * n + 2) w S =
      (∑ k : Fin n, term w S (2 * n) k) + ∑ v : Fin n, term w S (n + v) (2 * n + 1) := by
  rw [← sum_arcs, cut_eq_sum]
  refine (Finset.sum_subset (arcs_subset n) ?_).symm
  rintro ⟨i, j⟩ hx hn
  by_contra h0
  apply hn
  simp only [Finset.mem_product, Finset.mem_range] at hx
  simp only [arcs, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  rcases h i hx.1 j hx.2 h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨⟨j, h2⟩, h1.symm, rfl⟩
  · exact .inr ⟨⟨i - n, by omega⟩, by simp only; omega, h2.symm⟩

variable {n : ℕ}

/-- The lists describe the sets, rewards and required sets of a closure problem. -/
structure Agree (W K : Finset (Fin n)) (β : Fin n → ℕ) (R : Fin n → Finset (Fin n))
    (P N : Finset (Fin n)) (Wl Kl : List Bool) (βl : List ℕ) (Rl : List (List Bool))
    (Pl Nl : List Bool) : Prop where
  /-- The bits of `W`. -/
  hW : ∀ v : Fin n, Wl.getD v false = true ↔ v ∈ W
  /-- The bits of `K`. -/
  hK : ∀ v : Fin n, Kl.getD v false = true ↔ v ∈ K
  /-- The rewards. -/
  hβ : ∀ v : Fin n, βl.getD v 0 = β v
  /-- The bits of the required sets. -/
  hR : ∀ k v : Fin n, adj Rl k v = true ↔ v ∈ R k
  /-- The bits of `P`. -/
  hP : ∀ v : Fin n, Pl.getD v false = true ↔ v ∈ P
  /-- The bits of `N`. -/
  hN : ∀ v : Fin n, Nl.getD v false = true ↔ v ∈ N

/-- The sets `U` of a closure problem. -/
def Allowed (W P N U : Finset (Fin n)) : Prop := U ⊆ W ∧ P ∩ W ⊆ U ∧ Disjoint U N

/-- The value of `U` in a closure problem. -/
noncomputable def gain (K : Finset (Fin n)) (β : Fin n → ℕ) (R : Fin n → Finset (Fin n)) (q : ℕ)
    (U : Finset (Fin n)) : ℤ :=
  (∑ k ∈ K.filter fun k => R k ⊆ U, (β k : ℤ)) - (q : ℤ) * U.card

/-- The rewards that `U` misses and the price of `U`. -/
noncomputable def cost (K : Finset (Fin n)) (β : Fin n → ℕ) (R : Fin n → Finset (Fin n)) (q : ℕ)
    (U : Finset (Fin n)) : ℕ :=
  (∑ k ∈ K.filter fun k => ¬ R k ⊆ U, β k) + q * U.card

theorem gain_add_cost (K : Finset (Fin n)) (β : Fin n → ℕ) (R : Fin n → Finset (Fin n)) (q : ℕ)
    (U : Finset (Fin n)) : gain K β R q U + cost K β R q U = ∑ k ∈ K, (β k : ℤ) := by
  rw [← Finset.sum_filter_add_sum_filter_not K fun k => R k ⊆ U, gain, cost]
  push_cast
  ring

theorem cost_eq (K : Finset (Fin n)) (β : Fin n → ℕ) (R : Fin n → Finset (Fin n)) (q : ℕ)
    (U : Finset (Fin n)) : cost K β R q U =
      (∑ k : Fin n, if k ∈ K ∧ ¬ R k ⊆ U then β k else 0) +
        ∑ v : Fin n, if v ∈ U then q else 0 := by
  rw [cost, ← Finset.sum_filter, ← Finset.sum_filter]
  congr 1
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k; simp
  · simp [mul_comm]

/-- The side of the cut that belongs to `U`. -/
noncomputable def side (K : Finset (Fin n)) (R : Fin n → Finset (Fin n)) (U : Finset (Fin n))
    (i : ℕ) : Bool :=
  decide (i = 2 * n ∨ (∃ k : Fin n, (k : ℕ) = i ∧ k ∈ K ∧ R k ⊆ U) ∨
    ∃ v : Fin n, n + (v : ℕ) = i ∧ v ∈ U)

section
variable {W K P N : Finset (Fin n)} {β : Fin n → ℕ} {R : Fin n → Finset (Fin n)}
  {Wl Kl Pl Nl : List Bool} {βl : List ℕ} {Rl : List (List Bool)}

theorem side_source (U : Finset (Fin n)) : side K R U (2 * n) = true := by simp [side]

theorem side_sink (U : Finset (Fin n)) : side K R U (2 * n + 1) = false := by
  simp only [side, decide_eq_false_iff_not, not_or, not_exists, not_and]
  exact ⟨by omega, fun k hk => by omega, fun v hv => by omega⟩

theorem side_reward (U : Finset (Fin n)) (k : Fin n) :
    side K R U k = true ↔ k ∈ K ∧ R k ⊆ U := by
  simp only [side, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨l, h, h'⟩ | ⟨v, h, _⟩)
    · omega
    · rwa [Fin.ext h] at h'
    · omega
  · exact fun h => .inr (.inl ⟨k, rfl, h⟩)

theorem side_vertex (U : Finset (Fin n)) (v : Fin n) : side K R U (n + v) = true ↔ v ∈ U := by
  simp only [side, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨l, h, _⟩ | ⟨x, h, h'⟩)
    · omega
    · omega
    · rwa [Fin.ext (by omega : (x : ℕ) = v)] at h'
  · exact fun h => .inr (.inr ⟨v, rfl, h⟩)

namespace Agree

theorem sum_eq (h : Agree W K β R P N Wl Kl βl Rl Pl Nl) (q : ℕ) :
    big n βl q = (∑ k : Fin n, β k) + q * (n + 1) + 1 := by
  rw [big, sum_range_map]; simp only [h.hβ]

theorem cap_source_reward (h : Agree W K β R P N Wl Kl βl Rl Pl Nl) (q c : ℕ) (k : Fin n) :
    cap n Wl Kl βl Rl q Pl Nl c (2 * n) k = if k ∈ K then β k else 0 := by
  have := k.2
  rw [cap, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left this,
    h.hβ]
  simp only [h.hK]

theorem cap_source_vertex (h : Agree W K β R P N Wl Kl βl Rl Pl Nl) (q c : ℕ) (v : Fin n) :
    cap n Wl Kl βl Rl q Pl Nl c (2 * n) (n + v) = if v ∈ P ∩ W then c else 0 := by
  have := v.2
  rw [cap, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
    ite_eq_right (by omega)]
  simp only [Nat.add_sub_cancel_left, h.hP, h.hW, Finset.mem_inter]
  refine if_congr ?_ rfl rfl
  exact ⟨fun x => x.2, fun x => ⟨by omega, x⟩⟩

theorem cap_reward_vertex (h : Agree W K β R P N Wl Kl βl Rl Pl Nl) (q c : ℕ) (k v : Fin n) :
    cap n Wl Kl βl Rl q Pl Nl c k (n + v) = if k ∈ K ∧ v ∈ R k then c else 0 := by
  have := v.2
  rw [cap, ite_eq_left k.2]
  simp only [Nat.add_sub_cancel_left, h.hK, h.hR]
  refine if_congr ?_ rfl rfl
  exact ⟨fun x => x.2, fun x => ⟨by omega, x⟩⟩

theorem cap_vertex_sink (h : Agree W K β R P N Wl Kl βl Rl Pl Nl) (q c : ℕ) (v : Fin n) :
    cap n Wl Kl βl Rl q Pl Nl c (n + v) (2 * n + 1) = if v ∈ W ∧ v ∉ N then q else c := by
  have := v.2
  rw [cap, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left rfl]
  simp only [Nat.add_sub_cancel_left, h.hW, ← Bool.not_eq_true, h.hN]

theorem cap_le (h : Agree W K β R P N Wl Kl βl Rl Pl Nl) (q i j : ℕ) :
    cap n Wl Kl βl Rl q Pl Nl (big n βl q) i j ≤ big n βl q := by
  have hq : q ≤ big n βl q := by rw [big, mul_add]; omega
  have hb : ∀ j, j < n → βl.getD j 0 ≤ big n βl q := by
    intro j hj
    have := Finset.single_le_sum (f := β) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (⟨j, hj⟩ : Fin n))
    rw [h.sum_eq, ← h.hβ ⟨j, hj⟩] at *
    simp only at *
    omega
  unfold cap
  split_ifs <;> first | exact le_rfl | exact Nat.zero_le _ | exact hq | exact hb _ ‹_›

theorem at2_net (h : Agree W K β R P N Wl Kl βl Rl Pl Nl) (q : ℕ) {i j : ℕ}
    (hi : i < 2 * n + 2) (hj : j < 2 * n + 2) : at2 (net n Wl Kl βl Rl q Pl Nl) i j =
      cap n Wl Kl βl Rl q Pl Nl (big n βl q) i j := by
  have _ := h
  exact at2_table _ hi hj

/-- The cut of an allowed set has the value of the missed rewards and the price of the set. -/
theorem cut_side (h : Agree W K β R P N Wl Kl βl Rl Pl Nl) (q : ℕ) {U : Finset (Fin n)}
    (hU : Allowed W P N U) :
    cut (2 * n + 2) (net n Wl Kl βl Rl q Pl Nl) (side K R U) = cost K β R q U := by
  obtain ⟨hUW, hPU, hUN⟩ := hU
  rw [cut_eq_arcs, cost_eq]
  · congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hk := k.2
      rw [term, h.at2_net q (by omega) (by omega), h.cap_source_reward]
      simp only [side_source, true_and, ← Bool.not_eq_true, side_reward]
      by_cases h1 : k ∈ K <;> by_cases h2 : R k ⊆ U <;> simp [h1, h2]
    · refine Finset.sum_congr rfl fun v _ => ?_
      have hv := v.2
      rw [term, h.at2_net q (by omega) (by omega), h.cap_vertex_sink]
      simp only [side_sink, and_true, side_vertex]
      by_cases h1 : v ∈ U
      · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left ⟨hUW h1, Finset.disjoint_left.1 hUN h1⟩]
      · rw [ite_eq_right h1, ite_eq_right h1]
  · intro i hi j hj h0
    unfold term at h0
    split_ifs at h0 with hS
    · obtain ⟨hSi, hSj⟩ := hS
      rw [h.at2_net q hi hj] at h0
      by_contra hcon
      apply h0
      rcases lt_or_ge i n with h1 | h1
      · rcases Classical.em (n ≤ j ∧ j < 2 * n) with h2 | h2
        · obtain ⟨v, rfl⟩ : ∃ v : Fin n, j = n + v := ⟨⟨j - n, by omega⟩, by simp only; omega⟩
          have h3 := (side_reward (K := K) (R := R) U ⟨i, h1⟩).1 hSi
          rw [h.cap_reward_vertex q _ ⟨i, h1⟩ v, ite_eq_right]
          rintro ⟨_, h4⟩
          rw [(side_vertex U v).2 (h3.2 h4)] at hSj
          exact absurd hSj (by decide)
        · rw [cap, ite_eq_left h1, ite_eq_right fun x => h2 x.1]
      · rcases lt_or_ge i (2 * n) with h2 | h2
        · rw [cap, ite_eq_right (by omega), ite_eq_left h2, ite_eq_right (by omega)]
        · rcases eq_or_ne i (2 * n) with rfl | h3
          · rcases Classical.em (n ≤ j ∧ j < 2 * n) with h4 | h4
            · obtain ⟨v, rfl⟩ : ∃ v : Fin n, j = n + v :=
                ⟨⟨j - n, by omega⟩, by simp only; omega⟩
              rw [h.cap_source_vertex, ite_eq_right]
              intro h5
              rw [(side_vertex U v).2 (hPU h5)] at hSj
              exact absurd hSj (by decide)
            · rw [cap, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
                ite_eq_right (by omega), ite_eq_right (by omega)]
          · rw [cap, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h3]
    · exact absurd rfl h0

/-- A side of small cut value gives an allowed set that costs at most the value. -/
theorem allowed_of_cut_lt (h : Agree W K β R P N Wl Kl βl Rl Pl Nl) (q : ℕ) {S : ℕ → Bool}
    (hs : S (2 * n) = true) (ht : S (2 * n + 1) = false)
    (hc : cut (2 * n + 2) (net n Wl Kl βl Rl q Pl Nl) S < big n βl q) :
    Allowed W P N (Finset.univ.filter fun v : Fin n => S (n + v) = true) ∧
      cost K β R q (Finset.univ.filter fun v : Fin n => S (n + v) = true) ≤
        cut (2 * n + 2) (net n Wl Kl βl Rl q Pl Nl) S := by
  have key : ∀ i < 2 * n + 2, ∀ j < 2 * n + 2, S i = true → S j = false →
      cap n Wl Kl βl Rl q Pl Nl (big n βl q) i j ≠ big n βl q := by
    intro i hi j hj h1 h2 h3
    have := cut_term_le (r := net n Wl Kl βl Rl q Pl Nl) hi hj h1 h2
    rw [h.at2_net q hi hj] at this
    omega
  have h1 : ∀ v : Fin n, S (n + v) = true → v ∈ W ∧ v ∉ N := by
    intro v hv
    have hv' := v.2
    by_contra hcon
    exact key (n + v) (by omega) (2 * n + 1) (by omega) hv ht
      (by rw [h.cap_vertex_sink, ite_eq_right hcon])
  have h2 : ∀ k v : Fin n, S k = true → k ∈ K → v ∈ R k → S (n + v) = true := by
    intro k v hk hK hv
    have hk' := k.2
    have hv' := v.2
    by_contra hcon
    exact key k (by omega) (n + v) (by omega) hk (by simpa using hcon)
      (by rw [h.cap_reward_vertex, ite_eq_left ⟨hK, hv⟩])
  refine ⟨⟨fun v hv => (h1 v (by simpa using hv)).1, fun v hv => ?_, ?_⟩, ?_⟩
  · have hv' := v.2
    by_contra hcon
    exact key (2 * n) (by omega) (n + v) (by omega) hs (by simpa using hcon)
      (by rw [h.cap_source_vertex, ite_eq_left hv])
  · rw [Finset.disjoint_left]
    exact fun v hv => (h1 v (by simpa using hv)).2
  · refine le_trans ?_ (arcs_le_cut n _ S)
    rw [cost_eq]
    refine Nat.add_le_add (Finset.sum_le_sum fun k _ => ?_) (Finset.sum_le_sum fun v _ => ?_)
    · have hk' := k.2
      rw [term, h.at2_net q (by omega) (by omega), h.cap_source_reward]
      by_cases h3 : k ∈ K ∧ ¬ R k ⊆ Finset.univ.filter fun v : Fin n => S (n + v) = true
      · have h4 : S k = false := by
          by_contra hcon
          exact h3.2 fun v hv => by simpa using h2 k v (by simpa using hcon) h3.1 hv
        rw [ite_eq_left h3, ite_eq_left ⟨hs, h4⟩, ite_eq_left h3.1]
      · rw [ite_eq_right h3]; exact Nat.zero_le _
    · have hv' := v.2
      rw [term, h.at2_net q (by omega) (by omega), h.cap_vertex_sink]
      by_cases h3 : S (n + v) = true
      · rw [ite_eq_left (by simpa using h3), ite_eq_left ⟨h3, ht⟩, ite_eq_left (h1 v h3)]
      · rw [ite_eq_right (by simpa using h3)]; exact Nat.zero_le _

theorem gainOf_eq (h : Agree W K β R P N Wl Kl βl Rl Pl Nl) (q : ℕ) (T : List Bool) :
    gainOf n Kl βl Rl q T =
      gain K β R q (Finset.univ.filter fun v : Fin n => T.getD (n + v) false = true) := by
  have h1 : ∀ k : Fin n, ((List.range n).all fun v => !adj Rl k v || T.getD (n + v) false) = true ↔
      R k ⊆ Finset.univ.filter fun v : Fin n => T.getD (n + v) false = true := by
    intro k
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · intro hk v hv
      rcases hk v v.2 with h2 | h2
      · rw [(h.hR k v).2 hv] at h2; exact absurd h2 (by decide)
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩
    · intro hk v hv
      by_cases h2 : adj Rl k v = true
      · exact .inr (Finset.mem_filter.1 (hk ((h.hR k ⟨v, hv⟩).1 h2))).2
      · exact .inl (by simpa using h2)
  rw [gainOf, gain, sum_range_map, length_filter_range n _ _ fun i => Iff.rfl]
  congr 1
  rw [← Nat.cast_sum]
  congr 1
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun k _ => h.hβ k
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h.hK, h1]

/-- The minimum cut solves the closure problem. -/
theorem clo_eq (h : Agree W K β R P N Wl Kl βl Rl Pl Nl) (q : ℕ) (hPN : Disjoint P N) :
    clo W K β R q P N = ((cloRun n Wl Kl βl Rl q Pl Nl : ℤ) : WithBot ℤ) := by
  obtain ⟨hs, ht, hmin⟩ := minCut_spec (n := 2 * n + 2) (K := Nat.size (big n βl q))
    (s := 2 * n) (t := 2 * n + 1) (w := net n Wl Kl βl Rl q Pl Nl) (by omega) (by omega)
    (by omega) fun i hi j hj => by
      rw [h.at2_net q hi hj]
      exact (h.cap_le q i j).trans_lt (Nat.lt_size_self _)
  change (cloSide n Wl Kl βl Rl q Pl Nl).getD _ _ = _ at hs
  change (cloSide n Wl Kl βl Rl q Pl Nl).getD _ _ = _ at ht
  change ∀ S : ℕ → Bool, _ → _ →
    cut _ _ (fun v => (cloSide n Wl Kl βl Rl q Pl Nl).getD v false) ≤ _ at hmin
  have hle : ∀ U, Allowed W P N U →
      cut (2 * n + 2) (net n Wl Kl βl Rl q Pl Nl)
        (fun v => (cloSide n Wl Kl βl Rl q Pl Nl).getD v false) ≤ cost K β R q U :=
    fun U hU => (hmin _ (side_source U) (side_sink U)).trans (h.cut_side q hU).le
  have h0 : Allowed W P N (P ∩ W) :=
    ⟨Finset.inter_subset_right, subset_rfl, hPN.mono_left Finset.inter_subset_left⟩
  have hsmall : cost K β R q (P ∩ W) < big n βl q := by
    rw [h.sum_eq, cost]
    have h1 : (∑ k ∈ K.filter fun k => ¬ R k ⊆ P ∩ W, β k) ≤ ∑ k : Fin n, β k :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have h2 : (P ∩ W).card ≤ n := by simpa using Finset.card_le_univ (P ∩ W)
    have h3 := Nat.mul_le_mul_left q h2
    rw [mul_add]
    omega
  obtain ⟨h1, h2⟩ := h.allowed_of_cut_lt q hs ht ((hle _ h0).trans_lt hsmall)
  rw [cloRun, h.gainOf_eq]
  have hsup : ∀ U, Allowed W P N U → gain K β R q U ≤ gain K β R q
      (Finset.univ.filter fun v : Fin n =>
        (cloSide n Wl Kl βl Rl q Pl Nl).getD (n + v) false = true) := by
    intro U hU
    have e1 := gain_add_cost K β R q U
    have e2 := gain_add_cost K β R q (Finset.univ.filter fun v : Fin n =>
        (cloSide n Wl Kl βl Rl q Pl Nl).getD (n + v) false = true)
    have e3 := h2.trans (hle U hU)
    have e4 : ((cost K β R q (Finset.univ.filter fun v : Fin n =>
        (cloSide n Wl Kl βl Rl q Pl Nl).getD (n + v) false = true) : ℕ) : ℤ) ≤
        (cost K β R q U : ℕ) := by exact_mod_cast e3
    linarith
  unfold clo
  refine le_antisymm (Finset.sup_le fun U hU => ?_) ?_
  · simp only [Finset.mem_filter, Finset.mem_powerset] at hU
    exact WithBot.coe_le_coe.2 (hsup U ⟨hU.1, hU.2.1, hU.2.2⟩)
  · refine Finset.le_sup (f := fun U => ((gain K β R q U : ℤ) : WithBot ℤ)) ?_
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨h1.1, h1.2.1, h1.2.2⟩

end Agree

end

end Algo

/-! ## Polynomial time -/

section
variable {α : Type*} [Enc α] {n : α → Unary} {W K P N T : α → List Bool} {β : α → List ℕ}
  {R : α → List (List Bool)} {q : α → ℕ}

@[fun_prop]
theorem Algo.big_polyTime (hn : PolyTime n) (hβ : PolyTime β) (hq : PolyTime q) :
    PolyTime fun a => Algo.big (n a).val (β a) (q a) := by
  unfold Algo.big; fun_prop

theorem Algo.cap_polyTime {c i j : α → ℕ} (hn : PolyTime n) (hW : PolyTime W) (hK : PolyTime K)
    (hβ : PolyTime β) (hR : PolyTime R) (hq : PolyTime q) (hP : PolyTime P) (hN : PolyTime N)
    (hc : PolyTime c) (hi : PolyTime i) (hj : PolyTime j) :
    PolyTime fun a => Algo.cap (n a).val (W a) (K a) (β a) (R a) (q a) (P a) (N a) (c a) (i a)
      (j a) := by
  have h0 : PolyTime fun _ : α => 0 := PolyTime.const' 0
  have hm : PolyTime fun a => (n a).val := hn.val
  have h2 : PolyTime fun a => 2 * (n a).val := (PolyTime.const' 2).mul hm
  have hx : PolyTime fun a => i a - (n a).val := hi.sub hm
  have hy : PolyTime fun a => j a - (n a).val := hj.sub hm
  have hb : ∀ {L : α → List Bool} {k : α → ℕ}, PolyTime L → PolyTime k →
      PolyTime fun a => decide ((L a).getD (k a) false = true) :=
    fun hL hk => PolyTime.decide_coe (hL.getD hk (PolyTime.const' false))
  have hb' : ∀ {L : α → List Bool} {k : α → ℕ}, PolyTime L → PolyTime k →
      PolyTime fun a => decide ((L a).getD (k a) false = false) :=
    fun hL hk => PolyTime.decide_coe_false (hL.getD hk (PolyTime.const' false))
  unfold Algo.cap
  refine PolyTime.ite (hi.decide_lt hm) ?_ (PolyTime.ite (hi.decide_lt h2) ?_
    (PolyTime.ite (hi.decide_eq h2) ?_ h0))
  · exact PolyTime.ite (((hm.decide_le hj).decide_and (hj.decide_lt h2)).decide_and
      ((hb hK hi).decide_and (PolyTime.decide_coe (Algo.adj_polyTime hR hi hy)))) hc h0
  · exact PolyTime.ite (hj.decide_eq (h2.add (PolyTime.const' 1)))
      (PolyTime.ite ((hb hW hx).decide_and (hb' hN hx)) hq hc) h0
  · exact PolyTime.ite (hj.decide_lt hm)
      (PolyTime.ite (hb hK hj) (hβ.getD hj (PolyTime.const' 0)) h0)
      (PolyTime.ite ((hj.decide_lt h2).decide_and ((hb hP hy).decide_and (hb hW hy))) hc h0)

theorem Algo.net_polyTime (hn : PolyTime n) (hW : PolyTime W) (hK : PolyTime K) (hβ : PolyTime β)
    (hR : PolyTime R) (hq : PolyTime q) (hP : PolyTime P) (hN : PolyTime N) :
    PolyTime fun a => Algo.net (n a).val (W a) (K a) (β a) (R a) (q a) (P a) (N a) := by
  have h1 : PolyTime fun p : α × ℕ × ℕ => p.1 := by fun_prop
  exact PolyTime.table (n := fun a => ⟨2 * (n a).val + 2⟩) (f := fun a => Algo.cap (n a).val
    (W a) (K a) (β a) (R a) (q a) (P a) (N a) (Algo.big (n a).val (β a) (q a)))
    (((PolyTime.const' (Unary.mk 2)).mk_mul hn).mk_add (PolyTime.const' (Unary.mk 2)))
    (Algo.cap_polyTime (hn.comp' h1) (hW.comp' h1) (hK.comp' h1) (hβ.comp' h1) (hR.comp' h1)
      (hq.comp' h1) (hP.comp' h1) (hN.comp' h1) ((Algo.big_polyTime hn hβ hq).comp' h1)
      PolyTime.id'.snd.fst PolyTime.id'.snd.snd)

theorem Algo.cloSide_polyTime (hn : PolyTime n) (hW : PolyTime W) (hK : PolyTime K)
    (hβ : PolyTime β) (hR : PolyTime R) (hq : PolyTime q) (hP : PolyTime P) (hN : PolyTime N) :
    PolyTime fun a => Algo.cloSide (n a).val (W a) (K a) (β a) (R a) (q a) (P a) (N a) :=
  PolyTime.minCut (n := fun a => ⟨2 * (n a).val + 2⟩)
    (K := fun a => ⟨Nat.size (Algo.big (n a).val (β a) (q a))⟩)
    (((PolyTime.const' (Unary.mk 2)).mk_mul hn).mk_add (PolyTime.const' (Unary.mk 2)))
    (PolyTime.mk_size (Algo.big_polyTime hn hβ hq))
    (Algo.net_polyTime hn hW hK hβ hR hq hP hN) (by fun_prop) (by fun_prop)

theorem Algo.gainOf_polyTime (hn : PolyTime n) (hK : PolyTime K) (hβ : PolyTime β) (hR : PolyTime R)
    (hq : PolyTime q) (hT : PolyTime T) :
    PolyTime fun a => Algo.gainOf (n a).val (K a) (β a) (R a) (q a) (T a) := by
  have h1 : PolyTime fun p : α × ℕ => (List.range (n p.1).val).all fun v =>
      !Algo.adj (R p.1) p.2 v || (T p.1).getD ((n p.1).val + v) false :=
    PolyTime.all (p := fun (p : α × ℕ) v =>
      !Algo.adj (R p.1) p.2 v || (T p.1).getD ((n p.1).val + v) false) (hl := by fun_prop)
      (hp := by fun_prop)
  have h2 : PolyTime fun a => (List.range (n a).val).map fun k =>
      if (K a).getD k false = true ∧ ((List.range (n a).val).all fun v =>
        !Algo.adj (R a) k v || (T a).getD ((n a).val + v) false) = true
        then (β a).getD k 0 else 0 :=
    PolyTime.map (f := fun a k => if (K a).getD k false = true ∧
        ((List.range (n a).val).all fun v =>
        !Algo.adj (R a) k v || (T a).getD ((n a).val + v) false) = true
        then (β a).getD k 0 else 0) (hl := by fun_prop)
      (hf := PolyTime.ite ((PolyTime.decide_coe (by fun_prop)).decide_and
        (PolyTime.decide_coe h1)) (by fun_prop) (by fun_prop))
  have h3 : PolyTime fun a => (List.range (n a).val).filter fun v =>
      (T a).getD ((n a).val + v) false :=
    PolyTime.filter (p := fun a v => (T a).getD ((n a).val + v) false) (hl := by fun_prop)
      (hp := by fun_prop)
  exact h2.sum.intCast.int_sub (hq.intCast.int_mul h3.length.intCast)

/-- The closure routine runs in polynomial time. -/
theorem Algo.cloRun_polyTime (hn : PolyTime n) (hW : PolyTime W) (hK : PolyTime K) (hβ : PolyTime β)
    (hR : PolyTime R) (hq : PolyTime q) (hP : PolyTime P) (hN : PolyTime N) :
    PolyTime fun a => Algo.cloRun (n a).val (W a) (K a) (β a) (R a) (q a) (P a) (N a) :=
  Algo.gainOf_polyTime hn hK hβ hR hq (Algo.cloSide_polyTime hn hW hK hβ hR hq hP hN)

end

end ChordalToughnessUnderEdgeDeletions
