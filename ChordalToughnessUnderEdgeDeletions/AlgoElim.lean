/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChordalToughnessUnderEdgeDeletions.AlgoReach
public import ChordalToughnessUnderEdgeDeletions.Chordal

/-! # Greedy elimination of simplicial vertices

The state is the list of the vertices eliminated so far. A step appends the least remaining vertex
whose remaining neighbours are pairwise adjacent, and changes nothing if there is none. After `n`
steps the list has length `n` exactly for the chordal graphs, and then it is a perfect elimination
order. -/
@[expose] public section
namespace ChordalToughnessUnderEdgeDeletions
namespace Algo

/-- The vertices not yet eliminated. -/
def rem (n : ℕ) (L : List ℕ) : List ℕ := (List.range n).filter fun v => !L.contains v

/-- The neighbours of `v` in `W` are pairwise adjacent. -/
def simplicial (A : List (List Bool)) (W : List ℕ) (v : ℕ) : Bool :=
  W.all fun u => W.all fun w => decide (u = w) || (!adj A v u || (!adj A v w || adj A u w))

/-- One elimination. -/
def elimStep (n : ℕ) (A : List (List Bool)) (L : List ℕ) : List ℕ :=
  L ++ ((rem n L).filter (simplicial A (rem n L))).head?.toList

/-- The elimination order after `n` steps. -/
def elim (n : ℕ) (A : List (List Bool)) : List ℕ := (elimStep n A)^[n] []

theorem mem_rem {n v : ℕ} {L : List ℕ} : v ∈ rem n L ↔ v < n ∧ v ∉ L := by simp [rem]

theorem simplicial_iff {A : List (List Bool)} {W : List ℕ} {v : ℕ} : simplicial A W v = true ↔
    ∀ u ∈ W, ∀ w ∈ W, u ≠ w → adj A v u = true → adj A v w = true → adj A u w = true := by
  simp only [simplicial, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true']
  refine forall₂_congr fun u _ => forall₂_congr fun w _ => ?_
  by_cases h : u = w <;> cases adj A v u <;> cases adj A v w <;> cases adj A u w <;> simp [h]

/-- Every entry was simplicial among the vertices that do not come earlier. -/
structure Good (n : ℕ) (A : List (List Bool)) (L : List ℕ) : Prop where
  /-- No vertex is repeated. -/
  nodup : L.Nodup
  /-- All entries are vertices. -/
  lt : ∀ x ∈ L, x < n
  /-- The later neighbours of an entry are pairwise adjacent. -/
  later : ∀ i (hi : i < L.length) u w, u < n → w < n →
    (∀ j (hj : j < L.length), j ≤ i → L[j] ≠ u) → (∀ j (hj : j < L.length), j ≤ i → L[j] ≠ w) →
    u ≠ w → adj A L[i] u = true → adj A L[i] w = true → adj A u w = true

theorem elimStep_cases (n : ℕ) (A : List (List Bool)) (L : List ℕ) :
    (elimStep n A L = L ∧ ∀ v ∈ rem n L, ¬ simplicial A (rem n L) v = true) ∨
      ∃ v ∈ rem n L, simplicial A (rem n L) v = true ∧ elimStep n A L = L ++ [v] := by
  rcases h : ((rem n L).filter (simplicial A (rem n L))).head? with _ | v
  · refine .inl ⟨by simp [elimStep, h], fun v hv hs => ?_⟩
    rw [List.head?_eq_none_iff] at h
    have := List.mem_filter.2 ⟨hv, hs⟩
    rw [h] at this
    exact absurd this (List.not_mem_nil)
  · have := List.mem_filter.1 (List.mem_of_mem_head? (Option.mem_def.2 h))
    exact .inr ⟨v, this.1, this.2, by simp [elimStep, h]⟩

theorem Good.step {n : ℕ} {A : List (List Bool)} {L : List ℕ} (h : Good n A L) :
    Good n A (elimStep n A L) := by
  rcases elimStep_cases n A L with ⟨h1, _⟩ | ⟨v, hv, hs, h1⟩
  · rwa [h1]
  rw [h1]
  obtain ⟨hvn, hvL⟩ := mem_rem.1 hv
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_append]
    exact ⟨h.nodup, by simp, fun a ha b hb => by
      rw [List.mem_singleton] at hb; subst hb; exact fun e => hvL (e ▸ ha)⟩
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h.lt x hx
    · rw [List.mem_singleton] at hx; exact hx ▸ hvn
  · intro i hi u w hu hw hu' hw' hne h2 h3
    have pre : ∀ x, (∀ j (hj : j < (L ++ [v]).length), j ≤ i → (L ++ [v])[j] ≠ x) →
        ∀ j (hj : j < L.length), j ≤ i → L[j] ≠ x := by
      intro x hx j hj hji
      have := hx j (by simp; omega) hji
      rwa [List.getElem_append_left hj] at this
    rcases lt_or_ge i L.length with h4 | h4
    · rw [List.getElem_append_left h4] at h2 h3
      exact h.later i h4 u w hu hw (pre u hu') (pre w hw') hne h2 h3
    · have hi' : i = L.length := by simp at hi; omega
      subst hi'
      have hv' : (L ++ [v])[L.length] = v := by simp
      rw [hv'] at h2 h3
      have hm : ∀ x, x < n → (∀ j (hj : j < (L ++ [v]).length), j ≤ L.length →
          (L ++ [v])[j] ≠ x) → x ∈ rem n L := by
        intro x hx hx'
        refine mem_rem.2 ⟨hx, fun hm => ?_⟩
        obtain ⟨j, hj, e⟩ := List.getElem_of_mem hm
        exact pre x hx' j hj hj.le e
      exact simplicial_iff.1 hs u (hm u hu hu') w (hm w hw hw') hne h2 h3

theorem good_iterate (n : ℕ) (A : List (List Bool)) (k : ℕ) :
    Good n A ((elimStep n A)^[k] []) := by
  induction k with
  | zero => exact ⟨by simp, by simp, fun i hi => by simp at hi⟩
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.step

theorem length_iterate_le (n : ℕ) (A : List (List Bool)) (k : ℕ) :
    ((elimStep n A)^[k] []).length ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases elimStep_cases n A ((elimStep n A)^[k] []) with ⟨h1, _⟩ | ⟨v, _, _, h1⟩
    · rw [h1]; omega
    · rw [h1, List.length_append]; simpa using ih

/-- Without repetitions, a shorter list misses a vertex. -/
theorem exists_not_mem {n : ℕ} {L : List ℕ} (h : L.length < n) : ∃ v : Fin n, (v : ℕ) ∉ L := by
  by_contra hcon
  push Not at hcon
  have h1 : (List.range n).Subperm L :=
    List.subperm_of_subset List.nodup_range fun x hx => hcon ⟨x, List.mem_range.1 hx⟩
  have := h1.length_le
  simp at this
  omega

theorem length_iterate {n : ℕ} {G : SimpleGraph (Fin n)} (hG : Chordal G) (k : ℕ) (hk : k ≤ n) :
    ((elimStep n (adjTable G))^[k] []).length = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih := ih (by omega)
    rw [Function.iterate_succ_apply']
    rcases elimStep_cases n (adjTable G) ((elimStep n (adjTable G))^[k] []) with
      ⟨_, h1⟩ | ⟨v, _, _, h1⟩
    · exfalso
      generalize (elimStep n (adjTable G))^[k] [] = L at ih h1
      obtain ⟨x, hx⟩ := exists_not_mem (n := n) (L := L) (by omega)
      obtain ⟨v, hv, hs⟩ := exists_simplicial hG
        (Finset.univ.filter fun v : Fin n => (v : ℕ) ∉ L) ⟨x, by simpa using hx⟩
      refine h1 v (mem_rem.2 ⟨v.2, by simpa using hv⟩) (simplicial_iff.2 ?_)
      intro u hu w hw hne h2 h3
      obtain ⟨hun, huL⟩ := mem_rem.1 hu
      obtain ⟨hwn, hwL⟩ := mem_rem.1 hw
      exact (adj_adjTable G ⟨u, hun⟩ ⟨w, hwn⟩).2 (hs ⟨u, hun⟩ (by simpa using huL) ⟨w, hwn⟩
        (by simpa using hwL) (by simpa using hne) ((adj_adjTable G v ⟨u, hun⟩).1 h2)
        ((adj_adjTable G v ⟨w, hwn⟩).1 h3))
    · rw [h1, List.length_append, ih]; rfl

/-- A list of all vertices without repetition is a permutation. -/
theorem exists_equiv {n : ℕ} {L : List ℕ} (hd : L.Nodup) (hlt : ∀ x ∈ L, x < n)
    (hl : L.length = n) :
    ∃ σ : Fin n ≃ Fin n, L = (List.finRange n).map fun i => ((σ.symm i : Fin n) : ℕ) := by
  let f : Fin n → Fin n := fun i =>
    ⟨L[(i : ℕ)]'(by rw [hl]; exact i.2), hlt _ (List.getElem_mem _)⟩
  have hf : Function.Injective f := by
    intro i j h
    have h1 : L[(i : ℕ)]'(by rw [hl]; exact i.2) = L[(j : ℕ)]'(by rw [hl]; exact j.2) :=
      congrArg Fin.val h
    exact Fin.ext ((List.Nodup.getElem_inj_iff hd).1 h1)
  refine ⟨(Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)).symm, ?_⟩
  refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
  simp [f]

/-- If the elimination succeeds, its positions form a perfect elimination order. -/
theorem elim_later {n : ℕ} {G : SimpleGraph (Fin n)} {σ : Fin n ≃ Fin n}
    (h : elim n (adjTable G) = (List.finRange n).map fun i => ((σ.symm i : Fin n) : ℕ))
    (v u w : Fin n) (hu : σ v < σ u) (hw : σ v < σ w) (hne : u ≠ w) (h1 : G.Adj v u)
    (h2 : G.Adj v w) : G.Adj u w := by
  have hg := good_iterate n (adjTable G) n
  change Good n _ (elim n (adjTable G)) at hg
  rw [h] at hg
  have hget : ∀ j (hj : j < ((List.finRange n).map fun i => ((σ.symm i : Fin n) : ℕ)).length),
      ((List.finRange n).map fun i => ((σ.symm i : Fin n) : ℕ))[j] =
        σ.symm ⟨j, by simpa using hj⟩ := by
    intro j hj; simp
  have hlate : ∀ x : Fin n, σ v < σ x →
      ∀ j (hj : j < ((List.finRange n).map fun i => ((σ.symm i : Fin n) : ℕ)).length),
        j ≤ σ v → ((List.finRange n).map fun i => ((σ.symm i : Fin n) : ℕ))[j] ≠ x := by
    intro x hx j hj hjv e
    rw [hget j hj] at e
    have e' := (Equiv.symm_apply_eq σ).1 (Fin.ext e)
    rw [← e'] at hx
    exact absurd (Fin.lt_def.1 hx) (not_lt.2 hjv)
  have h3 := hg.later (σ v) (by simp) u w u.2 w.2 (hlate u hu) (hlate w hw)
    (fun e => hne (Fin.ext e))
  rw [hget] at h3
  have hv : σ.symm ⟨(σ v : ℕ), (σ v).2⟩ = v := by simp
  rw [hv] at h3
  exact (adj_adjTable G u w).1 (h3 ((adj_adjTable G v u).2 h1) ((adj_adjTable G v w).2 h2))

theorem elim_equiv {n : ℕ} {A : List (List Bool)} (h : (elim n A).length = n) :
    ∃ σ : Fin n ≃ Fin n, elim n A = (List.finRange n).map fun i => ((σ.symm i : Fin n) : ℕ) :=
  have hg := good_iterate n A n
  exists_equiv hg.nodup hg.lt h

theorem length_elim_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    (elim n (adjTable G)).length = n ↔ Chordal G := by
  refine ⟨fun h => ?_, fun h => length_iterate h n le_rfl⟩
  obtain ⟨σ, hσ⟩ := elim_equiv h
  exact chordal_of_rank (fun v => (σ v : ℕ)) (fun a b e => σ.injective (Fin.ext e))
    fun v u w hu hw => elim_later hσ v u w hu hw

theorem elim_spec {n : ℕ} {G : SimpleGraph (Fin n)} (hG : Chordal G) :
    ∃ σ : Fin n ≃ Fin n,
      elim n (adjTable G) = (List.finRange n).map (fun i => ((σ.symm i : Fin n) : ℕ)) ∧
      IsPEO (G.map σ.toEmbedding) := by
  obtain ⟨σ, hσ⟩ := elim_equiv ((length_elim_iff G).2 hG)
  refine ⟨σ, hσ, ?_⟩
  intro v u w hu hw hne h1 h2
  obtain ⟨v, rfl⟩ := σ.surjective v
  obtain ⟨u, rfl⟩ := σ.surjective u
  obtain ⟨w, rfl⟩ := σ.surjective w
  have hadj : ∀ a b, (G.map σ.toEmbedding).Adj (σ a) (σ b) ↔ G.Adj a b := fun a b =>
    SimpleGraph.map_adj_apply (f := σ.toEmbedding)
  rw [hadj] at h1 h2 ⊢
  exact elim_later hσ v u w hu hw (fun e => hne (congrArg σ e)) h1 h2

end Algo

/-! ## Polynomial time -/

section
variable {α : Type*} [Enc α] {n : α → Unary} {A : α → List (List Bool)} {L : α → List ℕ}

@[fun_prop]
theorem Algo.rem_polyTime (hn : PolyTime n) (hL : PolyTime L) :
    PolyTime fun a => Algo.rem (n a).val (L a) := by
  unfold Algo.rem; fun_prop

theorem Algo.simplicial_polyTime {W : α → List ℕ} {v : α → ℕ} (hA : PolyTime A) (hW : PolyTime W)
    (hv : PolyTime v) : PolyTime fun a => Algo.simplicial (A a) (W a) (v a) := by
  refine PolyTime.all (p := fun a u => (W a).all fun w => decide (u = w) ||
    (!Algo.adj (A a) (v a) u || (!Algo.adj (A a) (v a) w || Algo.adj (A a) u w))) hW ?_
  exact PolyTime.all (p := fun (p : α × ℕ) w => decide (p.2 = w) ||
    (!Algo.adj (A p.1) (v p.1) p.2 || (!Algo.adj (A p.1) (v p.1) w || Algo.adj (A p.1) p.2 w)))
    (hl := by fun_prop) (hp := by fun_prop)

theorem Algo.elimStep_polyTime (hn : PolyTime n) (hA : PolyTime A) (hL : PolyTime L) :
    PolyTime fun a => Algo.elimStep (n a).val (A a) (L a) := by
  have hr := Algo.rem_polyTime hn hL
  exact hL.append (PolyTime.filter (p := fun a => Algo.simplicial (A a) (Algo.rem (n a).val (L a)))
    hr (Algo.simplicial_polyTime (hA.comp' PolyTime.id'.fst) (hr.comp' PolyTime.id'.fst)
      PolyTime.id'.snd)).head?.toList

theorem Algo.elim_polyTime (hn : PolyTime n) (hA : PolyTime A) :
    PolyTime fun a => Algo.elim (n a).val (A a) := by
  obtain ⟨q, hq⟩ := hn.size_le
  refine PolyTime.iterate_of_bound (g := fun a => Algo.elimStep (n a).val (A a))
    (i := fun _ => []) (Algo.elimStep_polyTime (hn.comp' PolyTime.id'.fst)
      (hA.comp' PolyTime.id'.fst) PolyTime.id'.snd) hn (PolyTime.const' _)
    (1 + q * (2 + 6 * q)) fun a k hk => ?_
  have h1 := hq a
  rw [size_unary] at h1
  have h2 := size_list_le (l := (Algo.elimStep (n a).val (A a))^[k] []) (B := 6 * (n a).val + 1)
    fun x hx => (size_nat_le x).trans
      (by have := (Algo.good_iterate (n a).val (A a) k).lt x hx; omega)
  have h3 := (Algo.length_iterate_le (n a).val (A a) k).trans hk
  refine h2.trans ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_ofNat]
  exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _

end

end ChordalToughnessUnderEdgeDeletions
