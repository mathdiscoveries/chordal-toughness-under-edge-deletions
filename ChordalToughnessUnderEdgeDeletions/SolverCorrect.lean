/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChordalToughnessUnderEdgeDeletions.SolverBranch

/-! # The branch algorithm is correct

Let the vertex order be a perfect elimination order of `G`, and let `F ⊆ E(G)`. After all codes
the value of the entry at every point `(p, q)` is the largest scaled objective of a cut of
`G - F`, with `none` for minus infinity when there is no cut. The scattering number is the value
at `(1, 1)`. If `G - F` has a cut, the toughness is the least ratio with a nonnegative value, and
an optimal cut is rebuilt from the branch stored at that point by deciding the free vertices one
by one. Otherwise every entry holds `none`, the toughness is infinite, and the answer for the cut
is `none`. The answers are carried back to the old names of the vertices at the end. -/
@[expose] public section
noncomputable section
namespace ChordalToughnessUnderEdgeDeletions.Solver
variable {n : ℕ} {G : SimpleGraph (Fin n)} {F : Finset (Sym2 (Fin n))}

/-! ## The first best element of a list -/

theorem pick_mem {β : Type*} (r : β → β → Bool) {w : β} (l : List β) :
    ∀ b : Option β, pick r b l = some w → b = some w ∨ w ∈ l := by
  induction l with
  | nil => intro b h; exact Or.inl h
  | cons a l ih =>
    intro b h
    rcases ih _ (by simpa only [pick, List.foldl_cons] using h) with h | h
    · split_ifs at h
      · exact Or.inr (by simp [Option.some.inj h])
      · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem pick_le {β γ : Type*} [LinearOrder γ] {r : β → β → Bool} {k : β → γ}
    (hr : ∀ a b, r a b = true ↔ k a < k b) (l : List β) :
    ∀ (b : Option β) (u : β), b = some u ∨ u ∈ l → ∃ w, pick r b l = some w ∧ k w ≤ k u := by
  induction l with
  | nil =>
    intro b u h
    rcases h with rfl | h
    · exact ⟨u, rfl, le_rfl⟩
    · cases h
  | cons a l ih =>
    intro b u h
    by_cases hc : (b.toList.all fun u => r a u) = true
    · have e : pick r b (a :: l) = pick r (some a) l := by
        simp only [pick, List.foldl_cons, hc, ite_true]
      rw [e]
      obtain ⟨w, hw, hle⟩ := ih (some a) a (Or.inl rfl)
      rcases h with rfl | h
      · have : k a < k u := (hr a u).1 (by simpa using hc)
        exact ⟨w, hw, hle.trans this.le⟩
      · rcases List.mem_cons.1 h with rfl | h
        · exact ⟨w, hw, hle⟩
        · exact ih _ u (Or.inr h)
    · have e : pick r b (a :: l) = pick r b l := by
        simp only [pick, List.foldl_cons, hc]
        rfl
      rw [e]
      rcases h with h | h
      · exact ih b u (Or.inl h)
      · rcases List.mem_cons.1 h with rfl | h
        · cases b with
          | none => simp at hc
          | some v =>
            have hv : ¬ k u < k v := fun h => hc (by simpa using (hr u v).2 h)
            obtain ⟨w, hw, hle⟩ := ih (some v) v (Or.inl rfl)
            exact ⟨w, hw, hle.trans (not_lt.1 hv)⟩
        · exact ih b u (Or.inr h)

/-! ## The value of a branch -/

/-- An optional integer as a value, with `⊥` for `none`. -/
def vB (o : Option ℤ) : WithBot ℤ := o

theorem vB_none : vB none = ⊥ := rfl

theorem vB_some (z : ℤ) : vB (some z) = (z : WithBot ℤ) := rfl

theorem vB_inj {a b : Option ℤ} : vB a = vB b ↔ a = b := Iff.rfl

theorem vB_le {a b : Option ℤ} (hb : b.isSome) (h : a.getD 0 ≤ b.getD 0) : vB a ≤ vB b := by
  cases b with
  | none => cases hb
  | some b =>
    cases a with
    | none => exact bot_le
    | some a => exact WithBot.coe_le_coe.2 h

/-- The data of a graph and a set of deleted edges. -/
abbrev dat (G : SimpleGraph (Fin n)) (F : Finset (Sym2 (Fin n))) : Data :=
  (Unary.mk n, adjTable G, pairTable F)

theorem vB_optW (hG : IsPEO G) (pq : ℕ × ℕ) {w : Wit} {P N : Finset (Fin n)}
    (hP : inV (dat G F) w = mask P) (hN : outV (dat G F) w = mask N) :
    vB (optW (dat G F) pq w) = opt G pq.1 pq.2 P N := by
  unfold optW
  rw [hP, hN]
  exact optAlg_spec hG _ _ _ _

theorem vB_valW (hG : IsPEO G) (pq : ℕ × ℕ) {w : Wit}
    {b : Finset (Sym2 (Fin n)) × Finset (Sym2 (Fin n)) × Option (Fin n × Fin n)}
    (h1 : inV (dat G F) w = mask (forcedIn G b.1 b.2.1 b.2.2))
    (h2 : outV (dat G F) w = mask (forcedOut b.1 b.2.2))
    (h3 : phiT (dat G F) w.1 = phi G b.1 b.2.1) :
    vB (valW (dat G F) pq w) = branchVal G pq.1 pq.2 b := by
  unfold valW branchVal
  rw [← vB_optW hG pq h1 h2, h3]
  cases optW (dat G F) pq w with
  | none => exact (WithBot.bot_add _).symm
  | some z =>
    change ((z + ((pq.1 * phi G b.1 b.2.1 : ℕ) : ℤ) : ℤ) : WithBot ℤ) = _
    rw [Nat.cast_mul]
    exact WithBot.coe_add _ _

theorem valO_some {x : Data} {e : (ℕ × ℕ) × Option Wit} {w : Wit} (h : e.2 = some w) :
    valO x e = valW x e.1 w := by
  obtain ⟨k, o⟩ := e
  cases h
  rfl

theorem valO_none {x : Data} {e : (ℕ × ℕ) × Option Wit} (h : e.2 = none) : valO x e = none := by
  obtain ⟨k, o⟩ := e
  cases h
  rfl

/-! ## The table after the codes of `L` -/

/-- A branch stored in the entry belongs to some code and has a value, and the value of the entry
(`⊥` for `none`) is at least the value of every branch of a code in `L`. -/
def Best (x : Data) (L : List ℕ) (e : (ℕ × ℕ) × Option Wit) : Prop :=
  (∀ w, e.2 = some w → (∃ c, w ∈ cands x c) ∧ (valW x e.1 w).isSome) ∧
    ∀ c ∈ L, ∀ w ∈ cands x c, vB (valW x e.1 w) ≤ vB (valO x e)

theorem run_append (x : Data) (L : List ℕ) (c : ℕ) : run x (L ++ [c]) = stepT x c (run x L) := by
  simp [run]

theorem best_run (x : Data) (L : List ℕ) : ∀ e ∈ run x L, Best x L e := by
  induction L using List.reverseRecOn with
  | nil =>
    intro e he
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 he
    exact ⟨fun w hw => (by cases hw), fun c hc => (by cases hc)⟩
  | append_singleton L c ih =>
    intro e he
    rw [run_append] at he
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
    obtain ⟨g1, g2⟩ := ih y hy
    have hr : ∀ a b, better x y.1 a b = true ↔
        -(valW x y.1 a).getD 0 < -(valW x y.1 b).getD 0 := by
      intro a b
      rw [better, decide_eq_true_iff, neg_lt_neg_iff]
    have k1 : ∀ w, pick (better x y.1) y.2 (good x y.1 c) = some w →
        (∃ c, w ∈ cands x c) ∧ (valW x y.1 w).isSome := by
      intro w hw
      rcases pick_mem _ _ _ hw with hw | hw
      · exact g1 w hw
      · have hw := List.mem_filter.1 hw
        exact ⟨⟨c, hw.1⟩, hw.2⟩
    have k2 : ∀ u, y.2 = some u ∨ u ∈ good x y.1 c →
        vB (valW x y.1 u) ≤ vB (valO x (y.1, pick (better x y.1) y.2 (good x y.1 c))) := by
      intro u hu
      obtain ⟨w, hw, hle⟩ := pick_le hr (good x y.1 c) y.2 u hu
      rw [valO_some (e := (y.1, pick (better x y.1) y.2 (good x y.1 c))) hw]
      exact vB_le (k1 w hw).2 (neg_le_neg_iff.1 hle)
    refine ⟨k1, fun c' hc' w hw => ?_⟩
    rcases List.mem_append.1 hc' with hc' | hc'
    · refine (g2 c' hc' w hw).trans ?_
      cases h : y.2 with
      | none => rw [valO_none h]; exact bot_le
      | some u => rw [valO_some h, ← h]; exact k2 u (Or.inl h)
    · rw [List.mem_singleton.1 hc'] at hw
      cases h : valW x y.1 w with
      | none => exact bot_le
      | some z =>
        rw [← h]
        exact k2 w (Or.inr (List.mem_filter.2 ⟨hw, by rw [h]; rfl⟩))

theorem map_fst_stepT (x : Data) (c : ℕ) (t : Tbl) :
    (stepT x c t).map Prod.fst = t.map Prod.fst := by simp [stepT]

theorem keys_run (x : Data) (L : List ℕ) :
    (run x L).map Prod.fst = (1, 1) :: gridL x.1.val := by
  induction L using List.reverseRecOn with
  | nil => simp [run, initT, Function.comp_def]
  | append_singleton L c ih => rw [run_append, map_fst_stepT, ih]

/-- After all codes every entry has the value of the best cut of `G - F`. -/
theorem vB_valO (hG : IsPEO G) (hF : (F : Set (Sym2 (Fin n))) ⊆ G.edgeSet) {L : List ℕ}
    (hL : ∀ c < 3 ^ F.card, c ∈ L) {e : (ℕ × ℕ) × Option Wit} (he : e ∈ run (dat G F) L) :
    vB (valO (dat G F) e) = optCut (del G F) e.1.1 e.1.2 := by
  obtain ⟨g1, g2⟩ := best_run _ L e he
  rw [optCut_del hG hF]
  refine le_antisymm ?_ (Finset.sup_le fun b hb => ?_)
  · cases h : e.2 with
    | none => rw [valO_none h]; exact bot_le
    | some w =>
      obtain ⟨⟨c, hc⟩, -⟩ := g1 w h
      obtain ⟨b, hb, h1, h2, h3⟩ := wit_sound hc
      rw [valO_some h, vB_valW hG e.1 h1 h2 h3]
      exact Finset.le_sup hb
  · obtain ⟨c, hc, w, hw, h1, h2, h3⟩ := wit_complete hF hb
    rw [← vB_valW hG e.1 h1 h2 h3]
    exact g2 c (hL c hc) w hw

/-! ## Reading off the toughness -/

theorem mem_gridL {pq : ℕ × ℕ} : pq ∈ gridL n ↔ pq ∈ grid n := by
  obtain ⟨p, q⟩ := pq
  simp only [gridL, grid, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq,
    Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨a, ha, b, hb, rfl, rfl⟩
    omega
  · rintro ⟨h1, h2, h3⟩
    exact ⟨p, h1, q - 1, by omega, rfl, by omega⟩

theorem nonneg_iff (o : Option ℤ) :
    (o.toList.any fun v => decide (0 ≤ v)) = true ↔ (0 : WithBot ℤ) ≤ vB o := by
  cases o with
  | none => simp [vB_none]
  | some z => simp [vB_some]

theorem bestE_none (hG : IsPEO G) (hF : (F : Set (Sym2 (Fin n))) ⊆ G.edgeSet) {L : List ℕ}
    (hL : ∀ c < 3 ^ F.card, c ∈ L) (h : bestE (dat G F) (run (dat G F) L) = none) :
    tau (del G F) = ⊤ := by
  classical
  rw [tau_eq_grid, Finset.filter_false_of_mem, Finset.inf_empty]
  intro pq hpq h0
  have h1 : pq ∈ (run (dat G F) L).tail.map Prod.fst := by
    rw [List.map_tail, keys_run]
    exact mem_gridL.2 hpq
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 h1
  obtain ⟨w, hw, -⟩ := pick_le
    (r := fun a b : (ℕ × ℕ) × Option Wit => decide (rat a.1 < rat b.1)) (k := fun a => rat a.1)
    (fun a b => decide_eq_true_iff)
    ((run (dat G F) L).tail.filter fun e =>
      (valO (dat G F) e).toList.any fun v => decide (0 ≤ v)) none e
    (Or.inr (List.mem_filter.2 ⟨he, (nonneg_iff _).2 (by
      rw [vB_valO hG hF hL (List.mem_of_mem_tail he)]; exact h0)⟩))
  rw [bestE, hw] at h
  cases h

theorem bestE_some (hG : IsPEO G) (hF : (F : Set (Sym2 (Fin n))) ⊆ G.edgeSet) {L : List ℕ}
    (hL : ∀ c < 3 ^ F.card, c ∈ L) {e : (ℕ × ℕ) × Option Wit}
    (h : bestE (dat G F) (run (dat G F) L) = some e) :
    e ∈ run (dat G F) L ∧ 0 < e.1.2 ∧ (0 : WithBot ℤ) ≤ vB (valO (dat G F) e) ∧
      tau (del G F) = ((rat e.1 : ℚ) : WithTop ℚ) := by
  classical
  have h1 := (pick_mem _ _ _ h).resolve_left (by simp)
  obtain ⟨h2, h3⟩ := List.mem_filter.1 h1
  have h3 := (nonneg_iff _).1 h3
  have h4 : e.1 ∈ grid n := by
    refine mem_gridL.1 ?_
    have := List.mem_map_of_mem (f := Prod.fst) h2
    rwa [List.map_tail, keys_run] at this
  have h5 := List.mem_of_mem_tail h2
  refine ⟨h5, ?_, h3, ?_⟩
  · have := (Finset.mem_Icc.1 (Finset.mem_product.1 h4).2).1
    omega
  · rw [tau_eq_grid]
    refine le_antisymm ?_ (Finset.le_inf fun pq hpq => ?_)
    · refine Finset.inf_le (f := fun pq : ℕ × ℕ => (((pq.1 : ℚ) / pq.2 : ℚ) : WithTop ℚ))
        (Finset.mem_filter.2 ⟨h4, ?_⟩)
      rw [← vB_valO hG hF hL h5]
      exact h3
    · obtain ⟨hpq, h0⟩ := Finset.mem_filter.1 hpq
      have h6 : pq ∈ (run (dat G F) L).tail.map Prod.fst := by
        rw [List.map_tail, keys_run]
        exact mem_gridL.2 hpq
      obtain ⟨e', he, rfl⟩ := List.mem_map.1 h6
      obtain ⟨w, hw, hle⟩ := pick_le
        (r := fun a b : (ℕ × ℕ) × Option Wit => decide (rat a.1 < rat b.1))
        (k := fun a => rat a.1) (fun a b => decide_eq_true_iff)
        ((run (dat G F) L).tail.filter fun e =>
          (valO (dat G F) e).toList.any fun v => decide (0 ≤ v)) none e'
        (Or.inr (List.mem_filter.2 ⟨he, (nonneg_iff _).2 (by
          rw [vB_valO hG hF hL (List.mem_of_mem_tail he)]; exact h0)⟩))
      rw [bestE, hw] at h
      cases h
      exact WithTop.coe_le_coe.2 hle

/-! ## Rebuilding a cut -/

theorem set_mask (S : Finset (Fin n)) (v : Fin n) :
    (mask S).set v true = mask (insert v S) := by
  refine List.ext_getElem (by simp [mask]) fun i h1 h2 => ?_
  have hi : i < n := by simpa [mask] using h2
  rw [Bool.eq_iff_iff]
  by_cases h : (v : ℕ) = i
  · subst h
    simp [mask]
  · have h' : (⟨i, hi⟩ : Fin n) ≠ v := fun e => h (by rw [← e])
    simp [mask, h, h']

/-- The self-reduction keeps the best objective and decides the vertices one by one. -/
theorem reduce_inv (hG : IsPEO G) (pq : ℕ × ℕ) {z : Option ℤ} {P N : Finset (Fin n)}
    (hPN : Disjoint P N) (hz : opt G pq.1 pq.2 P N = vB z) :
    ∀ i ≤ n, ∃ P' N' : Finset (Fin n),
      (List.range i).foldl (redStep (dat G F) pq z) (mask P, mask N) = (mask P', mask N') ∧
      Disjoint P' N' ∧ opt G pq.1 pq.2 P' N' = vB z ∧ P ⊆ P' ∧ N ⊆ N' ∧
      ∀ v : Fin n, (v : ℕ) < i → v ∈ P' ∨ v ∈ N' := by
  intro i
  induction i with
  | zero => exact fun _ => ⟨P, N, rfl, hPN, hz, subset_rfl, subset_rfl, fun v hv => by omega⟩
  | succ i ih =>
    intro hi
    obtain ⟨P', N', h1, h2, h3, h4, h5, h6⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, h1, List.foldl_cons, List.foldl_nil]
    set v : Fin n := ⟨i, hi⟩ with hv
    have hlt : ∀ u : Fin n, (u : ℕ) < i + 1 → u = v ∨ (u : ℕ) < i := by
      intro u hu
      by_cases h : (u : ℕ) = i
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (by omega)
    have e1 : ((mask P').getD i false || (mask N').getD i false) = true ↔ v ∈ P' ∨ v ∈ N' := by
      rw [Bool.or_eq_true]
      exact or_congr (Algo.getD_mask P' v) (Algo.getD_mask N' v)
    by_cases h : v ∈ P' ∨ v ∈ N'
    · refine ⟨P', N', by rw [redStep, ite_eq_left (e1.2 h)], h2, h3, h4, h5, fun u hu => ?_⟩
      rcases hlt u hu with rfl | hu
      · exact h
      · exact h6 u hu
    · have hn := not_or.1 h
      have e2 : (mask P').set i true = mask (insert v P') := set_mask P' v
      have e3 : (mask N').set i true = mask (insert v N') := set_mask N' v
      have e4 : optAlg ((dat G F).1, (dat G F).2.1, pq.1, pq.2, (mask P').set i true, mask N') = z ↔
          opt G pq.1 pq.2 (insert v P') N' = vB z := by
        rw [e2, ← vB_inj]
        exact iff_of_eq (congrArg (· = vB z) (optAlg_spec hG pq.1 pq.2 (insert v P') N'))
      rw [redStep, ite_eq_right (fun h' => h (e1.1 h'))]
      by_cases hc : opt G pq.1 pq.2 (insert v P') N' = vB z
      · refine ⟨insert v P', N', by rw [ite_eq_left (e4.2 hc)]; simp only [e2], ?_, hc,
          h4.trans (Finset.subset_insert _ _), h5, fun u hu => ?_⟩
        · exact Finset.disjoint_insert_left.2 ⟨hn.2, h2⟩
        · rcases hlt u hu with rfl | hu
          · exact Or.inl (Finset.mem_insert_self _ _)
          · exact (h6 u hu).imp_left Finset.mem_insert_of_mem
      · refine ⟨P', insert v N', by
          rw [ite_eq_right (fun h' => hc (e4.1 h'))]; simp only [e3], ?_, ?_, h4,
          h5.trans (Finset.subset_insert _ _), fun u hu => ?_⟩
        · exact Finset.disjoint_insert_right.2 ⟨hn.1, h2⟩
        · have := opt_insert G pq.1 pq.2 (P := P') (N := N') (x := v)
          rw [h3] at this
          rcases max_choice (opt G pq.1 pq.2 (insert v P') N')
            (opt G pq.1 pq.2 P' (insert v N')) with h' | h'
          · exact absurd (h'.symm.trans this.symm) hc
          · exact h'.symm.trans this.symm
        · rcases hlt u hu with rfl | hu
          · exact Or.inr (Finset.mem_insert_self _ _)
          · exact (h6 u hu).imp_right Finset.mem_insert_of_mem

theorem reduce_spec (hG : IsPEO G) (pq : ℕ × ℕ) {w : Wit} {P N : Finset (Fin n)}
    (hP : inV (dat G F) w = mask P) (hN : outV (dat G F) w = mask N)
    (hw : optW (dat G F) pq w ≠ none) :
    ∃ S : Finset (Fin n), reduce (dat G F) pq w = mask S ∧ P ⊆ S ∧ Disjoint S N ∧
      ((obj G pq.1 pq.2 S : ℤ) : WithBot ℤ) = vB (optW (dat G F) pq w) := by
  have hz := vB_optW hG pq hP hN
  have hPN : Disjoint P N := by
    by_contra h
    exact hw (vB_inj.1 (hz.trans (Algo.opt_eq_bot G pq.1 pq.2 h)))
  obtain ⟨P', N', h1, h2, h3, h4, h5, h6⟩ := reduce_inv (F := F) hG pq hPN hz.symm n le_rfl
  refine ⟨P', ?_, h4, h2.mono_right h5, ?_⟩
  · unfold reduce
    rw [hP, hN]
    exact congrArg Prod.fst h1
  · rw [← h3, opt_full G pq.1 pq.2 h2 fun v => h6 v v.2]

/-- The set rebuilt from the best entry is an optimal cut. -/
theorem optimalCut_reduce (hG : IsPEO G) (hF : (F : Set (Sym2 (Fin n))) ⊆ G.edgeSet) {L : List ℕ}
    (hL : ∀ c < 3 ^ F.card, c ∈ L) {e : (ℕ × ℕ) × Option Wit}
    (h : bestE (dat G F) (run (dat G F) L) = some e) :
    ∃ S : Finset (Fin n), OptimalCut (del G F) (some S) ∧
      reduce (dat G F) e.1 (e.2.getD (0, none)) = mask S := by
  obtain ⟨h1, h2, h3, h4⟩ := bestE_some hG hF hL h
  obtain ⟨g1, -⟩ := best_run _ L e h1
  cases hw : e.2 with
  | none =>
    rw [valO_none hw, vB_none] at h3
    exact absurd h3 (by simp)
  | some w =>
    obtain ⟨⟨c, hc⟩, hs⟩ := g1 w hw
    obtain ⟨b, hb, b1, b2, b3⟩ := wit_sound hc
    have hne : optW (dat G F) e.1 w ≠ none := by
      intro h0
      rw [valW, h0] at hs
      cases hs
    obtain ⟨S, s1, s2, s3, s4⟩ := reduce_spec hG e.1 b1 b2 hne
    obtain ⟨c1, c2⟩ := branch_cut hG hF hb s2 s3 e.1.1 e.1.2
    refine ⟨S, optimalCut_of h2 c1 ?_ h4, s1⟩
    rw [valO_some hw, vB_valW hG e.1 b1 b2 b3, branchVal, ← vB_optW hG e.1 b1 b2, ← s4,
      ← WithBot.coe_add] at h3
    have h5 : (0 : ℤ) ≤ obj G e.1.1 e.1.2 S + e.1.1 * phi G b.1 b.2.1 := WithBot.coe_le_coe.1 h3
    have h6 := h5.trans c2
    unfold obj at h6
    omega

/-- The answers for a graph whose vertex order is a perfect elimination order. -/
theorem run_core (hG : IsPEO G) (hF : (F : Set (Sym2 (Fin n))) ⊆ G.edgeSet) (L : List ℕ)
    (hL : ∀ c < 3 ^ F.card, c ∈ L) (o : List ℕ) :
    scO (dat G F) (run (dat G F) L) = sc (del G F) ∧
      tauO (dat G F) (run (dat G F) L) = tau (del G F) ∧
      ∃ S : Option (Finset (Fin n)), OptimalCut (del G F) S ∧
        cutO (dat G F) o (run (dat G F) L) = S.map fun S => unperm n o (mask S) := by
  refine ⟨?_, ?_⟩
  · have hk := keys_run (dat G F) L
    have hb := fun e he => vB_valO hG hF hL (e := e) he
    unfold scO
    cases ht : run (dat G F) L with
    | nil => rw [ht] at hk; cases hk
    | cons e t =>
      rw [ht, List.map_cons, List.cons.injEq] at hk
      have h1 := hb e (by rw [ht]; exact List.mem_cons_self)
      rw [hk.1] at h1
      exact h1.trans (sc_eq_optCut _).symm
  · unfold tauO cutO
    cases h : bestE (dat G F) (run (dat G F) L) with
    | none =>
      have h1 := bestE_none hG hF hL h
      exact ⟨h1.symm, none, h1, rfl⟩
    | some e =>
      obtain ⟨-, -, -, h1⟩ := bestE_some hG hF hL h
      obtain ⟨S, hS, h2⟩ := optimalCut_reduce hG hF hL h
      refine ⟨h1.symm, some S, hS, ?_⟩
      simp only [Option.map_some, h2]

/-! ## Relabelling -/

theorem perm_table (σ : Fin n ≃ Fin n) (M : List (List Bool)) {p : Fin n → Fin n → Prop}
    {_ : ∀ i j, Decidable (p i j)} (h : ∀ i j, ent M (σ.symm i) (σ.symm j) = true ↔ p i j) :
    perm ((List.finRange n).map fun i => ((σ.symm i : Fin n) : ℕ)) M =
      (List.finRange n).map fun i => (List.finRange n).map fun j => decide (p i j) := by
  unfold perm
  rw [List.map_map]
  refine List.map_congr_left fun i _ => ?_
  rw [Function.comp_apply, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  rw [Function.comp_apply, Bool.eq_iff_iff, h i j, decide_eq_true_iff]

theorem rel_eq {σ : Fin n ≃ Fin n}
    (hσ : ord (dat G F) = (List.finRange n).map fun i => ((σ.symm i : Fin n) : ℕ)) :
    rel (dat G F) = dat (G.map σ.toEmbedding) (F.image (Sym2.map σ)) := by
  classical
  unfold rel
  rw [hσ]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · refine perm_table σ _ fun i j => ?_
    refine (Algo.adj_adjTable G (σ.symm i) (σ.symm j)).trans ?_
    have := SimpleGraph.map_adj_apply (G := G) (f := σ.toEmbedding) (a := σ.symm i)
      (b := σ.symm j)
    simpa using this.symm
  · refine perm_table σ _ fun i j => ?_
    have h1 : ent (pairTable F) (σ.symm i) (σ.symm j) = true ↔ s(σ.symm i, σ.symm j) ∈ F := by
      simp only [ent, pairTable, Algo.getD_finRange_map, decide_eq_true_eq]
    rw [h1, Finset.mem_image]
    constructor
    · exact fun h => ⟨_, h, by simp⟩
    · rintro ⟨e, he, h⟩
      have : e = s(σ.symm i, σ.symm j) := by
        refine Sym2.map.injective σ.injective ?_
        rw [h]
        simp
      rwa [← this]

theorem unperm_eq (σ : Fin n ≃ Fin n) (S : Finset (Fin n)) :
    unperm n ((List.finRange n).map fun i => ((σ.symm i : Fin n) : ℕ)) (mask S) =
      mask (S.map σ.symm.toEmbedding) := by
  unfold unperm vec
  refine List.ext_getElem (by simp [mask]) fun v h1 h2 => ?_
  have hv : v < n := by simpa using h1
  rw [Bool.eq_iff_iff, List.getElem_map, List.getElem_range, List.any_eq_true]
  have e : (mask (S.map σ.symm.toEmbedding))[v] = true ↔
      (⟨v, hv⟩ : Fin n) ∈ S.map σ.symm.toEmbedding := by simp [mask]
  rw [e, Finset.mem_map]
  constructor
  · rintro ⟨i, hi, h⟩
    have hi := List.mem_range.1 hi
    rw [Bool.and_eq_true, decide_eq_true_iff] at h
    have h3 := Algo.getD_finRange_map (fun i => ((σ.symm i : Fin n) : ℕ)) 0 ⟨i, hi⟩
    exact ⟨⟨i, hi⟩, (Algo.getD_mask S ⟨i, hi⟩).1 h.2, Fin.ext (h3.symm.trans h.1)⟩
  · rintro ⟨i, hi, h⟩
    refine ⟨i, List.mem_range.2 i.2, ?_⟩
    rw [Bool.and_eq_true, decide_eq_true_iff]
    exact ⟨(Algo.getD_finRange_map (fun i => ((σ.symm i : Fin n) : ℕ)) 0 i).trans
      (congrArg Fin.val h), (Algo.getD_mask S i).2 hi⟩

/-- The program is correct: after all codes it reads off the scattering number, the toughness and
an optimal cut of `G - F`. -/
theorem run_spec {n : ℕ} {G : SimpleGraph (Fin n)} {F : Finset (Sym2 (Fin n))} (hG : Chordal G)
    (hF : (F : Set (Sym2 (Fin n))) ⊆ G.edgeSet) (L : List ℕ) (hL : ∀ c < 3 ^ F.card, c ∈ L) :
    scO (rel (Unary.mk n, adjTable G, pairTable F))
        (run (rel (Unary.mk n, adjTable G, pairTable F)) L) = sc (del G F) ∧
      tauO (rel (Unary.mk n, adjTable G, pairTable F))
        (run (rel (Unary.mk n, adjTable G, pairTable F)) L) = tau (del G F) ∧
      ∃ S : Option (Finset (Fin n)), OptimalCut (del G F) S ∧
        cutO (rel (Unary.mk n, adjTable G, pairTable F))
          (ord (Unary.mk n, adjTable G, pairTable F))
          (run (rel (Unary.mk n, adjTable G, pairTable F)) L) = S.map mask := by
  obtain ⟨σ, h1, h2⟩ := peoOrder_spec hG
  have ho : ord (dat G F) = (List.finRange n).map fun i => ((σ.symm i : Fin n) : ℕ) := h1
  have hc : (F.image (Sym2.map σ)).card = F.card :=
    Finset.card_image_of_injective _ (Sym2.map.injective σ.injective)
  obtain ⟨g1, g2, S, g3, g4⟩ := run_core h2 ((image_subset_edgeSet_map G σ F).2 hF) L
    (by rw [hc]; exact hL) (ord (dat G F))
  rw [del_map] at g1 g2 g3
  rw [sc_map] at g1
  rw [tau_map] at g2
  rw [← rel_eq ho] at g1 g2 g4
  refine ⟨g1, g2, S.map (Finset.map σ.symm.toEmbedding), ?_, ?_⟩
  · refine (optimalCut_map (del G F) σ _).1 ?_
    convert g3 using 1
    cases S with
    | none => rfl
    | some S =>
      simp only [Option.map_some, Option.some.injEq]
      ext v
      simp
  · refine g4.trans ?_
    rw [ho, Option.map_map]
    exact congrArg (S.map ·) (funext fun S => unperm_eq σ S)

end ChordalToughnessUnderEdgeDeletions.Solver
