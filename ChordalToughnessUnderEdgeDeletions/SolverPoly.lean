/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChordalToughnessUnderEdgeDeletions.SolverCore

/-! # Polynomial time for one code and for the run on three codes

Every function of the program is a composition of list operations, arithmetic and the black boxes
`compsAlg`, `optAlg` and `peoOrder`. -/
@[expose] public section
noncomputable section
namespace ChordalToughnessUnderEdgeDeletions.Solver

variable {α β : Type*} [Enc α] [Enc β] {x : α → Data} {n : α → Unary}
  {T M D A : α → List (List Bool)} {i j c v : α → ℕ} {pq e : α → ℕ × ℕ} {w u : α → Wit}
  {t : α → Tbl}

/-! ## Tables -/

@[fun_prop]
theorem ent_poly (hT : PolyTime T) (hi : PolyTime i) (hj : PolyTime j) :
    PolyTime fun a => ent (T a) (i a) (j a) := by
  unfold ent; fun_prop

theorem vec_poly {g : α → ℕ → Bool} (hn : PolyTime n)
    (hg : PolyTime fun p : α × ℕ => g p.1 p.2) : PolyTime fun a => vec (n a).val (g a) :=
  PolyTime.map (f := g) (hl := hn.range) (hf := hg)

theorem tab_poly {f : α → ℕ → ℕ → Bool} (hn : PolyTime n)
    (hf : PolyTime fun p : α × ℕ × ℕ => f p.1 p.2.1 p.2.2) :
    PolyTime fun a => tab (n a).val (f a) := by
  unfold tab
  refine PolyTime.map (f := fun a i => (List.range (n a).val).map fun j => f a i j) (hf := ?_)
    (hl := by fun_prop)
  exact PolyTime.map (f := fun (p : α × ℕ) j => f p.1 p.2 j)
    (hf := hf.comp' (f := fun p : (α × ℕ) × ℕ => (p.1.1, p.1.2, p.2)) (by fun_prop))
    (hl := by fun_prop)

/-! ## Codes -/

@[fun_prop]
theorem edges_poly (hx : PolyTime x) : PolyTime fun a => edges (x a) := by
  unfold edges
  exact PolyTime.filter (p := fun a (e : ℕ × ℕ) => decide (e.1 < e.2) && ent (x a).2.2 e.1 e.2)
    (hl := hx.fst.pairs) (hp := (PolyTime.decide_lt PolyTime.id'.snd.fst PolyTime.id'.snd.snd).and
      (ent_poly (hx.comp' PolyTime.id'.fst).snd.snd PolyTime.id'.snd.fst PolyTime.id'.snd.snd))

@[fun_prop]
theorem labels_poly {l : α → List (ℕ × ℕ)} (hl : PolyTime l) (hc : PolyTime c) :
    PolyTime fun a => labels (l a) (c a) := by
  unfold labels
  refine PolyTime.snd (PolyTime.foldl
    (g := fun _ (s : ℕ × List ((ℕ × ℕ) × ℕ)) e => (s.1 / 3, (e, s.1 % 3) :: s.2))
    (i := fun a => (c a, [])) ?_ hl (by fun_prop) (.X + 20) fun a s e => ?_)
  · have h : PolyTime fun p : α × (ℕ × List ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ) =>
        (p.2.1.1 / 3, (p.2.2, p.2.1.1 % 3) :: p.2.1.2) := by fun_prop
    exact h
  have h1 := size_nat_mono (Nat.div_le_self s.1 3)
  have h2 := size_nat_le (s.1 % 3)
  have h3 : s.1 % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have h4 := size_prod s
  simp only [size_pair, size_cons, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_ofNat]
  rw [h4]
  omega

@[fun_prop]
theorem lab_poly {l : α → List ((ℕ × ℕ) × ℕ)} (hl : PolyTime l) (he : PolyTime e) :
    PolyTime fun a => lab (l a) (e a) := by
  unfold lab
  exact PolyTime.headD (PolyTime.map (f := fun _ (y : (ℕ × ℕ) × ℕ) => y.2)
    (hl := PolyTime.filter (p := fun a (y : (ℕ × ℕ) × ℕ) => decide (y.1 = e a)) hl
      (PolyTime.decide_eq PolyTime.id'.snd.fst (he.comp' PolyTime.id'.fst)))
    (hf := PolyTime.id'.snd.snd)) (PolyTime.const' 0)

@[fun_prop]
theorem dig_poly (hx : PolyTime x) (hc : PolyTime c) (hi : PolyTime i) (hj : PolyTime j) :
    PolyTime fun a => dig (x a) (c a) (i a) (j a) := by
  unfold dig; fun_prop

@[fun_prop]
theorem tabD_poly (hx : PolyTime x) (hc : PolyTime c) : PolyTime fun a => tabD (x a) (c a) := by
  unfold tabD
  refine tab_poly (n := fun a => (x a).1)
    (f := fun y a b => ent (x y).2.2 a b && decide (1 ≤ dig (x y) (c y) a b)) hx.fst ?_
  have h1 : PolyTime fun p : α × ℕ × ℕ => x p.1 := hx.comp' PolyTime.id'.fst
  exact (ent_poly h1.snd.snd PolyTime.id'.snd.fst PolyTime.id'.snd.snd).and
    (PolyTime.decide_le (PolyTime.const' 1) (dig_poly h1 (hc.comp' PolyTime.id'.fst)
      PolyTime.id'.snd.fst PolyTime.id'.snd.snd))

@[fun_prop]
theorem tabA_poly (hx : PolyTime x) (hc : PolyTime c) : PolyTime fun a => tabA (x a) (c a) := by
  unfold tabA
  refine tab_poly (n := fun a => (x a).1)
    (f := fun y a b => ent (x y).2.2 a b && decide (dig (x y) (c y) a b = 2)) hx.fst ?_
  have h1 : PolyTime fun p : α × ℕ × ℕ => x p.1 := hx.comp' PolyTime.id'.fst
  exact (ent_poly h1.snd.snd PolyTime.id'.snd.fst PolyTime.id'.snd.snd).and
    (PolyTime.decide_eq (dig_poly h1 (hc.comp' PolyTime.id'.fst)
      PolyTime.id'.snd.fst PolyTime.id'.snd.snd) (PolyTime.const' 2))

/-! ## The value of a branch -/

@[fun_prop]
theorem isEnd_poly (hn : PolyTime n) (hD : PolyTime D) (hv : PolyTime v) :
    PolyTime fun a => isEnd (n a).val (D a) (v a) := by
  unfold isEnd
  exact PolyTime.any (p := fun a (w : ℕ) => ent (D a) (v a) w) (hl := hn.range)
    (hp := ent_poly (hD.comp' PolyTime.id'.fst) (hv.comp' PolyTime.id'.fst) PolyTime.id'.snd)

@[fun_prop]
theorem delT_poly (hn : PolyTime n) (hM : PolyTime M) (hA : PolyTime A) :
    PolyTime fun a => delT (n a).val (M a) (A a) := by
  unfold delT
  exact tab_poly (f := fun y a b => ent (M y) a b && !ent (A y) a b) hn (by fun_prop)

@[fun_prop]
theorem phiT_poly (hx : PolyTime x) (hc : PolyTime c) : PolyTime fun a => phiT (x a) (c a) := by
  unfold phiT
  have h : PolyTime fun a => vec (x a).1.val fun v => !isEnd (x a).1.val (tabD (x a) (c a)) v :=
    vec_poly (n := fun a => (x a).1)
      (g := fun a v => !isEnd (x a).1.val (tabD (x a) (c a)) v) hx.fst (by fun_prop)
  exact (compsAlg_polyTime.comp' (hx.fst.pair ((delT_poly hx.fst hx.snd.fst
    (tabA_poly hx hc)).pair h))).sub (compsAlg_polyTime.comp' (hx.fst.pair (hx.snd.fst.pair h)))

@[fun_prop]
theorem inW_poly (hn : PolyTime n) (hM : PolyTime M) (hD : PolyTime D) (hA : PolyTime A)
    (hv : PolyTime v) : PolyTime fun a => inW (n a).val (M a) (D a) (A a) (v a) := by
  unfold inW
  exact PolyTime.any (p := fun a (e : ℕ × ℕ) => ent (A a) e.1 e.2 &&
    ((ent (M a) e.1 (v a) && !ent (D a) e.1 (v a)) &&
      (ent (M a) e.2 (v a) && !ent (D a) e.2 (v a)))) (hl := hn.pairs) (hp := by fun_prop)

@[fun_prop]
theorem inUp_poly {o : α → Option (ℕ × ℕ)} (hM : PolyTime M) (ho : PolyTime o)
    (hv : PolyTime v) : PolyTime fun a => inUp (M a) (o a) (v a) := by
  unfold inUp
  exact PolyTime.any (p := fun a (e : ℕ × ℕ) => (decide (e.1 < v a) && ent (M a) e.1 (v a)) ||
    (decide (e.2 < v a) && ent (M a) e.2 (v a))) (hl := by fun_prop) (hp := by fun_prop)

@[fun_prop]
theorem inV_poly (hx : PolyTime x) (hw : PolyTime w) : PolyTime fun a => inV (x a) (w a) := by
  unfold inV
  exact vec_poly (n := fun a => (x a).1) (g := fun a v =>
    inW (x a).1.val (x a).2.1 (tabD (x a) (w a).1) (tabA (x a) (w a).1) v ||
      inUp (x a).2.1 (w a).2 v) hx.fst (by fun_prop)

@[fun_prop]
theorem outV_poly (hx : PolyTime x) (hw : PolyTime w) : PolyTime fun a => outV (x a) (w a) := by
  unfold outV
  refine vec_poly (n := fun a => (x a).1) (g := fun a v =>
    isEnd (x a).1.val (tabD (x a) (w a).1) v ||
      (w a).2.toList.any fun e => decide (v = e.1) || decide (v = e.2)) hx.fst
    (PolyTime.or (by fun_prop) ?_)
  exact PolyTime.any (p := fun (p : α × ℕ) (e : ℕ × ℕ) => decide (p.2 = e.1) || decide (p.2 = e.2))
    (hl := by fun_prop) (hp := by fun_prop)

@[fun_prop]
theorem optW_poly (hx : PolyTime x) (hp : PolyTime pq) (hw : PolyTime w) :
    PolyTime fun a => optW (x a) (pq a) (w a) := by
  unfold optW
  exact optAlg_polyTime.comp' (by fun_prop)

@[fun_prop]
theorem valW_poly (hx : PolyTime x) (hp : PolyTime pq) (hw : PolyTime w) :
    PolyTime fun a => valW (x a) (pq a) (w a) := by
  unfold valW
  exact PolyTime.optionMap (f := fun a z => z + (((pq a).1 * phiT (x a) (w a).1 : ℕ) : ℤ))
    (by fun_prop) (by fun_prop)

/-! ## The best branches -/

@[fun_prop]
theorem cands_poly (hx : PolyTime x) (hc : PolyTime c) : PolyTime fun a => cands (x a) (c a) := by
  unfold cands
  refine PolyTime.ite (by fun_prop) (by fun_prop) ?_
  exact PolyTime.map (f := fun a (e : ℕ × ℕ) => (c a, some e))
    (hl := PolyTime.filter (p := fun _ (e : ℕ × ℕ) => decide (e.1 < e.2)) (hl := hx.fst.pairs)
      (hp := by fun_prop)) (hf := by fun_prop)

theorem pick_poly {r : α → β → β → Bool} {b : α → Option β} {l : α → List β}
    (hr : PolyTime fun p : α × β × β => r p.1 p.2.1 p.2.2) (hb : PolyTime b) (hl : PolyTime l) :
    PolyTime fun a => pick (r a) (b a) (l a) := by
  unfold pick
  refine PolyTime.foldl (g := fun a b w =>
    if (b.toList.all fun u => r a w u) = true then some w else b) ?_ hl hb (.X + 2) fun a s y => ?_
  · refine PolyTime.ite (PolyTime.decide_coe ?_) (by fun_prop) (by fun_prop)
    exact PolyTime.all (p := fun (p : α × Option β × β) u => r p.1 p.2.2 u) (hl := by fun_prop)
      (hp := hr.comp' (f := fun p : (α × Option β × β) × β => (p.1.1, p.1.2.2, p.2))
        (by fun_prop))
  · split
    · simp; omega
    · omega

@[fun_prop]
theorem better_poly (hx : PolyTime x) (hp : PolyTime pq) (hw : PolyTime w) (hu : PolyTime u) :
    PolyTime fun a => better (x a) (pq a) (w a) (u a) := by
  unfold better
  exact PolyTime.int_decide_lt ((valW_poly hx hp hu).optionGetD (PolyTime.const' 0))
    ((valW_poly hx hp hw).optionGetD (PolyTime.const' 0))

@[fun_prop]
theorem good_poly (hx : PolyTime x) (hp : PolyTime pq) (hc : PolyTime c) :
    PolyTime fun a => good (x a) (pq a) (c a) := by
  unfold good
  exact PolyTime.filter (p := fun a w => (valW (x a) (pq a) w).isSome) (hl := by fun_prop)
    (hp := by fun_prop)

@[fun_prop]
theorem stepT_poly (hx : PolyTime x) (hc : PolyTime c) (ht : PolyTime t) :
    PolyTime fun a => stepT (x a) (c a) (t a) := by
  unfold stepT
  refine PolyTime.map (f := fun a (e : (ℕ × ℕ) × Option Wit) =>
    (e.1, pick (better (x a) e.1) e.2 (good (x a) e.1 (c a)))) (hl := ht) (hf := ?_)
  exact PolyTime.pair (by fun_prop) (pick_poly
    (r := fun (p : α × (ℕ × ℕ) × Option Wit) => better (x p.1) p.2.1) (b := fun p => p.2.2)
    (l := fun p => good (x p.1) p.2.1 (c p.1))
    (better_poly ((hx.comp' PolyTime.id'.fst).comp' PolyTime.id'.fst) PolyTime.id'.fst.snd.fst
      PolyTime.id'.snd.fst PolyTime.id'.snd.snd) PolyTime.id'.snd.snd
    (good_poly (hx.comp' PolyTime.id'.fst) PolyTime.id'.snd.fst (hc.comp' PolyTime.id'.fst)))

@[fun_prop]
theorem gridL_poly (hn : PolyTime n) : PolyTime fun a => gridL (n a).val := by
  unfold gridL
  refine PolyTime.flatMap (f := fun a p => (List.range (n a).val).map fun q => (p, q + 1))
    (hl := PolyTime.range (u := fun a => ⟨(n a).val + 1⟩)
      (hn.mk_add (PolyTime.const' (Unary.mk 1)))) (hf := ?_)
  exact PolyTime.map (f := fun (p : α × ℕ) q => (p.2, q + 1)) (hf := by fun_prop)
    (hl := by fun_prop)

@[fun_prop]
theorem initT_poly (hn : PolyTime n) : PolyTime fun a => initT (n a).val := by
  unfold initT
  exact PolyTime.map (f := fun _ (e : ℕ × ℕ) => (e, (none : Option Wit)))
    (hl := by fun_prop) (hf := by fun_prop)

/-! ## Reading off the answers -/

@[fun_prop]
theorem valO_poly {f : α → (ℕ × ℕ) × Option Wit} (hx : PolyTime x) (hf : PolyTime f) :
    PolyTime fun a => valO (x a) (f a) := by
  refine (PolyTime.optionCase (o := fun a => (f a).2) (f := fun _ => (none : Option ℤ))
    (g := fun a (w : Wit) => valW (x a) (f a).1 w) hf.snd (PolyTime.const' _)
    (valW_poly (hx.comp' PolyTime.id'.fst) (hf.comp' PolyTime.id'.fst).fst
      PolyTime.id'.snd)).congr fun a => ?_
  unfold valO
  cases (f a).2 <;> rfl

@[fun_prop]
theorem scO_poly (hx : PolyTime x) (ht : PolyTime t) : PolyTime fun a => scO (x a) (t a) := by
  unfold scO; fun_prop

@[fun_prop]
theorem rat_poly (he : PolyTime e) : PolyTime fun a => rat (e a) := by
  unfold rat; fun_prop

@[fun_prop]
theorem bestE_poly (hx : PolyTime x) (ht : PolyTime t) : PolyTime fun a => bestE (x a) (t a) := by
  unfold bestE
  refine pick_poly (r := fun _ (a b : (ℕ × ℕ) × Option Wit) => decide (rat a.1 < rat b.1)) ?_
    (PolyTime.const' none)
    (PolyTime.filter (p := fun a (e : (ℕ × ℕ) × Option Wit) =>
      (valO (x a) e).toList.any fun v => decide (0 ≤ v)) (hl := ht.tail) (hp := ?_))
  · exact PolyTime.rat_decide_lt (rat_poly PolyTime.id'.snd.fst.fst)
      (rat_poly PolyTime.id'.snd.snd.fst)
  · exact PolyTime.any (p := fun _ (v : ℤ) => decide (0 ≤ v))
      (hl := (valO_poly (hx.comp' PolyTime.id'.fst) PolyTime.id'.snd).toList)
      (hp := PolyTime.int_decide_le (PolyTime.const' 0) PolyTime.id'.snd)

@[fun_prop]
theorem tauO_poly (hx : PolyTime x) (ht : PolyTime t) : PolyTime fun a => tauO (x a) (t a) := by
  unfold tauO
  exact PolyTime.optionMap (f := fun _ (e : (ℕ × ℕ) × Option Wit) => rat e.1)
    (bestE_poly hx ht) (rat_poly PolyTime.id'.snd.fst)

theorem size_set_le (l : List Bool) (b : Bool) : ∀ v, size (l.set v b) ≤ size l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro v
    cases v with
    | zero => simp
    | succ v => have := ih v; simp; omega

theorem redStep_poly {z : α → Option ℤ} {s : α → List Bool × List Bool} (hx : PolyTime x)
    (hp : PolyTime pq) (hz : PolyTime z) (hs : PolyTime s) (hv : PolyTime v) :
    PolyTime fun a => redStep (x a) (pq a) (z a) (s a) (v a) := by
  unfold redStep
  refine PolyTime.ite (PolyTime.decide_coe (by fun_prop)) hs (PolyTime.ite ?_ ?_ ?_)
  · exact PolyTime.decide_eq (optAlg_polyTime.comp' (by fun_prop)) hz
  · fun_prop
  · fun_prop

@[fun_prop]
theorem reduce_poly (hx : PolyTime x) (hp : PolyTime pq) (hw : PolyTime w) :
    PolyTime fun a => reduce (x a) (pq a) (w a) := by
  unfold reduce
  refine PolyTime.fst (PolyTime.foldl
    (g := fun a => redStep (x a) (pq a) (optW (x a) (pq a) (w a)))
    (redStep_poly (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
    (by fun_prop) (by fun_prop) 0 fun a s v => ?_)
  have h1 := size_set_le s.1 true v
  have h2 := size_set_le s.2 true v
  have h3 := size_prod s
  unfold redStep
  split
  · omega
  · split <;> simp only [size_pair, Polynomial.eval_zero] <;> omega

@[fun_prop]
theorem unperm_poly {o : α → List ℕ} {S : α → List Bool} (hn : PolyTime n) (ho : PolyTime o)
    (hS : PolyTime S) : PolyTime fun a => unperm (n a).val (o a) (S a) := by
  unfold unperm
  refine vec_poly (g := fun a v => (List.range (n a).val).any fun i =>
    decide ((o a).getD i 0 = v) && (S a).getD i false) hn ?_
  exact PolyTime.any (p := fun (p : α × ℕ) (i : ℕ) => decide ((o p.1).getD i 0 = p.2) &&
    (S p.1).getD i false) (hl := (hn.comp' PolyTime.id'.fst).range)
    (hp := (PolyTime.decide_eq (PolyTime.getD (ho.comp' PolyTime.id'.fst.fst) PolyTime.id'.snd
      (PolyTime.const' 0)) PolyTime.id'.fst.snd).and
      (PolyTime.getD (hS.comp' PolyTime.id'.fst.fst) PolyTime.id'.snd (PolyTime.const' false)))

@[fun_prop]
theorem cutO_poly {o : α → List ℕ} (hx : PolyTime x) (ho : PolyTime o) (ht : PolyTime t) :
    PolyTime fun a => cutO (x a) (o a) (t a) := by
  unfold cutO
  have h1 : PolyTime fun p : α × ((ℕ × ℕ) × Option Wit) => x p.1 := hx.comp' PolyTime.id'.fst
  exact PolyTime.optionMap
    (f := fun a (e : (ℕ × ℕ) × Option Wit) =>
      unperm (x a).1.val (o a) (reduce (x a) e.1 (e.2.getD (0, none))))
    (bestE_poly hx ht) (unperm_poly h1.fst (ho.comp' PolyTime.id'.fst)
      (reduce_poly h1 PolyTime.id'.snd.fst
        (PolyTime.optionGetD PolyTime.id'.snd.snd (PolyTime.const' _))))

/-! ## Relabelling -/

@[fun_prop]
theorem perm_poly {o : α → List ℕ} (ho : PolyTime o) (hM : PolyTime M) :
    PolyTime fun a => perm (o a) (M a) := by
  unfold perm
  refine PolyTime.map (f := fun a i => (o a).map fun j => ent (M a) i j) (hl := ho) (hf := ?_)
  exact PolyTime.map (f := fun (p : α × ℕ) j => ent (M p.1) p.2 j) (hl := by fun_prop)
    (hf := by fun_prop)

@[fun_prop]
theorem ord_poly (hx : PolyTime x) : PolyTime fun a => ord (x a) := by
  unfold ord
  exact peoOrder_polyTime.comp' (by fun_prop)

@[fun_prop]
theorem rel_poly (hx : PolyTime x) : PolyTime fun a => rel (x a) := by
  unfold rel; fun_prop

/-- Three codes are enough for at most one deleted edge. -/
theorem run_poly (hx : PolyTime x) : PolyTime fun a => run (x a) [0, 1, 2] := by
  unfold run
  simp only [List.foldl_cons, List.foldl_nil]
  exact stepT_poly hx (by fun_prop) (stepT_poly hx (by fun_prop) (stepT_poly hx (by fun_prop)
    (initT_poly hx.fst)))

end ChordalToughnessUnderEdgeDeletions.Solver
