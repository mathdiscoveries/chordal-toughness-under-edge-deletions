/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChordalToughnessUnderEdgeDeletions.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-! # Objects of the proof

The scaled objective `p · c(H - S) - q · |S|` and its maxima, perfect elimination orders, the
closure problems of the algorithm and its bonuses, and the branches over the deleted edges. All
of them are mathematical definitions; the algorithms that compute them are elsewhere. -/
@[expose] public section
namespace ChordalToughnessUnderEdgeDeletions

open Classical

variable {n : ℕ}

/-! ## The scaled objective -/

/-- `p · c(H - S) - q · |S|`, the objective at the ratio `t = p / q`, multiplied by `q`. -/
noncomputable def obj (H : SimpleGraph (Fin n)) (p q : ℕ) (S : Finset (Fin n)) : ℤ :=
  (p : ℤ) * comps H S - (q : ℤ) * S.card

/-- The largest objective over the sets `S` with `P ⊆ S` and `S ∩ N = ∅`, and `⊥` if there is
none. -/
noncomputable def opt (H : SimpleGraph (Fin n)) (p q : ℕ) (P N : Finset (Fin n)) : WithBot ℤ :=
  (Finset.univ.filter fun S => P ⊆ S ∧ Disjoint S N).sup fun S => ((obj H p q S : ℤ) : WithBot ℤ)

/-- The largest objective over the cuts of `H`, and `⊥` if `H` has no cut. -/
noncomputable def optCut (H : SimpleGraph (Fin n)) (p q : ℕ) : WithBot ℤ :=
  (Finset.univ.filter (IsCut H)).sup fun S => ((obj H p q S : ℤ) : WithBot ℤ)

/-- The pairs `(p, q)` with `0 ≤ p ≤ n` and `1 ≤ q ≤ n`. Every finite toughness of a graph on
`n` vertices is one of the ratios `p / q`. -/
def grid (n : ℕ) : Finset (ℕ × ℕ) := Finset.range (n + 1) ×ˢ Finset.Icc 1 n

/-! ## Perfect elimination orders -/

/-- The order of `Fin n` is a perfect elimination order of `G`: the later neighbours of every
vertex are pairwise adjacent. -/
def IsPEO (G : SimpleGraph (Fin n)) : Prop :=
  ∀ v u w : Fin n, v < u → v < w → u ≠ w → G.Adj v u → G.Adj v w → G.Adj u w

/-- The later neighbours of `v`. -/
noncomputable def up (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun u => v < u ∧ G.Adj v u

/-- The vertices `v < i` joined to `i` by a path through vertices `≤ i`. For a perfect
elimination order these are the strict descendants of `i` in the elimination tree. -/
noncomputable def desc (G : SimpleGraph (Fin n)) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun v =>
    ∃ h : v < i, (G.induce {w | w ≤ i}).Reachable ⟨v, h.le⟩ ⟨i, le_refl i⟩

/-! ## Closure problems and bonuses -/

/-- The selection problem: choose `U ⊆ W` with `P ∩ W ⊆ U` and `U ∩ N = ∅`; every `k ∈ K` with
`R k ⊆ U` earns `β k`, and every chosen vertex costs `q`. The value is the best total, and `⊥` if
no `U` is allowed. -/
noncomputable def clo (W K : Finset (Fin n)) (β : Fin n → ℕ) (R : Fin n → Finset (Fin n))
    (q : ℕ) (P N : Finset (Fin n)) : WithBot ℤ :=
  (W.powerset.filter fun U => P ∩ W ⊆ U ∧ Disjoint U N).sup fun U =>
    (((∑ k ∈ K.filter fun k => R k ⊆ U, (β k : ℤ)) - (q : ℤ) * U.card : ℤ) : WithBot ℤ)

/-- The bonus of vertex `i`, given the bonuses `b` of the earlier vertices. With `D` the strict
descendants of `i`, `x0` is the best value inside `D` when `i` stays and `x1` when `i` is
deleted (one vertex more to pay). The bonus is `0` for a vertex forced into `S`, `p` for a vertex
forced out of `S`, and `max 0 (p + x0 - max x0 x1)` otherwise. -/
noncomputable def bonusStep (G : SimpleGraph (Fin n)) (p q : ℕ) (P N : Finset (Fin n))
    (b : Fin n → ℕ) (i : Fin n) : ℕ :=
  if i ∈ P then 0 else
    if i ∈ N then p else
      let D := desc G i
      let x0 := WithBot.unbotD 0
        (clo D (D.filter fun k => i ∉ up G k) b (fun k => up G k ∩ D) q P N)
      let x1 := WithBot.unbotD 0 (clo D D b (fun k => up G k ∩ D) q P N) - (q : ℤ)
      ((p : ℤ) + x0 - max x0 x1).toNat

/-- All bonuses, computed in the order of the vertices. -/
noncomputable def bonus (G : SimpleGraph (Fin n)) (p q : ℕ) (P N : Finset (Fin n)) :
    Fin n → ℕ :=
  (List.finRange n).foldl (fun b i => Function.update b i (bonusStep G p q P N b i)) fun _ => 0

/-! ## Deleting the edges of `F` -/

/-- The ends of the edges of `D`. -/
noncomputable def ends (D : Finset (Sym2 (Fin n))) : Finset (Fin n) :=
  Finset.univ.filter fun v => ∃ e ∈ D, v ∈ e

/-- The common neighbours `w` of the ends of `e` such that no edge from `w` to an end of `e` is in
`D`. -/
noncomputable def wset (G : SimpleGraph (Fin n)) (D : Finset (Sym2 (Fin n))) (e : Sym2 (Fin n)) :
    Finset (Fin n) :=
  Finset.univ.filter fun w => ∀ v ∈ e, G.Adj v w ∧ s(v, w) ∉ D

/-- The number of extra components: `c(J - A) - c(J)` for the subgraph `J` of `G` induced on the
ends of `D`. -/
noncomputable def phi (G : SimpleGraph (Fin n)) (D A : Finset (Sym2 (Fin n))) : ℕ :=
  comps (del G A) (ends D)ᶜ - comps G (ends D)ᶜ

/-- The vertices a branch forces into `S`: the sets `wset` of the edges of `A`, and the later
neighbours of the two chosen vertices. -/
noncomputable def forcedIn (G : SimpleGraph (Fin n)) (D A : Finset (Sym2 (Fin n)))
    (pr : Option (Fin n × Fin n)) : Finset (Fin n) :=
  A.biUnion (wset G D) ∪
    match pr with
    | none => ∅
    | some xy => up G xy.1 ∪ up G xy.2

/-- The vertices a branch forces out of `S`: the ends of `D` and the two chosen vertices. -/
noncomputable def forcedOut (D : Finset (Sym2 (Fin n))) (pr : Option (Fin n × Fin n)) :
    Finset (Fin n) :=
  ends D ∪
    match pr with
    | none => ∅
    | some xy => {xy.1, xy.2}

/-- A branch: `A ⊆ D ⊆ F`; without chosen vertices when `phi ≥ 1`, and with two chosen vertices
`x < y` when `phi = 0`. -/
def ValidBranch (G : SimpleGraph (Fin n)) (F D A : Finset (Sym2 (Fin n)))
    (pr : Option (Fin n × Fin n)) : Prop :=
  A ⊆ D ∧ D ⊆ F ∧
    match pr with
    | none => 1 ≤ phi G D A
    | some xy => phi G D A = 0 ∧ xy.1 < xy.2

/-- All branches over `F`. -/
noncomputable def branches (G : SimpleGraph (Fin n)) (F : Finset (Sym2 (Fin n))) :
    Finset (Finset (Sym2 (Fin n)) × Finset (Sym2 (Fin n)) × Option (Fin n × Fin n)) :=
  (F.powerset ×ˢ F.powerset ×ˢ Finset.univ).filter fun b => ValidBranch G F b.1 b.2.1 b.2.2

/-- The value of a branch. -/
noncomputable def branchVal (G : SimpleGraph (Fin n)) (p q : ℕ)
    (b : Finset (Sym2 (Fin n)) × Finset (Sym2 (Fin n)) × Option (Fin n × Fin n)) : WithBot ℤ :=
  opt G p q (forcedIn G b.1 b.2.1 b.2.2) (forcedOut b.1 b.2.2) +
    (((p : ℤ) * phi G b.1 b.2.1 : ℤ) : WithBot ℤ)

/-! ## Data -/

/-- The adjacency table of a graph, one row of bits per vertex. -/
noncomputable def adjTable (G : SimpleGraph (Fin n)) : List (List Bool) :=
  (List.finRange n).map fun u => (List.finRange n).map fun v => decide (G.Adj u v)

/-- The table of the pairs in an edge set, one row of bits per vertex. -/
noncomputable def pairTable (F : Finset (Sym2 (Fin n))) : List (List Bool) :=
  (List.finRange n).map fun u => (List.finRange n).map fun v => decide (s(u, v) ∈ F)

/-- The `n` bits of a vertex set. -/
noncomputable def mask (S : Finset (Fin n)) : List Bool :=
  (List.finRange n).map fun v => decide (v ∈ S)

end ChordalToughnessUnderEdgeDeletions
