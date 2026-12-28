/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChordalToughnessUnderEdgeDeletions.Algo
public import ChordalToughnessUnderEdgeDeletions.Machine
public import ChordalToughnessUnderEdgeDeletions.Codec

/-! # The branch algorithm as a program

The data is `(n, M, T)`: the number of vertices in unary, the adjacency table of a graph whose
vertex order is a perfect elimination order, and the table of the deleted edges. A branch is coded
by a number `c`, whose base-3 digits say for each deleted edge whether it is outside `D`, in
`D \ A` or in `A`, and by the optional pair of chosen vertices. For every point `(p, q)` the table
keeps a best branch among those found so far that have a value, or `none` if there is none. -/
@[expose] public section
noncomputable section
namespace ChordalToughnessUnderEdgeDeletions.Solver

/-- The number of vertices, the adjacency table and the table of the deleted edges. -/
abbrev Data := Unary × List (List Bool) × List (List Bool)

/-- A coded branch: the code of `(D, A)` and the chosen vertices. -/
abbrev Wit := ℕ × Option (ℕ × ℕ)

/-- For every point `(p, q)`, a best branch among those found so far that have a value, or `none` if
there is none. -/
abbrev Tbl := List ((ℕ × ℕ) × Option Wit)

/-! ## Tables -/

/-- An entry of a table. -/
def ent (T : List (List Bool)) (i j : ℕ) : Bool := (T.getD i []).getD j false

/-- The `n × n` table of `f`. -/
def tab (n : ℕ) (f : ℕ → ℕ → Bool) : List (List Bool) :=
  (List.range n).map fun i => (List.range n).map fun j => f i j

/-- The `n` bits of `g`. -/
def vec (n : ℕ) (g : ℕ → Bool) : List Bool := (List.range n).map g

/-! ## Branch codes -/

/-- The deleted edges `(i, j)` with `i < j`. -/
def edges (x : Data) : List (ℕ × ℕ) :=
  (pairs x.1.val).filter fun e => decide (e.1 < e.2) && ent x.2.2 e.1 e.2

/-- The edges with the base-3 digits of `c`. -/
def labels (es : List (ℕ × ℕ)) (c : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  (es.foldl (fun s e => (s.1 / 3, (e, s.1 % 3) :: s.2)) (c, [])).2

/-- The label of `e`, and `0` if there is none. -/
def lab (l : List ((ℕ × ℕ) × ℕ)) (e : ℕ × ℕ) : ℕ :=
  ((l.filter fun y => decide (y.1 = e)).map fun y => y.2).headD 0

/-- The digit of the edge `ab` in the code `c`. -/
def dig (x : Data) (c a b : ℕ) : ℕ := lab (labels (edges x) c) (min a b, max a b)

/-- The table of `D`. -/
def tabD (x : Data) (c : ℕ) : List (List Bool) :=
  tab x.1.val fun a b => ent x.2.2 a b && decide (1 ≤ dig x c a b)

/-- The table of `A`. -/
def tabA (x : Data) (c : ℕ) : List (List Bool) :=
  tab x.1.val fun a b => ent x.2.2 a b && decide (dig x c a b = 2)

/-! ## The value of a branch -/

/-- `v` is an end of an edge of the table `D`. -/
def isEnd (n : ℕ) (D : List (List Bool)) (v : ℕ) : Bool := (List.range n).any fun w => ent D v w

/-- The table of the graph `M` without the edges of `A`. -/
def delT (n : ℕ) (M A : List (List Bool)) : List (List Bool) :=
  tab n fun a b => ent M a b && !ent A a b

/-- The number `phi` of a branch. -/
def phiT (x : Data) (c : ℕ) : ℕ :=
  compsAlg (x.1, delT x.1.val x.2.1 (tabA x c), vec x.1.val fun v => !isEnd x.1.val (tabD x c) v) -
    compsAlg (x.1, x.2.1, vec x.1.val fun v => !isEnd x.1.val (tabD x c) v)

/-- `v` is a common neighbour of the ends of some edge of `A`, along edges outside `D`. -/
def inW (n : ℕ) (M D A : List (List Bool)) (v : ℕ) : Bool :=
  (pairs n).any fun e => ent A e.1 e.2 && ((ent M e.1 v && !ent D e.1 v) &&
    (ent M e.2 v && !ent D e.2 v))

/-- `v` is a later neighbour of a chosen vertex. -/
def inUp (M : List (List Bool)) (o : Option (ℕ × ℕ)) (v : ℕ) : Bool :=
  o.toList.any fun e => (decide (e.1 < v) && ent M e.1 v) || (decide (e.2 < v) && ent M e.2 v)

/-- The vertices forced into `S`. -/
def inV (x : Data) (w : Wit) : List Bool :=
  vec x.1.val fun v => inW x.1.val x.2.1 (tabD x w.1) (tabA x w.1) v || inUp x.2.1 w.2 v

/-- The vertices forced out of `S`. -/
def outV (x : Data) (w : Wit) : List Bool :=
  vec x.1.val fun v => isEnd x.1.val (tabD x w.1) v ||
    w.2.toList.any fun e => decide (v = e.1) || decide (v = e.2)

/-- The best objective of the graph under the forced memberships of a branch. -/
def optW (x : Data) (pq : ℕ × ℕ) (w : Wit) : Option ℤ :=
  optAlg (x.1, x.2.1, pq.1, pq.2, inV x w, outV x w)

/-- The value of a branch. -/
def valW (x : Data) (pq : ℕ × ℕ) (w : Wit) : Option ℤ :=
  (optW x pq w).map fun z => z + ((pq.1 * phiT x w.1 : ℕ) : ℤ)

/-! ## The best branches -/

/-- The branches of the code `c`. -/
def cands (x : Data) (c : ℕ) : List Wit :=
  if 1 ≤ phiT x c then [(c, none)] else
    ((pairs x.1.val).filter fun e => decide (e.1 < e.2)).map fun e => (c, some e)

/-- Go through a list and keep the first best element; `r a b` says that `a` is better. -/
def pick {β : Type*} (r : β → β → Bool) (b : Option β) (l : List β) : Option β :=
  l.foldl (fun b w => if (b.toList.all fun u => r w u) = true then some w else b) b

/-- `w` has a larger value than `u`, with `0` read for a missing value. `stepT` compares only
branches that have a value. -/
def better (x : Data) (pq : ℕ × ℕ) (w u : Wit) : Bool :=
  decide ((valW x pq u).getD 0 < (valW x pq w).getD 0)

/-- The branches of the code `c` that have a value. -/
def good (x : Data) (pq : ℕ × ℕ) (c : ℕ) : List Wit :=
  (cands x c).filter fun w => (valW x pq w).isSome

/-- Evaluate the branches of the code `c` at every point. -/
def stepT (x : Data) (c : ℕ) (t : Tbl) : Tbl :=
  t.map fun e => (e.1, pick (better x e.1) e.2 (good x e.1 c))

/-- The pairs `(p, q)` of the grid. -/
def gridL (n : ℕ) : List (ℕ × ℕ) :=
  (List.range (n + 1)).flatMap fun p => (List.range n).map fun q => (p, q + 1)

/-- The table before the first code. The first point gives the scattering number. -/
def initT (n : ℕ) : Tbl := ((1, 1) :: gridL n).map fun e => (e, none)

/-! ## Reading off the answers -/

/-- The value of an optional branch. -/
def valO (x : Data) (e : (ℕ × ℕ) × Option Wit) : Option ℤ :=
  match e.2 with
  | none => none
  | some w => valW x e.1 w

/-- The scattering number. -/
def scO (x : Data) (t : Tbl) : Option ℤ := valO x (t.headD ((1, 1), none))

/-- The ratio of a point. -/
def rat (e : ℕ × ℕ) : ℚ := (e.1 : ℚ) / (e.2 : ℚ)

/-- The point of least ratio with a nonnegative value. -/
def bestE (x : Data) (t : Tbl) : Option ((ℕ × ℕ) × Option Wit) :=
  pick (fun a b => decide (rat a.1 < rat b.1)) none
    (t.tail.filter fun e => (valO x e).toList.any fun v => decide (0 ≤ v))

/-- The toughness. -/
def tauO (x : Data) (t : Tbl) : Option ℚ := (bestE x t).map fun e => rat e.1

/-- One step of the self-reduction with target `z`: put the free vertex `v` into `S` if this keeps
the best objective, and out of `S` otherwise. -/
def redStep (x : Data) (pq : ℕ × ℕ) (z : Option ℤ) (s : List Bool × List Bool) (v : ℕ) :
    List Bool × List Bool :=
  if (s.1.getD v false || s.2.getD v false) = true then s else
    if optAlg (x.1, x.2.1, pq.1, pq.2, s.1.set v true, s.2) = z then (s.1.set v true, s.2)
    else (s.1, s.2.set v true)

/-- A set reaching the best objective of a branch. -/
def reduce (x : Data) (pq : ℕ × ℕ) (w : Wit) : List Bool :=
  ((List.range x.1.val).foldl (redStep x pq (optW x pq w)) (inV x w, outV x w)).1

/-- Carry a vertex set back to the old names of the vertices. -/
def unperm (n : ℕ) (o : List ℕ) (S : List Bool) : List Bool :=
  vec n fun v => (List.range n).any fun i => decide (o.getD i 0 = v) && S.getD i false

/-- An optimal cut, with the old names of the vertices. -/
def cutO (x : Data) (o : List ℕ) (t : Tbl) : Option (List Bool) :=
  (bestE x t).map fun e => unperm x.1.val o (reduce x e.1 (e.2.getD (0, none)))

/-! ## Relabelling -/

/-- The table with the vertices in the order `o`. -/
def perm (o : List ℕ) (M : List (List Bool)) : List (List Bool) :=
  o.map fun i => o.map fun j => ent M i j

/-- A perfect elimination order of the graph. -/
def ord (x : Data) : List ℕ := peoOrder (x.1, x.2.1)

/-- The data with the vertices in the order of `ord`. -/
def rel (x : Data) : Data := (x.1, perm (ord x) x.2.1, perm (ord x) x.2.2)

/-- The table after the codes of `L`. -/
def run (x : Data) (L : List ℕ) : Tbl := L.foldl (fun t c => stepT x c t) (initT x.1.val)

end ChordalToughnessUnderEdgeDeletions.Solver
