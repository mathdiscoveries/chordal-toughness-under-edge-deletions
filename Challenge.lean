/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Set.Card
public import Mathlib.Order.WithBot

/-! # Toughness of chordal graphs after edge deletions

The statements to be proved and the definitions used in them: toughness and scattering number
of graphs on `Fin n`, chordal graphs, edge deletion, the instance class `C`, bit strings of
instances and answers, running times of Turing machines, NP, coNP and the cited theorem of Katona
and Varga. -/
@[expose] public section
namespace ChordalToughnessUnderEdgeDeletions

/-! ## Toughness

A graph on `n` vertices is a `SimpleGraph (Fin n)`. A vertex set is a `Finset (Fin n)`. -/

/-- The number `c(H - S)` of connected components of the subgraph of `H` induced on the vertices
outside `S`. It is `0` when no vertex is left. -/
noncomputable def comps {n : ℕ} (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℕ :=
  Nat.card (H.induce {v | v ∉ S}).ConnectedComponent

/-- `S` is a cut of `H`: deleting `S` leaves at least two components. -/
def IsCut {n : ℕ} (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  2 ≤ comps H S

open Classical in
/-- The toughness `τ(H)`: the least value of `|S| / c(H - S)` over all cuts `S`, and `⊤`
(infinity) when `H` has no cut. -/
noncomputable def tau {n : ℕ} (H : SimpleGraph (Fin n)) : WithTop ℚ :=
  (Finset.univ.filter (IsCut H)).inf fun S =>
    (((S.card : ℚ) / (comps H S : ℚ) : ℚ) : WithTop ℚ)

open Classical in
/-- The scattering number `sc(H)`: the largest value of `c(H - S) - |S|` over all cuts `S`, and
`⊥` (minus infinity) when `H` has no cut. -/
noncomputable def sc {n : ℕ} (H : SimpleGraph (Fin n)) : WithBot ℤ :=
  (Finset.univ.filter (IsCut H)).sup fun S =>
    (((comps H S : ℤ) - (S.card : ℤ) : ℤ) : WithBot ℤ)

/-- `H` is chordal: no cycle of length at least four is an induced subgraph of `H`. A graph
embedding `cycleGraph m ↪g H` is an injective map that preserves adjacency and non-adjacency. -/
def Chordal {n : ℕ} (H : SimpleGraph (Fin n)) : Prop :=
  ∀ m : ℕ, 4 ≤ m → IsEmpty (SimpleGraph.cycleGraph m ↪g H)

/-- `H - F`: the same vertices, and the edges of `H` that are not in `F`. -/
def del {n : ℕ} (H : SimpleGraph (Fin n)) (F : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  H.deleteEdges (F : Set (Sym2 (Fin n)))

/-- `S` is an optimal cut of `H` in the output format: `none` exactly when `τ(H)` is infinite,
and otherwise `some T` for a cut `T` of `H` with `|T| / c(H - T) = τ(H)`. -/
def OptimalCut {n : ℕ} (H : SimpleGraph (Fin n)) : Option (Finset (Fin n)) → Prop
  | none => tau H = ⊤
  | some T => IsCut H T ∧ tau H = (((T.card : ℚ) / (comps H T : ℚ) : ℚ) : WithTop ℚ)

/-- The instance class `C`: the vertices of `G` are split into the clique `K` and an independent
set, `F` is the set of all edges of `G` with both ends in `K`, `τ(G) = 1`, and `τ(G - e) = 1` for
every `e ∈ F`. -/
structure InC {n : ℕ} (G : SimpleGraph (Fin n)) (K : Finset (Fin n))
    (F : Finset (Sym2 (Fin n))) : Prop where
  /-- `K` is a clique. -/
  clique : G.IsClique (K : Set (Fin n))
  /-- The vertices outside `K` are pairwise non-adjacent. -/
  indep : ∀ u v : Fin n, u ∉ K → v ∉ K → ¬ G.Adj u v
  /-- `F` is the set of edges of `G` with both ends in `K`. -/
  all_clique_edges : ∀ e : Sym2 (Fin n), e ∈ F ↔ e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ K
  /-- `τ(G) = 1`. -/
  tau_one : tau G = 1
  /-- `τ(G - e) = 1` for every `e ∈ F`. -/
  single : ∀ e ∈ F, tau (del G {e}) = 1

/-! ## Instances and their bit strings -/

/-- A finite simple graph as an input: its number of vertices and a graph on `0, …, n - 1`. -/
structure FinGraph where
  /-- The number of vertices. -/
  n : ℕ
  /-- The graph. -/
  graph : SimpleGraph (Fin n)

/-- An instance of PRESERVE: a graph and a set of vertex pairs to delete. -/
structure Deletion where
  /-- The number of vertices. -/
  n : ℕ
  /-- The graph `G`. -/
  graph : SimpleGraph (Fin n)
  /-- The deleted set `F`. -/
  F : Finset (Sym2 (Fin n))

/-- A triple `(G, K, F)`. -/
structure Triple where
  /-- The number of vertices. -/
  n : ℕ
  /-- The graph `G`. -/
  graph : SimpleGraph (Fin n)
  /-- The vertex set `K`. -/
  K : Finset (Fin n)
  /-- The edge set `F`. -/
  F : Finset (Sym2 (Fin n))

open Classical in
/-- The `n × n` table of a relation on `Fin n`, row by row, one bit per entry. -/
noncomputable def rows {n : ℕ} (p : Fin n → Fin n → Prop) : List Bool :=
  (List.finRange n).flatMap fun u => (List.finRange n).map fun v => decide (p u v)

open Classical in
/-- The `n` bits of a predicate on `Fin n`. -/
noncomputable def marks {n : ℕ} (p : Fin n → Prop) : List Bool :=
  (List.finRange n).map fun v => decide (p v)

/-- The bit string of a graph: `n` ones, a zero, and the adjacency matrix row by row. -/
noncomputable def encGraph (Γ : FinGraph) : List Bool :=
  List.replicate Γ.n true ++ false :: rows Γ.graph.Adj

/-- The bit string of an instance of PRESERVE: the graph, then the table of the pairs in `F`. -/
noncomputable def encDel (x : Deletion) : List Bool :=
  encGraph ⟨x.n, x.graph⟩ ++ rows fun u v => s(u, v) ∈ x.F

/-- The bit string of a triple: the graph, the bits of `K`, and the table of the pairs in `F`. -/
noncomputable def encTriple (x : Triple) : List Bool :=
  encGraph ⟨x.n, x.graph⟩ ++ marks (· ∈ x.K) ++ rows fun u v => s(u, v) ∈ x.F

/-! ## Answers and their bit strings -/

/-- Binary digits with a unary length prefix. -/
def natCode (n : ℕ) : List Bool :=
  List.replicate n.bits.length true ++ [false] ++ n.bits

/-- An integer: a sign bit and the code of its absolute value. -/
def intCode (z : ℤ) : List Bool :=
  [decide (z < 0)] ++ natCode z.natAbs

/-- A rational number: a sign bit, the code of the absolute value of the numerator and the code
of the denominator. -/
def ratCode (x : ℚ) : List Bool :=
  [decide (x.num < 0)] ++ natCode x.num.natAbs ++ natCode x.den

/-- A toughness value: `0` for infinity, and `1` followed by the rational number otherwise. -/
def tauCode : WithTop ℚ → List Bool
  | ⊤ => [false]
  | (q : ℚ) => true :: ratCode q

/-- A scattering number: `0` for minus infinity, and `1` followed by the integer otherwise. -/
def scCode : WithBot ℤ → List Bool
  | ⊥ => [false]
  | (z : ℤ) => true :: intCode z

/-- An optional vertex set: `0` for `none`, and `1` followed by its `n` bits otherwise. -/
noncomputable def cutCode {n : ℕ} : Option (Finset (Fin n)) → List Bool
  | none => [false]
  | some T => true :: marks (· ∈ T)

/-! ## Running time

Machines are the Turing machines with finitely many stacks of Mathlib (`Turing.FinTM2`). A step
is one step of `Turing.TM2.step`. -/

/-- One machine with bit input and bit output solves the relation `R` on the inputs satisfying
`P` within `T` steps: started on the bit string of an input `a` with `P a`, it halts after at
most `T a` steps with an output bit string `y` such that `R a y`. -/
def SolvesWithin {α : Type} (enc : α → List Bool) (P : α → Prop)
    (R : α → List Bool → Prop) (T : α → ℕ) : Prop :=
  ∃ M : Turing.TM2ComputableAux Bool Bool, ∀ a : α, P a → ∃ y : List Bool, R a y ∧
    Nonempty (Turing.TM2OutputsInTime M.tm (List.map M.inputAlphabet.invFun (enc a))
      (some (List.map M.outputAlphabet.invFun y)) (T a))

/-! ## P, NP and coNP

A decision problem is a type `α` of instances, a map `enc` from the instances to bit strings, and
the predicate of the yes-instances. "Polynomial time" is `Turing.TM2ComputableInPolyTime` of
Mathlib: a Turing machine with finitely many stacks computes the function on the bit strings, in a
number of steps bounded by a polynomial in the length of the input. -/

/-- The problem is decidable in polynomial time. -/
def PolyTimeDecidable {α : Type} (enc : α → List Bool) (P : α → Prop) : Prop :=
  ∃ f : α → Bool, Nonempty (Turing.TM2ComputableInPolyTime enc Computability.encodeBool f) ∧
    ∀ a, P a ↔ f a = true

/-- The bit string of a pair: every bit of `x` is preceded by a one, a zero ends `x`, and `c`
follows. -/
def pairCode (x c : List Bool) : List Bool := (x.flatMap fun b => [true, b]) ++ false :: c

/-- The problem is in NP: there are a polynomial `p` and a polynomial-time verifier `V` such that
`a` is a yes-instance if and only if `V` accepts `a` together with some certificate `c` of length
at most `p` of the input length. -/
def InNP {α : Type} (enc : α → List Bool) (P : α → Prop) : Prop :=
  ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
    Nonempty (Turing.TM2ComputableInPolyTime
      (fun a : α × List Bool => pairCode (enc a.1) a.2) Computability.encodeBool V) ∧
    ∀ a, P a ↔ ∃ c : List Bool, c.length ≤ p.eval (enc a).length ∧ V (a, c) = true

/-- The problem is NP-hard under polynomial-time many-one reductions: every language `L` in NP
reduces to it. -/
def NPHard {α : Type} (enc : α → List Bool) (P : α → Prop) : Prop :=
  ∀ L : List Bool → Prop, InNP (fun x => x) L →
    ∃ f : List Bool → α,
      Nonempty (Turing.TM2ComputableInPolyTime (fun x : List Bool => x) enc f) ∧
      ∀ x, L x ↔ P (f x)

/-- The problem is in coNP: its complement is in NP. -/
def InCoNP {α : Type} (enc : α → List Bool) (P : α → Prop) : Prop :=
  InNP enc fun a => ¬ P a

/-- The problem is coNP-complete: it is in coNP and its complement is NP-hard, that is, every
language in coNP reduces to it. -/
def IsCoNPComplete {α : Type} (enc : α → List Bool) (P : α → Prop) : Prop :=
  InCoNP enc P ∧ NPHard enc fun a => ¬ P a

/-! ## The problems -/

/-- PRESERVE as a language over all pairs `(G, F)`: `G` is chordal, `F` is a set of edges of `G`,
and `τ(G - F) = τ(G)`. -/
def Preserve (x : Deletion) : Prop :=
  Chordal x.graph ∧ (x.F : Set (Sym2 (Fin x.n))) ⊆ x.graph.edgeSet ∧
    tau (del x.graph x.F) = tau x.graph

/-- The triples in the class `C`. -/
def CTriple : Type := {x : Triple // InC x.graph x.K x.F}

/-- Triples in `C` are given by the same bit strings. -/
noncomputable def encC (x : CTriple) : List Bool := encTriple x.1

/-- The 6-regular bipartite graphs: every vertex has exactly 6 neighbours, and there is a proper
colouring with 2 colours. -/
def RegBip : Type :=
  {Γ : FinGraph // (∀ v, (Γ.graph.neighborSet v).ncard = 6) ∧ Γ.graph.IsBipartite}

/-- 6-regular bipartite graphs are given by the same bit strings. -/
noncomputable def encRegBip (B : RegBip) : List Bool := encGraph B.1

/-- The theorem of Katona and Varga (Theorems 1.10 and 1.12 of *Strengthening some complexity
results on toughness of graphs*, arXiv:1910.08752), for `r = 6`: recognizing 1-tough 6-regular
bipartite graphs is coNP-complete. A graph is 1-tough when `1 ≤ τ`. -/
def KatonaVarga : Prop :=
  IsCoNPComplete encRegBip fun B => (1 : WithTop ℚ) ≤ tau B.1.graph

/-! ## Part (1): deleting edges from a chordal graph -/

/-- Part (1). One machine computes, for every chordal graph `G` on `n` vertices and every set `F`
of edges of `G`, the toughness `τ(G - F)`, the scattering number `sc(G - F)` and an optimal cut of
`G - F` (`none` exactly when `τ(G - F)` is infinite), within `C · 2^(3|F|) · (n + 1)^k` steps. -/
theorem chordal_deletion_algorithm : ∃ C k : ℕ, SolvesWithin encDel
    (fun x => Chordal x.graph ∧ (x.F : Set (Sym2 (Fin x.n))) ⊆ x.graph.edgeSet)
    (fun x y => ∃ S, OptimalCut (del x.graph x.F) S ∧
      y = tauCode (tau (del x.graph x.F)) ++ scCode (sc (del x.graph x.F)) ++ cutCode S)
    (fun x => C * 2 ^ (3 * x.F.card) * (x.n + 1) ^ k) := by
  sorry

/-! ## Part (2): chordal graphs in polynomial time -/

/-- Part (2). One machine computes, for every chordal graph `G` on `n` vertices, `τ(G)`, an
optimal cut of `G` (`none` exactly when `τ(G)` is infinite), `sc(G)`, and the table of the edges
`uv` of `G` with `τ(G - uv) = τ(G)`, within `C · (n + 1)^k` steps. -/
theorem chordal_polynomial : ∃ C k : ℕ, SolvesWithin encGraph (fun Γ => Chordal Γ.graph)
    (fun Γ y => ∃ S, OptimalCut Γ.graph S ∧
      y = tauCode (tau Γ.graph) ++ cutCode S ++ scCode (sc Γ.graph) ++
        rows fun u v => Γ.graph.Adj u v ∧ tau (del Γ.graph {s(u, v)}) = tau Γ.graph)
    (fun Γ => C * (Γ.n + 1) ^ k) := by
  sorry

/-! ## Part (3): PRESERVE -/

/-- PRESERVE is in coNP. -/
theorem preserve_inCoNP : InCoNP encDel Preserve := by
  sorry

/-- Membership in `C` is decidable in polynomial time. -/
theorem inC_polyTime : PolyTimeDecidable encTriple fun x => InC x.graph x.K x.F := by
  sorry

/-- With the cited theorem, PRESERVE is coNP-complete. -/
theorem preserve_coNPComplete (h : KatonaVarga) : IsCoNPComplete encDel Preserve := by
  sorry

/-- With the cited theorem, PRESERVE restricted to `C` is coNP-complete, as the language of the
triples `(G, K, F)` in `C` with `τ(G - F) = τ(G)`. -/
theorem preserve_C_coNPComplete (h : KatonaVarga) :
    IsCoNPComplete encTriple fun x =>
      InC x.graph x.K x.F ∧ tau (del x.graph x.F) = tau x.graph := by
  sorry

/-- With the cited theorem, PRESERVE restricted to `C` is coNP-complete, as the problem whose
instances are the triples in `C`. -/
theorem preserve_C_coNPComplete_promise (h : KatonaVarga) :
    IsCoNPComplete encC fun x => tau (del x.1.graph x.1.F) = tau x.1.graph := by
  sorry

/-- The last sentence of part (3). With the cited theorem, the following two cannot both hold:
one machine computes the outputs of part (1), for the pairs `(G, F)` with `(G, K, F)` in `C` for
some `K`, within `C · (|F| + 1)^k · (n + 1)^k` steps; and some problem in coNP is not decidable in
polynomial time (P ≠ coNP). -/
theorem no_polynomial_factor (h : KatonaVarga) :
    ¬ ((∃ C k : ℕ, SolvesWithin encDel (fun x => ∃ K, InC x.graph K x.F)
      (fun x y => ∃ S, OptimalCut (del x.graph x.F) S ∧
        y = tauCode (tau (del x.graph x.F)) ++ scCode (sc (del x.graph x.F)) ++ cutCode S)
      (fun x => C * (x.F.card + 1) ^ k * (x.n + 1) ^ k)) ∧
    ¬ ∀ L : List Bool → Prop, InCoNP (fun w => w) L → PolyTimeDecidable (fun w => w) L) := by
  sorry

/-- The same with a weaker machine: given a triple in `C`, it only answers whether
`τ(G - F) = τ(G)`, with the one bit `y`, within `C · (|F| + 1)^k · (n + 1)^k` steps. -/
theorem no_polynomial_decision (h : KatonaVarga) :
    ¬ ((∃ C k : ℕ, SolvesWithin encTriple (fun x => InC x.graph x.K x.F)
      (fun x y => ∃ b : Bool, y = [b] ∧ (b = true ↔ tau (del x.graph x.F) = tau x.graph))
      (fun x => C * (x.F.card + 1) ^ k * (x.n + 1) ^ k)) ∧
    ¬ ∀ L : List Bool → Prop, InCoNP (fun w => w) L → PolyTimeDecidable (fun w => w) L) := by
  sorry

/-! ## The whole result -/

/-- The whole result in one statement. The cited theorem `h` is needed only for the
coNP-completeness clauses and the last clause. The theorems above state the other clauses
without it. -/
theorem chordal_toughness_deletion (h : KatonaVarga) :
    -- (1)
    (∃ C k : ℕ, SolvesWithin encDel
      (fun x => Chordal x.graph ∧ (x.F : Set (Sym2 (Fin x.n))) ⊆ x.graph.edgeSet)
      (fun x y => ∃ S, OptimalCut (del x.graph x.F) S ∧
        y = tauCode (tau (del x.graph x.F)) ++ scCode (sc (del x.graph x.F)) ++ cutCode S)
      (fun x => C * 2 ^ (3 * x.F.card) * (x.n + 1) ^ k)) ∧
    -- (2)
    (∃ C k : ℕ, SolvesWithin encGraph (fun Γ => Chordal Γ.graph)
      (fun Γ y => ∃ S, OptimalCut Γ.graph S ∧
        y = tauCode (tau Γ.graph) ++ cutCode S ++ scCode (sc Γ.graph) ++
          rows fun u v => Γ.graph.Adj u v ∧ tau (del Γ.graph {s(u, v)}) = tau Γ.graph)
      (fun Γ => C * (Γ.n + 1) ^ k)) ∧
    -- (3)
    InCoNP encDel Preserve ∧
    IsCoNPComplete encDel Preserve ∧
    PolyTimeDecidable encTriple (fun x => InC x.graph x.K x.F) ∧
    IsCoNPComplete encTriple
      (fun x => InC x.graph x.K x.F ∧ tau (del x.graph x.F) = tau x.graph) ∧
    IsCoNPComplete encC (fun x => tau (del x.1.graph x.1.F) = tau x.1.graph) ∧
    -- the last sentence of (3)
    ¬ ((∃ C k : ℕ, SolvesWithin encDel (fun x => ∃ K, InC x.graph K x.F)
      (fun x y => ∃ S, OptimalCut (del x.graph x.F) S ∧
        y = tauCode (tau (del x.graph x.F)) ++ scCode (sc (del x.graph x.F)) ++ cutCode S)
      (fun x => C * (x.F.card + 1) ^ k * (x.n + 1) ^ k)) ∧
      ¬ ∀ L : List Bool → Prop,
        InCoNP (fun w => w) L → PolyTimeDecidable (fun w => w) L) := by
  sorry

end ChordalToughnessUnderEdgeDeletions
end
