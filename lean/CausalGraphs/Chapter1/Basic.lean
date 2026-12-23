import Mathlib

/-!
# Chapter 1 — Binary Causal Graphs: definitions

Mirrors `files/chapters/c1 binary causal graphs.tex`, Definition `def:binary-causal-graph`.
The TeX is the source of truth; this file must say the same thing.

* Nodes are `F ⊕ N`: fundamental nodes `F`, non-fundamental nodes `N` (disjoint by construction).
* Causal edges go from a non-empty set of nodes to a non-fundamental node:
  `edge : Finset (Node F N) → N → Prop`.
* Blocking edges go from a non-empty set of nodes to a causal edge:
  `block K S b` means `K` blocks the causal edge `(S, b)`.
-/

namespace CausalGraphs

/-- All nodes: fundamental `F` and non-fundamental `N`. -/
abbrev Node (F N : Type*) := F ⊕ N

/-- Dependency graph: `a → b` for each causal edge `(S, b)` with `a ∈ S`,
`c → b` for each blocking edge `(K, (S, b))` with `c ∈ K`. -/
def dep {F N : Type*} (edge : Finset (Node F N) → N → Prop)
    (block : Finset (Node F N) → Finset (Node F N) → N → Prop) : Node F N → Node F N → Prop
  | a, .inr b => (∃ S, edge S b ∧ a ∈ S) ∨ ∃ K S, block K S b ∧ a ∈ K
  | _, .inl _ => False

/-- A binary causal graph (TeX: `def:binary-causal-graph`). -/
structure BCG (F N : Type*) [Fintype F] [Fintype N] where
  /-- causal edges `𝓔`: pairs `(S, b)` -/
  edge : Finset (Node F N) → N → Prop
  /-- blocking edges `𝓑`: pairs `(K, (S, b))` -/
  block : Finset (Node F N) → Finset (Node F N) → N → Prop
  /-- the sources of a causal edge form a non-empty set -/
  edge_nonempty : ∀ S b, edge S b → S.Nonempty
  /-- the sources of a blocking edge form a non-empty set -/
  block_nonempty : ∀ K S b, block K S b → K.Nonempty
  /-- blocking edges only target existing causal edges -/
  block_edge : ∀ K S b, block K S b → edge S b
  /-- observable nodes `𝓞 ⊆ 𝓝` -/
  obsv : Set N
  /-- controllable nodes `𝓒 ⊆ 𝓞` -/
  ctrl : Set N
  /-- every controllable node is observable -/
  ctrl_obsv : ctrl ⊆ obsv
  /-- probability of each fundamental node being ON -/
  p : F → unitInterval
  /-- (1) every non-fundamental node has an incoming causal edge -/
  has_parent : ∀ n, ∃ S, edge S n
  /-- (2) the dependency graph is acyclic -/
  acyclic : ∀ v, ¬ Relation.TransGen (dep edge block) v v
  /-- (3) no node blocks a causal edge of which it is a source -/
  block_disjoint : ∀ K S b, block K S b → Disjoint K S

variable {F N : Type*} [Fintype F] [Fintype N]

/-- By acyclicity, no node blocks a causal edge into itself. -/
theorem BCG.block_ne_target (G : BCG F N) {K S : Finset (Node F N)} {b : N}
    (h : G.block K S b) : .inr b ∉ K :=
  fun hb => G.acyclic (.inr b) (.single (Or.inr ⟨K, S, h, hb⟩))

/-- `G` is fully observable if every non-fundamental node is observable. -/
def BCG.FullyObservable (G : BCG F N) : Prop := G.obsv = Set.univ

/-- A state assigns ON (`true`) / OFF (`false`) to every node. -/
abbrev State (F N : Type*) := Node F N → Bool

/-- A signature: the states of the fundamental nodes. -/
abbrev Signature (F : Type*) := F → Bool

/-- A causal edge `(S, b)` is *blocked* in state `x` if some blocking edge on it has all its
sources ON. It is *active* if all its sources are ON and it is not blocked. -/
def BCG.active (G : BCG F N) (x : State F N) (S : Finset (Node F N)) (b : N) : Prop :=
  G.edge S b ∧ (∀ a ∈ S, x a = true) ∧ ∀ K, G.block K S b → ∃ c ∈ K, x c = false

/-- Propagation rule (TeX: `def:propagation`):
a non-fundamental node is ON iff some incoming causal edge is active. -/
def BCG.Consistent (G : BCG F N) (x : State F N) : Prop :=
  ∀ n, x (.inr n) = true ↔ ∃ S, G.active x S n

/-- A forcing (TeX: `def:forcing`): an assignment of ON or OFF to some controllable nodes. -/
structure BCG.Forcing (G : BCG F N) where
  /-- the assigned state, or `none` if the node is not forced -/
  val : N → Option Bool
  /-- only controllable nodes are forced -/
  controllable : ∀ n v, val n = some v → n ∈ G.ctrl

/-- The forcing that forces no node. -/
def BCG.noForcing (G : BCG F N) : G.Forcing := ⟨fun _ => none, fun _ _ h => by cases h⟩

/-- TeX `def:forcing`: `x` is consistent under `ι` if every forced node has its assigned state
and every other non-fundamental node follows the propagation rule. -/
def BCG.ConsistentUnder (G : BCG F N) (ι : G.Forcing) (x : State F N) : Prop :=
  ∀ n, match ι.val n with
    | some v => x (.inr n) = v
    | none => x (.inr n) = true ↔ ∃ S, G.active x S n

/-- Without forced nodes, consistency under a forcing is consistency. -/
theorem BCG.consistentUnder_noForcing (G : BCG F N) (x : State F N) :
    G.ConsistentUnder G.noForcing x ↔ G.Consistent x := Iff.rfl

/-- `x` extends the signature `s`. -/
def Extends (x : State F N) (s : Signature F) : Prop :=
  ∀ f, x (.inl f) = s f

/-- Whether an edge into `n` is active depends only on the states of the nodes `u ≺ n`. -/
theorem BCG.active_congr (G : BCG F N) {x y : State F N} {n : N}
    (h : ∀ u, dep G.edge G.block u (.inr n) → x u = y u) (S : Finset (Node F N)) :
    G.active x S n ↔ G.active y S n := by
  refine and_congr_right fun he => and_congr ?_ ?_
  · exact forall₂_congr fun a ha => by rw [h a (Or.inl ⟨S, he, ha⟩)]
  · exact forall₂_congr fun K hK => exists_congr fun c => and_congr_right fun hc => by
      rw [h c (Or.inr ⟨K, S, hK, hc⟩)]

end CausalGraphs
