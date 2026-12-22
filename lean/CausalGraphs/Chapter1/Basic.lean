import Mathlib

/-!
# Chapter 1 — Binary Causal Graphs: definitions

Mirrors `files/chapters/c1 binary causal graphs.tex`, Definition `def:binary-causal-graph`.
The TeX is the source of truth; this file must say the same thing.

* Nodes are `F ⊕ N`: fundamental nodes `F`, non-fundamental nodes `N` (disjoint by construction).
* Causal edges go from any node into a non-fundamental node: `edge : Node F N → N → Prop`.
* Inhibitor edges go from a node to a causal edge: `inhib c a b` means `c` inhibits `(a, b)`.
-/

namespace CausalGraphs

/-- All nodes: fundamental `F` and non-fundamental `N`. -/
abbrev Node (F N : Type*) := F ⊕ N

/-- Dependency graph: `a → b` for each causal edge `(a, b)`,
`c → b` for each inhibitor `c` of an edge into `b`. -/
def dep {F N : Type*} (edge : Node F N → N → Prop) (inhib : Node F N → Node F N → N → Prop) :
    Node F N → Node F N → Prop
  | a, .inr b => edge a b ∨ ∃ a', inhib a a' b
  | _, .inl _ => False

/-- A binary causal graph (TeX: `def:binary-causal-graph`). -/
structure BCG (F N : Type*) [Fintype F] [Fintype N] where
  /-- causal edges `𝓔 ⊆ 𝓥 × 𝓝` -/
  edge : Node F N → N → Prop
  /-- inhibitor edges `𝓘 ⊆ 𝓥 × 𝓔`: `inhib c a b` — `c` inhibits the edge `(a, b)` -/
  inhib : Node F N → Node F N → N → Prop
  /-- inhibitors only target existing causal edges -/
  inhib_edge : ∀ c a b, inhib c a b → edge a b
  /-- (3) no node inhibits its own outgoing edge -/
  inhib_ne_source : ∀ c a b, inhib c a b → c ≠ a
  /-- observable nodes `𝓞 ⊆ 𝓝` -/
  obsv : Set N
  /-- probability of each fundamental node being ON -/
  p : F → unitInterval
  /-- (1) every non-fundamental node has an incoming causal edge -/
  has_parent : ∀ n, ∃ a, edge a n
  /-- (2) the dependency graph is acyclic -/
  acyclic : ∀ v, ¬ Relation.TransGen (dep edge inhib) v v

variable {F N : Type*} [Fintype F] [Fintype N]

/-- By acyclicity, no node inhibits an edge into itself. -/
theorem BCG.inhib_ne_target (G : BCG F N) {c a : Node F N} {b : N} (h : G.inhib c a b) :
    c ≠ .inr b :=
  fun e => G.acyclic (.inr b) (.single (Or.inr ⟨a, e ▸ h⟩))

/-- `G` is fully observable if every non-fundamental node is observable. -/
def BCG.FullyObservable (G : BCG F N) : Prop := G.obsv = Set.univ

/-- A state assigns ON (`true`) / OFF (`false`) to every node. -/
abbrev State (F N : Type*) := Node F N → Bool

/-- A signature: the states of the fundamental nodes. -/
abbrev Signature (F : Type*) := F → Bool

/-- An edge `(a, b)` is *active* in state `x` if `a` is ON and none of its inhibitors are ON. -/
def BCG.active (G : BCG F N) (x : State F N) (a : Node F N) (b : N) : Prop :=
  G.edge a b ∧ x a = true ∧ ∀ c, G.inhib c a b → x c = false

/-- Propagation rule (TeX: `def:propagation`):
a non-fundamental node is ON iff some incoming edge is active. -/
def BCG.Consistent (G : BCG F N) (x : State F N) : Prop :=
  ∀ n, x (.inr n) = true ↔ ∃ a, G.active x a n

/-- `x` extends the signature `s`. -/
def Extends (x : State F N) (s : Signature F) : Prop :=
  ∀ f, x (.inl f) = s f

end CausalGraphs
