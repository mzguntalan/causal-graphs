import CausalGraphs.Chapter1.WellDefined

/-!
# Building a BCG from a list of edges

Helper for the examples: for each non-fundamental node, the list of its incoming causal edges,
each given by its sources and the source sets of the blocking edges on it.
-/

namespace CausalGraphs

variable {F N : Type*} [Fintype F] [Fintype N]

/-- An incoming causal edge: its sources, and the sources of each blocking edge on it. -/
abbrev Wire (F N : Type*) := Finset (Node F N) × List (Finset (Node F N))

/-- The conditions on an edge into `b`, with acyclicity witnessed by a rank `r`. -/
abbrev Wire.Valid (r : Node F N → ℕ) (b : N) (e : Wire F N) : Prop :=
  (e.1.Nonempty ∧ ∀ a ∈ e.1, r a < r (.inr b)) ∧
    ∀ K ∈ e.2, K.Nonempty ∧ Disjoint K e.1 ∧ ∀ c ∈ K, r c < r (.inr b)

/-- A BCG is acyclic if some rank strictly increases along every dependency arc. -/
theorem acyclic_of_rank {edge : Finset (Node F N) → N → Prop}
    {block : Finset (Node F N) → Finset (Node F N) → N → Prop} (r : Node F N → ℕ)
    (h : ∀ u v, dep edge block u v → r u < r v) (v : Node F N) :
    ¬ Relation.TransGen (dep edge block) v v := by
  have : ∀ a b, Relation.TransGen (dep edge block) a b → r a < r b := by
    intro a b hab
    induction hab with
    | single hab => exact h _ _ hab
    | tail _ hab ih => exact ih.trans (h _ _ hab)
  exact fun hv => lt_irrefl _ (this v v hv)

/-- The BCG with the listed edges and no controllable nodes. -/
def BCG.ofWires (w : N → List (Wire F N)) (r : Node F N → ℕ) (obsv : Set N)
    (p : F → unitInterval) (hne : ∀ b, w b ≠ []) (hw : ∀ b, ∀ e ∈ w b, e.Valid r b) :
    BCG F N where
  edge S b := ∃ e ∈ w b, e.1 = S
  block K S b := ∃ e ∈ w b, e.1 = S ∧ K ∈ e.2
  edge_nonempty := by rintro _ b ⟨e, he, rfl⟩; exact (hw b e he).1.1
  block_nonempty := by rintro K _ b ⟨e, he, rfl, hK⟩; exact ((hw b e he).2 K hK).1
  block_edge := by rintro K _ b ⟨e, he, rfl, -⟩; exact ⟨e, he, rfl⟩
  obsv := obsv
  ctrl := ∅
  ctrl_obsv := Set.empty_subset _
  p := p
  has_parent b := by
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ (hne b)
    exact ⟨e.1, e, he, rfl⟩
  acyclic := acyclic_of_rank r (by
    rintro u (_ | b) h
    · exact h.elim
    · rcases h with ⟨_, ⟨e, he, rfl⟩, hu⟩ | ⟨K, _, ⟨e, he, rfl, hK⟩, hu⟩
      · exact (hw b e he).1.2 u hu
      · exact ((hw b e he).2 K hK).2.2 u hu)
  block_disjoint := by rintro K _ b ⟨e, he, rfl, hK⟩; exact ((hw b e he).2 K hK).2.1

/-- Consistency in terms of the list, when no two listed edges have the same sources. -/
theorem BCG.ofWires_consistent {w : N → List (Wire F N)} {r obsv p hne hw}
    (hu : ∀ b, ∀ e ∈ w b, ∀ e' ∈ w b, e.1 = e'.1 → e = e') {x : State F N}
    (hx : ∀ b, x (.inr b) = true ↔
      ∃ e ∈ w b, (∀ a ∈ e.1, x a = true) ∧ ∀ K ∈ e.2, ∃ c ∈ K, x c = false) :
    (BCG.ofWires w r obsv p hne hw).Consistent x := by
  intro b
  rw [hx]
  constructor
  · rintro ⟨e, he, hS, hK⟩
    refine ⟨e.1, ⟨e, he, rfl⟩, hS, ?_⟩
    rintro K ⟨e', he', h, hK'⟩
    rw [hu b e' he' e he h] at hK'
    exact hK K hK'
  · rintro ⟨_, ⟨e, he, rfl⟩, hS, hK⟩
    exact ⟨e, he, hS, fun K h => hK K ⟨e, he, rfl, h⟩⟩

end CausalGraphs
