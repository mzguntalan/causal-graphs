import CausalGraphs.Chapter1.BooleanNetwork

/-!
# Every acyclic Boolean network is simulated by a BCG on the same nodes and constants

TeX: `thm:equiv-boolean-networks` (2) and (3) in `files/chapters/c1 binary causal graphs.tex`.

Fundamental nodes are the inputs and a set `T` of constants: `T = Unit` (the node `⊤`) for (2)
and `T = Empty` for (3). Non-fundamental nodes are the nodes `v ∉ U`.

For every `α` with `g_v(α) = 1` there is a causal edge into `v` whose sources are the
`u ∈ pa v` with `α u = 1` (or the constants, if there are none), blocked by `{u}` for every
`u ∈ pa v` with `α u = 0`. If `g_v ≡ 0`, then `v` has the edges `{u} → v` for the inputs `u`,
each blocked by the constants. (The TeX uses one such input; this makes no difference to `x_v`.)
-/

namespace CausalGraphs

open Classical

namespace BoolNet

variable {V : Type*} [Fintype V] (B : BoolNet V) (T : Type) [Fintype T]

/-- Fundamental nodes: the inputs and the constants. -/
abbrev SimFund := B.input ⊕ T

/-- Non-fundamental nodes: the nodes of the network that are not inputs. -/
abbrev SimNode := {v // v ∉ B.input}

/-- A node of the network, as a node of the simulating BCG. -/
noncomputable def emb (u : V) : Node (B.SimFund T) B.SimNode :=
  if h : u ∈ B.input then .inl (.inl ⟨u, h⟩) else .inr ⟨u, h⟩

/-- The constants, as nodes. -/
noncomputable def consts : Finset (Node (B.SimFund T) B.SimNode) :=
  Finset.univ.image fun t => .inl (.inr t)

theorem emb_injective : Function.Injective (B.emb T) := by
  intro u v h
  unfold emb at h
  split_ifs at h <;> simp_all

theorem emb_notMem_consts (u : V) : B.emb T u ∉ B.consts T := by
  unfold emb consts
  split_ifs <;> simp

/-- The parents of `v` that are ON in `α`. -/
noncomputable def onPa (v : V) (α : V → Bool) : Finset V :=
  Finset.univ.filter fun u => u ∈ B.pa v ∧ α u = true

/-- The sources of the edge for `α`. -/
noncomputable def srcs (v : V) (α : V → Bool) : Finset (Node (B.SimFund T) B.SimNode) :=
  if B.onPa v α = ∅ then B.consts T else (B.onPa v α).image (B.emb T)

theorem emb_mem_srcs {v u : V} {α : V → Bool} :
    B.emb T u ∈ B.srcs T v α ↔ u ∈ B.pa v ∧ α u = true := by
  have hon : u ∈ B.onPa v α ↔ u ∈ B.pa v ∧ α u = true := by simp [onPa]
  unfold srcs
  split_ifs with h
  · rw [← hon, h]
    simp [B.emb_notMem_consts T u]
  · rw [(B.emb_injective T).mem_finset_image, hon]

theorem mem_srcs {v : V} {α : V → Bool} {a} (ha : a ∈ B.srcs T v α) :
    a ∈ B.consts T ∨ ∃ u ∈ B.pa v, α u = true ∧ a = B.emb T u := by
  unfold srcs at ha
  split_ifs at ha
  · exact Or.inl ha
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ha
    simp only [onPa, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact Or.inr ⟨u, hu.1, hu.2, rfl⟩

/-- An input, as a node. -/
abbrev inp (u : B.input) : Node (B.SimFund T) B.SimNode := .inl (.inl u)

/-- Causal edges. -/
def simEdge (S : Finset (Node (B.SimFund T) B.SimNode)) (v : B.SimNode) : Prop :=
  (∃ α, B.g v α = true ∧ S = B.srcs T v α) ∨
    ((∀ α, B.g v α = false) ∧ ∃ u : B.input, S = {B.inp T u})

/-- Blocking edges: `simBlock K S v` means `K` blocks `(S, v)`. -/
def simBlock (K S : Finset (Node (B.SimFund T) B.SimNode)) (v : B.SimNode) : Prop :=
  (∃ α, B.g v α = true ∧ S = B.srcs T v α ∧ ∃ u ∈ B.pa v, α u = false ∧ K = {B.emb T u}) ∨
    ((∀ α, B.g v α = false) ∧ (∃ u : B.input, S = {B.inp T u}) ∧ K = B.consts T)

/-- A rank that every dependency arc increases. -/
noncomputable def rank : Node (B.SimFund T) B.SimNode → ℕ
  | .inl (.inr _) => 0
  | .inl (.inl _) => 1
  | .inr v => B.depth v + 2

theorem rank_emb_lt {u : V} {v : B.SimNode} (hu : u ∈ B.pa v) :
    B.rank T (B.emb T u) < B.rank T (.inr v) := by
  have := B.depth_lt ⟨v.property, hu⟩
  unfold emb
  split_ifs <;> simp only [rank] <;> omega

theorem rank_consts_lt {a} (ha : a ∈ B.consts T) (v : B.SimNode) :
    B.rank T a < B.rank T (.inr v) := by
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 ha
  simp [rank]

theorem rank_lt {a b : Node (B.SimFund T) B.SimNode}
    (h : dep (B.simEdge T) (B.simBlock T) a b) : B.rank T a < B.rank T b := by
  cases b with
  | inl _ => exact h.elim
  | inr v =>
    have hsrc : ∀ S, B.simEdge T S v → a ∈ S → B.rank T a < B.rank T (.inr v) := by
      rintro S (⟨α, -, rfl⟩ | ⟨-, u, rfl⟩) ha
      · rcases B.mem_srcs T ha with ha | ⟨u, hu, -, rfl⟩
        · exact B.rank_consts_lt T ha v
        · exact B.rank_emb_lt T hu
      · rw [Finset.mem_singleton.1 ha]
        simp [rank]
    rcases h with ⟨S, hS, ha⟩ | ⟨K, S, hK, ha⟩
    · exact hsrc S hS ha
    · rcases hK with ⟨α, -, -, u, hu, -, rfl⟩ | ⟨-, -, rfl⟩
      · rw [Finset.mem_singleton.1 ha]
        exact B.rank_emb_lt T hu
      · exact B.rank_consts_lt T ha v

/-- When the construction applies: either there are a constant and an input, or every rule is
`0` at the all-OFF state and not identically `0`. -/
def Simulable : Prop :=
  (Nonempty T ∧ Nonempty B.input) ∨
    ∀ v, v ∉ B.input → B.g v (fun _ => false) = false ∧ ∃ α, B.g v α = true

theorem srcs_nonempty (hT : B.Simulable T) (v : B.SimNode) {α} (hα : B.g v α = true) :
    (B.srcs T v α).Nonempty := by
  unfold srcs
  split_ifs with h
  · rcases hT with ⟨⟨t⟩, -⟩ | hT
    · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩
    · have : B.g v α = B.g v fun _ => false := B.g_dep v _ _ fun u hu => by
        by_contra hne
        have : u ∈ B.onPa v α := by simpa [onPa] using ⟨hu, Bool.eq_true_of_not_eq_false hne⟩
        simp [h] at this
      rw [hα, (hT v v.property).1] at this
      cases this
  · exact (Finset.nonempty_iff_ne_empty.2 h).image _

/-- TeX `thm:equiv-boolean-networks` (2), (3): the simulating BCG. -/
noncomputable def toBCG (hT : B.Simulable T) (p : B.SimFund T → unitInterval) :
    BCG (B.SimFund T) B.SimNode where
  edge := B.simEdge T
  block := B.simBlock T
  edge_nonempty := by
    rintro S v (⟨α, hα, rfl⟩ | ⟨-, u, rfl⟩)
    · exact B.srcs_nonempty T hT v hα
    · exact Finset.singleton_nonempty _
  block_nonempty := by
    rintro K S v (⟨α, -, -, u, -, -, rfl⟩ | ⟨h0, -, rfl⟩)
    · exact Finset.singleton_nonempty _
    · rcases hT with ⟨⟨t⟩, -⟩ | hT
      · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩
      · obtain ⟨α, hα⟩ := (hT v v.property).2
        rw [h0 α] at hα
        cases hα
  block_edge := by
    rintro K S v (⟨α, hα, hS, -⟩ | ⟨h0, hS, -⟩)
    · exact Or.inl ⟨α, hα, hS⟩
    · exact Or.inr ⟨h0, hS⟩
  obsv := Set.univ
  ctrl := ∅
  ctrl_obsv := Set.empty_subset _
  p := p
  has_parent v := by
    by_cases h : ∃ α, B.g v α = true
    · obtain ⟨α, hα⟩ := h
      exact ⟨_, Or.inl ⟨α, hα, rfl⟩⟩
    · rcases hT with ⟨-, ⟨u⟩⟩ | hT
      · exact ⟨_, Or.inr ⟨fun α => Bool.eq_false_of_not_eq_true fun hα => h ⟨α, hα⟩, u, rfl⟩⟩
      · exact absurd (hT v v.property).2 h
  acyclic v hv := by
    have : ∀ a b, Relation.TransGen (dep (B.simEdge T) (B.simBlock T)) a b →
        B.rank T a < B.rank T b := by
      intro a b h
      induction h with
      | single h => exact B.rank_lt T h
      | tail _ h ih => exact ih.trans (B.rank_lt T h)
    exact lt_irrefl _ (this v v hv)
  block_disjoint := by
    rintro K S v (⟨α, -, rfl, u, -, hu, rfl⟩ | ⟨-, ⟨u, rfl⟩, rfl⟩)
    · rw [Finset.disjoint_singleton_left, B.emb_mem_srcs T]
      simp [hu]
    · simp [consts]

/-- The signature of the simulating BCG for an input assignment: the constants are ON. -/
def simSig (s : B.input → Bool) : Signature (B.SimFund T) := Sum.elim s fun _ => true

section correctness

variable (hT : B.Simulable T) (p : B.SimFund T → unitInterval) (s : B.input → Bool)

local notation "z" => BCG.eval (toBCG B T hT p) (simSig B T s)

theorem eval_consts {a} (ha : a ∈ B.consts T) : z a = true := by
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 ha
  rw [BCG.eval_inl]; rfl

/-- The state of a non-input is given by its update function. -/
theorem eval_node (v : B.SimNode) : z (.inr v) = B.g v fun u => z (B.emb T u) := by
  rw [Bool.eq_iff_iff, BCG.eval_inr]
  constructor
  · rintro ⟨S, hS, hon, hbl⟩
    rcases hS with ⟨α, hα, rfl⟩ | ⟨h0, u, rfl⟩
    · rw [← hα]
      refine B.g_dep v _ _ fun u hu => ?_
      cases hu' : α u with
      | true => exact hon _ ((B.emb_mem_srcs T).2 ⟨hu, hu'⟩)
      | false =>
        obtain ⟨c, hc, hz⟩ := hbl {B.emb T u} (Or.inl ⟨α, hα, rfl, u, hu, hu', rfl⟩)
        rwa [Finset.mem_singleton.1 hc] at hz
    · obtain ⟨c, hc, hz⟩ := hbl (B.consts T) (Or.inr ⟨h0, ⟨u, rfl⟩, rfl⟩)
      rw [B.eval_consts T hT p s hc] at hz
      cases hz
  · intro hg
    refine ⟨B.srcs T v _, Or.inl ⟨_, hg, rfl⟩, fun a ha => ?_, ?_⟩
    · rcases B.mem_srcs T ha with ha | ⟨u, -, hu, rfl⟩
      · exact B.eval_consts T hT p s ha
      · exact hu
    · rintro K (⟨β, -, hS, u, hu, hβ, rfl⟩ | ⟨h0, -, -⟩)
      · refine ⟨_, Finset.mem_singleton_self _, Bool.eq_false_of_not_eq_true fun hz => ?_⟩
        have : B.emb T u ∈ B.srcs T v fun u => z (B.emb T u) := (B.emb_mem_srcs T).2 ⟨hu, hz⟩
        rw [hS, B.emb_mem_srcs T, hβ] at this
        cases this.2
      · rw [h0] at hg
        cases hg

/-- For every input assignment `s`, the state of the simulating BCG (with the constants ON),
restricted to `V`, is the fixed point of `B` for `s`. -/
theorem toBCG_eval_fixedPoint (y : V → Bool) : B.FixedPoint s y ↔ y = fun v => z (B.emb T v) := by
  have hfix : B.FixedPoint s fun v => z (B.emb T v) := by
    refine ⟨fun ⟨u, hu⟩ => ?_, fun v hv => ?_⟩
    · simp only [emb, hu, ↓reduceDIte, BCG.eval_inl]; rfl
    · change z (B.emb T v) = _
      rw [← B.eval_node T hT p s ⟨v, hv⟩]
      simp [emb, hv]
  exact ⟨fun hy => B.fixedPoint_unique hy hfix, fun h => h ▸ hfix⟩

end correctness

end BoolNet

/-- TeX `thm:equiv-boolean-networks` (1). For a BCG `G` and signature `s`: the consistent
states extending `s` are the fixed points of `B_G`, `x^s` is the unique one, and from any
initial state the synchronous dynamics equals `x^s` from step `d + 1` on. -/
theorem equiv_boolean_networks_bcg {F N : Type*} [Fintype F] [Fintype N]
    (G : BCG F N) (s : Signature F) :
    (∀ x, G.Consistent x ∧ Extends x s ↔ G.toBoolNet.FixedPoint (G.sigInput s) x) ∧
    (∀ x, G.toBoolNet.FixedPoint (G.sigInput s) x ↔ x = G.eval s) ∧
    (∀ x₀ t, Finset.univ.sup G.toBoolNet.depth + 1 ≤ t →
      (G.toBoolNet.step (G.sigInput s))^[t] x₀ = G.eval s) :=
  ⟨G.consistent_iff_fixedPoint s, G.eval_fixedPoint_iff s, G.step_iterate_eq_eval s⟩

/-- TeX `thm:equiv-boolean-networks` (2). For an acyclic Boolean network `B` with at least one
input there is a BCG with fundamental nodes `U ⊕ {⊤}`, `p_⊤ = 1`, and non-fundamental nodes
`V ∖ U`, such that for every input assignment `s` (with `⊤` ON) the state restricted to `V` is
the fixed point of `B` for `s`. -/
theorem equiv_boolean_networks_bn {V : Type*} [Fintype V] (B : BoolNet V) [Nonempty B.input] :
    ∃ G : BCG (B.SimFund Unit) B.SimNode, G.p (.inr ()) = 1 ∧
      ∀ s y, B.FixedPoint s y ↔ y = fun v => G.eval (B.simSig Unit s) (B.emb Unit v) :=
  ⟨B.toBCG Unit (Or.inl ⟨⟨()⟩, inferInstance⟩) fun _ => 1, rfl,
    B.toBCG_eval_fixedPoint Unit _ _⟩

/-- TeX `thm:equiv-boolean-networks` (3). If moreover every rule is `0` at the all-OFF state and
not identically `0`, no constant is needed: the nodes are those of `B`. (The fundamental nodes
are `U ⊕ ∅`.) -/
theorem equiv_boolean_networks_same_nodes {V : Type*} [Fintype V] (B : BoolNet V)
    (h : ∀ v, v ∉ B.input → B.g v (fun _ => false) = false ∧ ∃ α, B.g v α = true) :
    ∃ G : BCG (B.SimFund Empty) B.SimNode,
      ∀ s y, B.FixedPoint s y ↔ y = fun v => G.eval (B.simSig Empty s) (B.emb Empty v) :=
  ⟨B.toBCG Empty (Or.inr h) fun _ => 1, B.toBCG_eval_fixedPoint Empty _ _⟩

end CausalGraphs
