import CausalGraphs.Chapter1.BooleanNetwork

/-!
# Every acyclic Boolean network is simulated by a BCG with a constant

TeX: `thm:equiv-boolean-networks` (2) in `files/chapters/c1 binary causal graphs.tex`.

Fundamental nodes are the inputs and `⊤`. Non-fundamental nodes are, for `v ∉ U`, the node
`v` itself, a negation node `ū` for each `u`, and a term node `t v α` for each `α : V → Bool`
(the term `⋀_{u ∈ pa v} (x_u = α_u)`; it feeds `v` iff `g_v(α) = 1`). The disjunctive normal
form used is therefore the full one over `pa v`, which is a special case of the TeX's.
Each `v` also has the edge `(⊤, v)` inhibited by a copy `⊤'` of `⊤`, which is never active; it
gives `v` an incoming edge when `g_v ≡ 0`.
-/

namespace CausalGraphs

open Classical

namespace BoolNet

variable {V : Type*} [Fintype V] (B : BoolNet V)

/-- Non-fundamental nodes of the simulating BCG. -/
inductive SimNode (B : BoolNet V)
  | main (v : {v // v ∉ B.input})
  | neg (u : V)
  | copy
  | term (v : {v // v ∉ B.input}) (α : V → Bool)

noncomputable instance : Fintype B.SimNode := by
  classical
  exact Fintype.ofEquiv ({v // v ∉ B.input} ⊕ V ⊕ ({v // v ∉ B.input} × (V → Bool)) ⊕ Unit)
    { toFun := fun
        | .inl v => .main v
        | .inr (.inl u) => .neg u
        | .inr (.inr (.inl (v, α))) => .term v α
        | .inr (.inr (.inr ())) => .copy
      invFun := fun
        | .main v => .inl v
        | .neg u => .inr (.inl u)
        | .term v α => .inr (.inr (.inl (v, α)))
        | .copy => .inr (.inr (.inr ()))
      left_inv := by rintro (_ | _ | ⟨_, _⟩ | _) <;> rfl
      right_inv := by rintro (_ | _ | _ | _) <;> rfl }

/-- Fundamental nodes: the inputs and `⊤` (`Sum.inr ()`). -/
abbrev SimFund := B.input ⊕ Unit

/-- The node `⊤`. -/
abbrev top : Node B.SimFund B.SimNode := .inl (.inr ())

/-- A node of the network, as a node of the simulating BCG. -/
noncomputable def emb (u : V) : Node B.SimFund B.SimNode :=
  if h : u ∈ B.input then .inl (.inl ⟨u, h⟩) else .inr (.main ⟨u, h⟩)

theorem emb_ne_top (u : V) : B.emb u ≠ B.top := by
  unfold emb; split <;> simp

/-- Causal edges. -/
def simEdge : Node B.SimFund B.SimNode → B.SimNode → Prop
  | a, .main v => a = B.top ∨ ∃ α, B.g v α = true ∧ a = .inr (.term v α)
  | a, .neg _ => a = B.top
  | a, .copy => a = B.top
  | a, .term _ _ => a = B.top

/-- Inhibitor edges: `simInhib c a b` means `c` inhibits `(a, b)`. -/
def simInhib : Node B.SimFund B.SimNode → Node B.SimFund B.SimNode → B.SimNode → Prop
  | c, a, .main _ => a = B.top ∧ c = .inr .copy
  | _, _, .copy => False
  | c, a, .neg u => a = B.top ∧ c = B.emb u
  | c, a, .term v α => a = B.top ∧ ∃ u ∈ B.pa v,
      (α u = false ∧ c = B.emb u) ∨ (α u = true ∧ c = .inr (.neg u))

/-- A rank that every dependency arc increases. -/
noncomputable def rank : Node B.SimFund B.SimNode → ℕ
  | .inl (.inr ()) => 0
  | .inl (.inl u) => 3 * B.depth u + 2
  | .inr .copy => 1
  | .inr (.main v) => 3 * B.depth v + 2
  | .inr (.neg u) => 3 * B.depth u + 3
  | .inr (.term v _) => 3 * B.depth v + 1

theorem rank_emb (u : V) : B.rank (B.emb u) = 3 * B.depth u + 2 := by
  unfold emb; split <;> rfl

theorem rank_lt {a b : Node B.SimFund B.SimNode} (h : dep B.simEdge B.simInhib a b) :
    B.rank a < B.rank b := by
  cases b with
  | inl _ => exact h.elim
  | inr b =>
    rcases h with he | ⟨a', hi⟩
    · cases b with
      | main v =>
        rcases he with rfl | ⟨α, -, rfl⟩ <;> simp [rank]
      | neg u => subst he; simp [rank]
      | copy => subst he; simp [rank]
      | term v α => subst he; simp [rank]
    · cases b with
      | main v => obtain ⟨-, rfl⟩ := hi; simp [rank]
      | copy => exact hi.elim
      | neg u =>
        obtain ⟨-, rfl⟩ := hi
        rw [B.rank_emb]; simp [rank]
      | term v α =>
        obtain ⟨-, u, hu, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := hi
        · have := B.depth_lt ⟨v.property, hu⟩
          change B.rank (B.emb u) < B.rank (.inr (.term v α))
          rw [B.rank_emb]; simp only [rank]; omega
        · have := B.depth_lt ⟨v.property, hu⟩; simp only [rank]; omega

/-- TeX `thm:equiv-boolean-networks` (2): the simulating BCG, with `p_⊤ = 1`
(the inputs get probability `1` too; any value works). -/
noncomputable def toBCG : BCG B.SimFund B.SimNode where
  edge := B.simEdge
  inhib := B.simInhib
  inhib_edge c a b h := by
    cases b with
    | main v => exact Or.inl h.1
    | copy => exact h.elim
    | neg u => exact h.1
    | term v α => exact h.1
  inhib_ne_source c a b h := by
    cases b with
    | main v => obtain ⟨rfl, rfl⟩ := h; simp
    | copy => exact h.elim
    | neg u => obtain ⟨rfl, rfl⟩ := h; exact B.emb_ne_top u
    | term v α =>
      obtain ⟨rfl, u, -, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := h
      · exact B.emb_ne_top u
      · simp
  obsv := Set.univ
  p _ := 1
  has_parent n := ⟨B.top, by cases n <;> simp [simEdge]⟩
  acyclic v hv := by
    have : ∀ a b, Relation.TransGen (dep B.simEdge B.simInhib) a b → B.rank a < B.rank b := by
      intro a b h
      induction h with
      | single h => exact B.rank_lt h
      | tail _ h ih => exact ih.trans (B.rank_lt h)
    exact lt_irrefl _ (this v v hv)

/-- The signature of the simulating BCG for an input assignment: `⊤` is ON. -/
def simSig (s : B.input → Bool) : Signature B.SimFund := Sum.elim s fun _ => true

theorem toBCG_p_top : B.toBCG.p (.inr ()) = 1 := rfl

/-- The nodes of the network are nodes of the simulating BCG, non-inputs among `𝓝`. -/
theorem emb_noninput (v : V) (hv : v ∉ B.input) : B.emb v = .inr (.main ⟨v, hv⟩) := by
  simp [emb, hv]

section correctness

variable (s : B.input → Bool)

local notation "z" => B.toBCG.eval (B.simSig s)

theorem eval_top : z B.top = true := by
  rw [B.toBCG.eval_inl]; rfl

theorem eval_copy : z (.inr .copy) = true :=
  (B.toBCG.eval_inr _ _).2 ⟨B.top, rfl, B.eval_top s, fun _ hc => hc.elim⟩

theorem eval_neg (u : V) : z (.inr (.neg u)) = !(z (B.emb u)) := by
  have key : z (.inr (.neg u)) = true ↔ z (B.emb u) = false := by
    rw [B.toBCG.eval_inr]
    constructor
    · rintro ⟨a, he, -, hc⟩; exact hc _ ⟨he, rfl⟩
    · intro h; exact ⟨B.top, rfl, B.eval_top s, fun c hc => hc.2 ▸ h⟩
  cases h : z (B.emb u)
  · simpa [h] using key
  · simpa [h] using key

theorem eval_term (v : {v // v ∉ B.input}) (α : V → Bool) :
    z (.inr (.term v α)) = true ↔ ∀ u ∈ B.pa v, z (B.emb u) = α u := by
  rw [B.toBCG.eval_inr]
  constructor
  · rintro ⟨a, he, -, hc⟩ u hu
    change a = B.top at he
    cases hα : α u
    · exact hc (B.emb u) ⟨he, u, hu, Or.inl ⟨hα, rfl⟩⟩
    · have := hc (.inr (.neg u)) ⟨he, u, hu, Or.inr ⟨hα, rfl⟩⟩
      rw [B.eval_neg] at this
      simpa using this
  · intro h
    refine ⟨B.top, rfl, B.eval_top s, ?_⟩
    rintro c ⟨-, u, hu, (⟨hα, rfl⟩ | ⟨hα, rfl⟩)⟩
    · rw [h u hu, hα]
    · rw [B.eval_neg, h u hu, hα]; rfl

/-- TeX `thm:equiv-boolean-networks` (2): for every input assignment `s`, the state of the
simulating BCG (with `⊤` ON), restricted to `V`, is the fixed point of `B` for `s`. -/
theorem toBCG_eval_fixedPoint (y : V → Bool) :
    B.FixedPoint s y ↔ y = fun v => B.toBCG.eval (B.simSig s) (B.emb v) := by
  have hfix : B.FixedPoint s fun v => z (B.emb v) := by
    refine ⟨fun ⟨u, hu⟩ => ?_, fun v hv => ?_⟩
    · simp only [emb, hu, ↓reduceDIte, B.toBCG.eval_inl]; rfl
    · change z (B.emb v) = _
      rw [B.emb_noninput v hv]
      have h := B.toBCG.eval_inr (B.simSig s) (.main ⟨v, hv⟩)
      have key : (∃ a, B.toBCG.active z a (.main ⟨v, hv⟩)) ↔
          B.g v (fun v => z (B.emb v)) = true := by
        constructor
        · rintro ⟨a, he, ha, hc⟩
          rcases he with rfl | ⟨α, hg, rfl⟩
          · exact absurd (hc (.inr .copy) ⟨rfl, rfl⟩) (by rw [B.eval_copy]; simp)
          · rw [← hg]
            exact B.g_dep v _ _ fun u hu => (B.eval_term s ⟨v, hv⟩ α).1 ha u hu
        · intro hg
          refine ⟨.inr (.term ⟨v, hv⟩ (fun v => z (B.emb v))), Or.inr ⟨_, hg, rfl⟩,
            (B.eval_term s _ _).2 fun _ _ => rfl, ?_⟩
          rintro c ⟨h, -⟩
          cases h
      cases hz : z (.inr (.main ⟨v, hv⟩)) <;> cases hg : B.g v (fun v => z (B.emb v)) <;>
        simp_all
  exact ⟨fun hy => B.fixedPoint_unique hy hfix, fun h => h ▸ hfix⟩

end correctness

end BoolNet

end CausalGraphs

namespace CausalGraphs

open Classical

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

/-- TeX `thm:equiv-boolean-networks` (2). For an acyclic Boolean network `B` there is a BCG
with fundamental nodes `U ⊕ {⊤}`, `p_⊤ = 1`, in which every non-input of `B` is a
non-fundamental node, such that for every input assignment `s` (with `⊤` ON) the state
restricted to `V` is the fixed point of `B` for `s`. -/
theorem equiv_boolean_networks_bn {V : Type*} [Fintype V] (B : BoolNet V) :
    ∃ G : BCG B.SimFund B.SimNode, G.p (.inr ()) = 1 ∧
      (∀ v, v ∉ B.input → ∃ n, B.emb v = .inr n) ∧
      ∀ s y, B.FixedPoint s y ↔ y = fun v => G.eval (B.simSig s) (B.emb v) :=
  ⟨B.toBCG, B.toBCG_p_top, fun v hv => ⟨_, B.emb_noninput v hv⟩, B.toBCG_eval_fixedPoint⟩

end CausalGraphs
