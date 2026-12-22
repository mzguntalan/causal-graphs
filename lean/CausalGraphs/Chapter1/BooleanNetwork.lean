import CausalGraphs.Chapter1.WellDefined

/-!
# Boolean networks

TeX (`files/chapters/c1 binary causal graphs.tex`): `def:boolean-network`, `def:bn-of-bcg`,
`thm:equiv-boolean-networks` (part 1).

`g v` is given for every node; for inputs it is never used (the TeX only gives `g_v` for
`v ∉ U`). The arc relation `u → v` is `v ∉ U ∧ u ∈ pa v`.
-/

namespace CausalGraphs

open Classical

/-- TeX `def:boolean-network`: an acyclic Boolean network with inputs. -/
structure BoolNet (V : Type*) [Fintype V] where
  /-- the inputs `U ⊆ V` -/
  input : Set V
  /-- the coordinates `g v` depends on -/
  pa : V → Set V
  /-- the update functions -/
  g : V → (V → Bool) → Bool
  /-- `g v` depends only on the coordinates in `pa v` -/
  g_dep : ∀ v x y, (∀ u ∈ pa v, x u = y u) → g v x = g v y
  /-- the relation `u → v ⇔ u ∈ pa v` (for `v ∉ U`) is acyclic -/
  acyclic : ∀ v, ¬ Relation.TransGen (fun u w => w ∉ input ∧ u ∈ pa w) v v

namespace BoolNet

variable {V : Type*} [Fintype V] (B : BoolNet V)

/-- The arc relation `u → v`. -/
def arc (u v : V) : Prop := v ∉ B.input ∧ u ∈ B.pa v

/-- TeX `def:boolean-network`: `x` is a fixed point for the input assignment `s`. -/
def FixedPoint (s : B.input → Bool) (x : V → Bool) : Prop :=
  (∀ u : B.input, x u = s u) ∧ ∀ v, v ∉ B.input → x v = B.g v x

/-- TeX `def:boolean-network`: one step of the synchronous dynamics with input `s`. -/
noncomputable def step (s : B.input → Bool) (x : V → Bool) : V → Bool :=
  fun v => if h : v ∈ B.input then s ⟨v, h⟩ else B.g v x

theorem arc_wf : WellFounded B.arc := by
  let R := Relation.TransGen B.arc
  have : IsTrans V R := ⟨fun _ _ _ => Relation.TransGen.trans⟩
  have : Std.Irrefl R := ⟨B.acyclic⟩
  exact Subrelation.wf (fun h => Relation.TransGen.single h)
    (Finite.wellFounded_of_trans_of_irrefl R)

/-- Fixed points are unique. -/
theorem fixedPoint_unique {s : B.input → Bool} {x y : V → Bool}
    (hx : B.FixedPoint s x) (hy : B.FixedPoint s y) : x = y := by
  funext v
  induction v using B.arc_wf.induction with
  | _ v IH =>
    by_cases h : v ∈ B.input
    · exact (hx.1 ⟨v, h⟩).trans (hy.1 ⟨v, h⟩).symm
    · rw [hx.2 v h, hy.2 v h]
      exact B.g_dep v x y fun u hu => IH u ⟨h, hu⟩

/-- Length of the longest arc path ending at `v`. -/
noncomputable def depth : V → ℕ :=
  B.arc_wf.fix fun v IH => Finset.univ.sup fun u => if h : B.arc u v then IH u h + 1 else 0

theorem depth_lt {u v : V} (h : B.arc u v) : B.depth u < B.depth v := by
  have : B.depth v = Finset.univ.sup fun u => if h : B.arc u v then B.depth u + 1 else 0 := by
    rw [depth, WellFounded.fix_eq]
  rw [this]
  have := Finset.le_sup (f := fun u => if h : B.arc u v then B.depth u + 1 else 0)
    (Finset.mem_univ u)
  simp only [h, ↓reduceDIte] at this
  omega

end BoolNet

variable {F N : Type*} [Fintype F] [Fintype N]

/-- TeX `def:bn-of-bcg`: the Boolean network `B_G` of a BCG. Inputs are the fundamental nodes,
`pa n` is the set of `u ≺ n`, and `g_n(x) = 1` iff some incoming edge of `n` is active in `x`. -/
noncomputable def BCG.toBoolNet (G : BCG F N) : BoolNet (Node F N) where
  input := Set.range Sum.inl
  pa v := {u | dep G.edge G.inhib u v}
  g v x := match v with
    | .inl _ => false
    | .inr n => decide (∃ a, G.active x a n)
  g_dep v x y h := by
    cases v with
    | inl _ => rfl
    | inr n =>
      simp only [decide_eq_decide]
      unfold BCG.active
      constructor <;> rintro ⟨a, he, ha, hc⟩
      · refine ⟨a, he, (h a (Or.inl he)) ▸ ha, fun c hci => ?_⟩
        rw [← h c (Or.inr ⟨a, hci⟩)]; exact hc c hci
      · refine ⟨a, he, (h a (Or.inl he)).symm ▸ ha, fun c hci => ?_⟩
        rw [h c (Or.inr ⟨a, hci⟩)]; exact hc c hci
  acyclic v hv := G.acyclic v (Relation.TransGen.mono (fun _ _ h => h.2) _ _ hv)

/-- The input assignment of `B_G` given by a signature. -/
def BCG.sigInput (G : BCG F N) (s : Signature F) : G.toBoolNet.input → Bool :=
  fun u => match u.val with
    | .inl f => s f
    | .inr _ => false

theorem BCG.toBoolNet_inr_not_input (G : BCG F N) (n : N) :
    (Sum.inr n : Node F N) ∉ G.toBoolNet.input := by
  rintro ⟨f, hf⟩; cases hf

/-- TeX `thm:equiv-boolean-networks` (1), first half: consistent states extending `s` are
exactly the fixed points of `B_G` for `s`. -/
theorem BCG.consistent_iff_fixedPoint (G : BCG F N) (s : Signature F) (x : State F N) :
    G.Consistent x ∧ Extends x s ↔ G.toBoolNet.FixedPoint (G.sigInput s) x := by
  constructor
  · rintro ⟨hc, he⟩
    refine ⟨fun ⟨u, f, hf⟩ => ?_, fun v hv => ?_⟩
    · subst hf; exact he f
    · cases v with
      | inl f => exact absurd ⟨f, rfl⟩ hv
      | inr n =>
        change x (.inr n) = decide (∃ a, G.active x a n)
        cases h : x (.inr n)
        · exact (decide_eq_false fun hp => by simp [(hc n).2 hp] at h).symm
        · exact (decide_eq_true ((hc n).1 h)).symm
  · rintro ⟨hi, hg⟩
    refine ⟨fun n => ?_, fun f => hi ⟨.inl f, f, rfl⟩⟩
    have := hg (.inr n) (G.toBoolNet_inr_not_input n)
    change x (.inr n) = decide (∃ a, G.active x a n) at this
    rw [this, decide_eq_true_iff]

/-- `x^s` is the unique fixed point of `B_G` for `s`. -/
theorem BCG.eval_fixedPoint_iff (G : BCG F N) (s : Signature F) (x : State F N) :
    G.toBoolNet.FixedPoint (G.sigInput s) x ↔ x = G.eval s := by
  rw [← G.consistent_iff_fixedPoint]
  exact ⟨fun ⟨hc, he⟩ => G.consistent_unique hc (G.eval_consistent s).1
      fun f => by rw [he f, G.eval_inl],
    fun h => h ▸ G.eval_consistent s⟩

/-- TeX `thm:equiv-boolean-networks` (1), second half: from any initial state, the synchronous
dynamics of `B_G` equals `x^s` from step `d + 1` on, `d` the longest dependency path. -/
theorem BCG.step_iterate_eq_eval (G : BCG F N) (s : Signature F) (x₀ : State F N) (t : ℕ)
    (ht : Finset.univ.sup G.toBoolNet.depth + 1 ≤ t) :
    (G.toBoolNet.step (G.sigInput s))^[t] x₀ = G.eval s := by
  have key : ∀ v t, G.toBoolNet.depth v + 1 ≤ t →
      ((G.toBoolNet.step (G.sigInput s))^[t] x₀) v = G.eval s v := by
    intro v
    induction v using G.toBoolNet.arc_wf.induction with
    | _ v IH =>
      intro t ht
      obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      rw [Function.iterate_succ_apply']
      cases v with
      | inl f =>
        simp [BoolNet.step, BCG.sigInput, G.eval_inl, BCG.toBoolNet]
      | inr n =>
        have hn := G.toBoolNet_inr_not_input n
        simp only [BoolNet.step, hn, ↓reduceDIte]
        have hfix := ((G.eval_fixedPoint_iff s _).2 rfl).2 (.inr n) hn
        rw [hfix]
        apply G.toBoolNet.g_dep
        intro u hu
        exact IH u ⟨hn, hu⟩ t (by have := G.toBoolNet.depth_lt ⟨hn, hu⟩; omega)
  funext v
  have hv := Finset.le_sup (f := G.toBoolNet.depth) (Finset.mem_univ v)
  exact key v t (by omega)

end CausalGraphs
