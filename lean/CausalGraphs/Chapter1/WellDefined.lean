import CausalGraphs.Chapter1.Basic

/-!
# Well-definedness of the propagation rule

TeX: `thm:well-defined` in `files/chapters/c1 binary causal graphs.tex`:
for every signature there is exactly one consistent state extending it.

Proof idea: on a finite type, an acyclic relation is well-founded, so the state of a node
can be defined by recursion on the dependency graph (the sources of its incoming
edges and of the blocking edges on them first).
-/

namespace CausalGraphs

variable {F N : Type*} [Fintype F] [Fintype N]

/-- The dependency graph of a BCG is well-founded (finite + acyclic). -/
theorem BCG.dep_wf (G : BCG F N) : WellFounded (dep G.edge G.block) := by
  let R := Relation.TransGen (dep G.edge G.block)
  have : IsTrans (Node F N) R := ⟨fun _ _ _ => Relation.TransGen.trans⟩
  have : Std.Irrefl R := ⟨G.acyclic⟩
  exact Subrelation.wf (fun h => Relation.TransGen.single h)
    (Finite.wellFounded_of_trans_of_irrefl R)

open Classical in
/-- The state produced by a signature, computed by recursion on the dependency graph. -/
noncomputable def BCG.eval (G : BCG F N) (s : Signature F) : State F N :=
  G.dep_wf.fix fun v IH =>
    match v, IH with
    | .inl f, _ => s f
    | .inr n, IH =>
      decide (∃ S, ∃ h : G.edge S n, (∀ a, ∀ ha : a ∈ S, IH a (Or.inl ⟨S, h, ha⟩) = true) ∧
        ∀ K, ∀ hK : G.block K S n, ∃ c, ∃ hc : c ∈ K, IH c (Or.inr ⟨K, S, hK, hc⟩) = false)

theorem BCG.eval_inl (G : BCG F N) (s : Signature F) (f : F) : G.eval s (.inl f) = s f := by
  rw [BCG.eval, WellFounded.fix_eq]

theorem BCG.eval_inr (G : BCG F N) (s : Signature F) (n : N) :
    G.eval s (.inr n) = true ↔ ∃ S, G.active (G.eval s) S n := by
  classical
  rw [BCG.eval, WellFounded.fix_eq]
  simp only [decide_eq_true_eq, BCG.active, exists_prop]

/-- Existence: `eval s` is consistent and extends `s`. -/
theorem BCG.eval_consistent (G : BCG F N) (s : Signature F) :
    G.Consistent (G.eval s) ∧ Extends (G.eval s) s :=
  ⟨G.eval_inr s, G.eval_inl s⟩

/-- Uniqueness: two consistent states with the same signature are equal. -/
theorem BCG.consistent_unique (G : BCG F N) {x y : State F N}
    (hx : G.Consistent x) (hy : G.Consistent y) (hs : ∀ f, x (.inl f) = y (.inl f)) : x = y := by
  funext v
  induction v using G.dep_wf.induction with
  | _ v IH =>
    cases v with
    | inl f => exact hs f
    | inr n =>
      have key : x (.inr n) = true ↔ y (.inr n) = true := by
        rw [hx, hy]
        exact exists_congr fun S => G.active_congr IH S
      cases h1 : x (.inr n) <;> cases h2 : y (.inr n) <;> simp_all

/-- **Well-definedness.** For every signature there is exactly one consistent state extending it. -/
theorem well_defined (G : BCG F N) (s : Signature F) :
    ∃! x : State F N, G.Consistent x ∧ Extends x s :=
  ⟨G.eval s, G.eval_consistent s, fun _ ⟨hy, he⟩ =>
    G.consistent_unique hy (G.eval_consistent s).1 fun f => by rw [he f, G.eval_inl]⟩

/-! ## Forcing -/

open Classical in
/-- The state produced by a signature under a forcing. -/
noncomputable def BCG.evalUnder (G : BCG F N) (ι : G.Forcing) (s : Signature F) : State F N :=
  G.dep_wf.fix fun v IH =>
    match v, IH with
    | .inl f, _ => s f
    | .inr n, IH => (ι.val n).getD <|
      decide (∃ S, ∃ h : G.edge S n, (∀ a, ∀ ha : a ∈ S, IH a (Or.inl ⟨S, h, ha⟩) = true) ∧
        ∀ K, ∀ hK : G.block K S n, ∃ c, ∃ hc : c ∈ K, IH c (Or.inr ⟨K, S, hK, hc⟩) = false)

theorem BCG.evalUnder_inl (G : BCG F N) (ι : G.Forcing) (s : Signature F) (f : F) :
    G.evalUnder ι s (.inl f) = s f := by
  rw [BCG.evalUnder, WellFounded.fix_eq]

open Classical in
theorem BCG.evalUnder_inr (G : BCG F N) (ι : G.Forcing) (s : Signature F) (n : N) :
    G.evalUnder ι s (.inr n) =
      (ι.val n).getD (decide (∃ S, G.active (G.evalUnder ι s) S n)) := by
  have h : G.evalUnder ι s (.inr n) = (ι.val n).getD
      (decide (∃ S, ∃ _ : G.edge S n, (∀ a, ∀ _ : a ∈ S, G.evalUnder ι s a = true) ∧
        ∀ K, ∀ _ : G.block K S n, ∃ c, ∃ _ : c ∈ K, G.evalUnder ι s c = false)) := by
    conv_lhs => rw [BCG.evalUnder, WellFounded.fix_eq]
    rfl
  rw [h]
  refine congrArg _ (decide_eq_decide.2 ?_)
  simp only [BCG.active, exists_prop]

/-- Existence under a forcing. -/
theorem BCG.evalUnder_consistent (G : BCG F N) (ι : G.Forcing) (s : Signature F) :
    G.ConsistentUnder ι (G.evalUnder ι s) ∧ Extends (G.evalUnder ι s) s := by
  classical
  refine ⟨fun n => ?_, G.evalUnder_inl ι s⟩
  have hn := G.evalUnder_inr ι s n
  cases h : ι.val n with
  | some v => simpa [h] using hn
  | none =>
    rw [h, Option.getD_none] at hn
    simp only [hn, decide_eq_true_eq]

/-- Uniqueness under a forcing. -/
theorem BCG.consistentUnder_unique (G : BCG F N) {ι : G.Forcing} {x y : State F N}
    (hx : G.ConsistentUnder ι x) (hy : G.ConsistentUnder ι y)
    (hs : ∀ f, x (.inl f) = y (.inl f)) : x = y := by
  funext v
  induction v using G.dep_wf.induction with
  | _ v IH =>
    cases v with
    | inl f => exact hs f
    | inr n =>
      have hx := hx n
      have hy := hy n
      cases h : ι.val n with
      | some v => simp only [h] at hx hy; rw [hx, hy]
      | none =>
        simp only [h] at hx hy
        rw [Bool.eq_iff_iff, hx, hy]
        exact exists_congr fun S => G.active_congr IH S

/-- TeX `thm:well-defined`: for every forcing and every signature there is exactly one state that
is consistent under the forcing and extends the signature. -/
theorem well_defined_under (G : BCG F N) (ι : G.Forcing) (s : Signature F) :
    ∃! x : State F N, G.ConsistentUnder ι x ∧ Extends x s :=
  ⟨G.evalUnder ι s, G.evalUnder_consistent ι s, fun _ ⟨hy, he⟩ =>
    G.consistentUnder_unique hy (G.evalUnder_consistent ι s).1 fun f => by
      rw [he f, (G.evalUnder_consistent ι s).2 f]⟩

/-- If no node is forced, the state is `x^s`. -/
theorem BCG.evalUnder_noForcing (G : BCG F N) (s : Signature F) :
    G.evalUnder G.noForcing s = G.eval s :=
  G.consistent_unique (G.evalUnder_consistent G.noForcing s).1 (G.eval_consistent s).1 fun f => by
    rw [(G.evalUnder_consistent G.noForcing s).2 f, G.eval_inl]

end CausalGraphs
