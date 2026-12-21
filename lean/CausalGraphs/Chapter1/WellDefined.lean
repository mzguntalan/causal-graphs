import CausalGraphs.Chapter1.Basic

/-!
# Well-definedness of the propagation rule

TeX: `thm:well-defined` in `files/chapters/c1 binary causal graphs.tex`:
for every signature there is exactly one consistent state extending it.

Proof idea: on a finite type, an acyclic relation is well-founded, so the state of a node
can be defined by recursion on the dependency graph (its parents and inhibitors first).
-/

namespace CausalGraphs

variable {F N : Type*} [Fintype F] [Fintype N]

/-- The dependency graph of a BCG is well-founded (finite + acyclic). -/
theorem BCG.dep_wf (G : BCG F N) : WellFounded (dep G.edge G.inhib) := by
  let R := Relation.TransGen (dep G.edge G.inhib)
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
      decide (∃ a, ∃ h : G.edge a n, IH a (Or.inl h) = true ∧
        ∀ c, ∀ hc : G.inhib c a n, IH c (Or.inr ⟨a, hc⟩) = false)

theorem BCG.eval_inl (G : BCG F N) (s : Signature F) (f : F) : G.eval s (.inl f) = s f := by
  rw [BCG.eval, WellFounded.fix_eq]

theorem BCG.eval_inr (G : BCG F N) (s : Signature F) (n : N) :
    G.eval s (.inr n) = true ↔ ∃ a, G.active (G.eval s) a n := by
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
        unfold BCG.active
        constructor
        · rintro ⟨a, he, ha, hc⟩
          refine ⟨a, he, (IH a (Or.inl he)) ▸ ha, fun c hci => ?_⟩
          rw [← IH c (Or.inr ⟨a, hci⟩)]; exact hc c hci
        · rintro ⟨a, he, ha, hc⟩
          refine ⟨a, he, (IH a (Or.inl he)).symm ▸ ha, fun c hci => ?_⟩
          rw [IH c (Or.inr ⟨a, hci⟩)]; exact hc c hci
      cases h1 : x (.inr n) <;> cases h2 : y (.inr n) <;> simp_all

/-- **Well-definedness.** For every signature there is exactly one consistent state extending it. -/
theorem well_defined (G : BCG F N) (s : Signature F) :
    ∃! x : State F N, G.Consistent x ∧ Extends x s :=
  ⟨G.eval s, G.eval_consistent s, fun _ ⟨hy, he⟩ =>
    G.consistent_unique hy (G.eval_consistent s).1 fun f => by rw [he f, G.eval_inl]⟩

end CausalGraphs
