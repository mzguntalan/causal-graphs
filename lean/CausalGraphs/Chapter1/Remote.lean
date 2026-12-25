import CausalGraphs.Chapter1.Control

/-! Chapter 1, prop:cs-phys-remote. -/
namespace CausalGraphs.BCG
open Finset Classical
variable {F N : Type*} [Fintype F] [Fintype N] (G : BCG F N)

theorem unchangedAway (i j : G.Forcing) (s : Signature F) (n : N)
    (same : ∀ m, m ≠ n → i.val m = j.val m)
    (u : Node F N) (ne : u ≠ .inr n)
    (away : ¬ Relation.TransGen (dep G.edge G.block) (.inr n) u) :
    G.evalUnder i s u = G.evalUnder j s u := by
  induction u using G.dep_wf.induction with
  | _ u ih =>
    cases u with
    | inl f => rw [evalUnder_inl, evalUnder_inl]
    | inr b =>
      rw [evalUnder_inr, evalUnder_inr, same b (fun e => ne (congrArg Sum.inr e))]
      refine congrArg _ (decide_eq_decide.mpr (exists_congr fun S =>
        G.active_congr (fun v hv => ih v hv ?_ ?_) S))
      · rintro rfl
        exact away (.single hv)
      · exact fun path => away (.tail path hv)

private theorem threeWins (a b c d : Bool) (w : ℝ) (hw : 0 ≤ w) :
    (if (a ^^ c) = false then w else 0) + (if (a ^^ d) = false then w else 0) +
    (if (b ^^ c) = false then w else 0) + (if (b ^^ d) = true then w else 0) ≤ 3*w := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp <;> linarith

/-- prop:cs-phys-remote. The four forcings differ only at their respective inputs. -/
theorem remoteInfluence [DecidableEq F] (x y a b : N) (ha : a ≠ y) (hb : b ≠ x)
    (i : Bool → Bool → G.Forcing)
    (fx : ∀ u v n, n ≠ x → (i u v).val n = (i false v).val n)
    (fy : ∀ u v n, n ≠ y → (i u v).val n = (i u false).val n)
    (q : ℝ) (hq : q < 1/4)
    (win : ∀ u v, sigProb G.p (fun s =>
      (G.evalUnder (i u v) s (.inr a) ^^ G.evalUnder (i u v) s (.inr b)) = (u && v)) = 1-q) :
    Relation.TransGen (dep G.edge G.block) (.inr y) (.inr a) ∨
    Relation.TransGen (dep G.edge G.block) (.inr x) (.inr b) := by
  by_contra! h
  have bound : (1-q) + (1-q) + (1-q) + (1-q) ≤ 3 * 1 := by
    calc
      _ = _ := congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (congrArg₂ (· + ·) (win false false).symm (win false true).symm)
        (win true false).symm) (win true true).symm
      _ ≤ _ := by
        simp only [sigProb, sum_filter, ← sum_add_distrib]
        rw [← sum_sigWeight G.p, mul_sum]
        apply sum_le_sum
        intro s _
        have A := fun u => G.unchangedAway (i u true) (i u false) s y (fy u true)
          (.inr a) (by simp [ha]) h.1
        have B := fun v => G.unchangedAway (i true v) (i false v) s x (fx true v)
          (.inr b) (by simp [hb]) h.2
        simp only [A, B, Bool.false_and, Bool.true_and]
        exact threeWins _ _ _ _ _ (sigWeight_nonneg G.p s)
  linarith

end CausalGraphs.BCG
