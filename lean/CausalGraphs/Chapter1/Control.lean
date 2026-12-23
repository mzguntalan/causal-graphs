import CausalGraphs.Chapter1.Independence

/-!
# Control equivalence

TeX (`files/chapters/c1 binary causal graphs.tex`): `def:observation-under-forcing`,
`def:control-equivalent`, `prop:control-implies-observational`.
-/

namespace CausalGraphs

variable {F N F' N' : Type*} [Fintype F] [Fintype N] [Fintype F'] [Fintype N']
  [DecidableEq F] [DecidableEq F']

/-- TeX `def:observation-under-forcing`: the observation `obs_{G,ι}(s)`. -/
noncomputable def BCG.obsUnder (G : BCG F N) (ι : G.Forcing) (s : Signature F) : G.obsv → Bool :=
  fun n => G.evalUnder ι s (.inr n)

open Classical in
/-- TeX `def:observation-under-forcing`: the distribution `P_{G,ι}`. -/
noncomputable def BCG.obsProbUnder (G : BCG F N) (ι : G.Forcing) (o : G.obsv → Bool) : ℝ :=
  ∑ s with G.obsUnder ι s = o, sigWeight G.p s

/-- If no node is forced, `P_{G,ι} = P_G`. -/
theorem BCG.obsProbUnder_noForcing (G : BCG F N) : G.obsProbUnder G.noForcing = G.obsProb := by
  have h : G.obsUnder G.noForcing = G.obs := by
    funext s n
    simp only [BCG.obsUnder, G.evalUnder_noForcing]
    rfl
  funext o
  unfold BCG.obsProbUnder BCG.obsProb
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext s
  simp only [Finset.mem_filter, h]

/-- TeX `def:control-equivalent`: `P_{G,ι} = P_{G',ι}` for every forcing `ι`. The TeX uses the
same observable and controllable sets for both BCGs; here they are identified by `e`, and `ι`, `ι'`
are the same forcing under this identification. -/
def BCG.CtrlEquiv (G : BCG F N) (G' : BCG F' N') (e : G.obsv ≃ G'.obsv) : Prop :=
  (∀ n : G.obsv, (n : N) ∈ G.ctrl ↔ (e n : N') ∈ G'.ctrl) ∧
    ∀ (ι : G.Forcing) (ι' : G'.Forcing), (∀ n : G.obsv, ι.val n = ι'.val (e n)) →
      ∀ o : G'.obsv → Bool, G.obsProbUnder ι (o ∘ e) = G'.obsProbUnder ι' o

/-- TeX `prop:control-implies-observational`. -/
theorem BCG.CtrlEquiv.obsEquiv {G : BCG F N} {G' : BCG F' N'} {e : G.obsv ≃ G'.obsv}
    (h : G.CtrlEquiv G' e) : G.ObsEquiv G' e := fun o => by
  rw [← G.obsProbUnder_noForcing, ← G'.obsProbUnder_noForcing]
  exact h.2 _ _ (fun _ => rfl) o

end CausalGraphs
