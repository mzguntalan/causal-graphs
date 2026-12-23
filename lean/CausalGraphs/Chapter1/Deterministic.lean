import CausalGraphs.Chapter1.Transparency
import CausalGraphs.Chapter1.Estimation

/-!
# Deterministic and non-deterministic BCGs

TeX (`files/chapters/c1 binary causal graphs.tex`): `def:possible-signature`,
`def:fundamentally-deterministic`, `def:observationally-deterministic`,
`thm:fundamentally-observationally-deterministic`.
-/

namespace CausalGraphs

variable {F N : Type*} [Fintype F] [Fintype N]

/-- TeX `def:possible-signature`: every node that is ON can be ON, and every node that is OFF
can be OFF. -/
def BCG.Possible (G : BCG F N) (s : Signature F) : Prop :=
  ∀ f, (s f = true → 0 < (G.p f : ℝ)) ∧ (s f = false → (G.p f : ℝ) < 1)

/-- The possible signatures are those of positive probability. -/
theorem BCG.possible_iff_sigWeight_pos (G : BCG F N) (s : Signature F) :
    G.Possible s ↔ 0 < sigWeight G.p s := by
  have factor : ∀ f, 0 ≤ if s f then (G.p f : ℝ) else 1 - G.p f := fun f => by
    split_ifs <;> simp [unitInterval.nonneg, unitInterval.le_one]
  rw [(sigWeight_nonneg G.p s).lt_iff_ne', sigWeight, Finset.prod_ne_zero_iff]
  refine ⟨fun h f _ => ?_, fun h f => ?_⟩
  · cases hs : s f
    · simpa [sub_eq_zero] using ((h f).2 hs).ne'
    · simpa using ((h f).1 hs).ne'
  · have hf := lt_of_le_of_ne (factor f) (h f (Finset.mem_univ f)).symm
    cases hs : s f <;> simp [hs] at hf ⊢ <;> exact hf

/-- TeX `def:fundamentally-deterministic`. -/
def BCG.FundamentallyDeterministic (G : BCG F N) : Prop :=
  ∀ f, (G.p f : ℝ) = 0 ∨ (G.p f : ℝ) = 1

/-- TeX `def:observationally-deterministic`: all possible signatures give the same observation. -/
def BCG.ObservationallyDeterministic (G : BCG F N) : Prop :=
  ∀ s t, G.Possible s → G.Possible t → G.obs s = G.obs t

/-- A fundamentally deterministic BCG has at most one possible signature. -/
theorem BCG.FundamentallyDeterministic.possible_unique {G : BCG F N}
    (hG : G.FundamentallyDeterministic) {s t : Signature F}
    (hs : G.Possible s) (ht : G.Possible t) : s = t := by
  have state : ∀ {r : Signature F}, G.Possible r → ∀ f, r f = true ↔ (G.p f : ℝ) = 1 := by
    intro r hr f
    rcases hG f with h | h <;> cases hrf : r f
    · simp [h]
    · exact absurd ((hr f).1 hrf) (by simp [h])
    · exact absurd ((hr f).2 hrf) (by simp [h])
    · simp [h]
  funext f
  rw [Bool.eq_iff_iff, state hs, state ht]

/-- TeX `thm:fundamentally-observationally-deterministic`. -/
theorem BCG.FundamentallyDeterministic.observationallyDeterministic {G : BCG F N}
    (hG : G.FundamentallyDeterministic) : G.ObservationallyDeterministic :=
  fun _ _ hs ht => by rw [hG.possible_unique hs ht]

end CausalGraphs
