import CausalGraphs.Chapter1.TrivialDetermination

/-!
# Observation and transparency

TeX (`files/chapters/c1 binary causal graphs.tex`): `def:observation`, `def:transparency`,
`lem:observation-monotone`, `thm:possibly-transparent`, `cor:trivial-transparent`.
-/

namespace CausalGraphs

variable {F N : Type*} [Fintype F] [Fintype N]

/-- Observation of a signature on a set `O` of non-fundamental nodes. -/
noncomputable def BCG.obsOn (G : BCG F N) (O : Set N) (s : Signature F) : O → Bool :=
  fun n => G.eval s (.inr n)

/-- `O` determines the signature: different signatures give different observations on `O`. -/
def BCG.Determines (G : BCG F N) (O : Set N) : Prop := Function.Injective (G.obsOn O)

/-- The observation `obs_G(s)` (TeX: `def:observation`). -/
noncomputable def BCG.obs (G : BCG F N) : Signature F → G.obsv → Bool := G.obsOn G.obsv

/-- TeX `def:transparency`: the observable nodes determine the signature. -/
def BCG.Transparent (G : BCG F N) : Prop := Function.Injective G.obs

/-- TeX `def:transparency`: some choice of observable nodes makes `G` transparent. -/
def BCG.PossiblyTransparent (G : BCG F N) : Prop :=
  ∃ O : Set N, ({ G with obsv := O } : BCG F N).Transparent

/-- The fully observable version of `G`. -/
def BCG.fullyObserved (G : BCG F N) : BCG F N := { G with obsv := Set.univ }

/-- `eval` does not depend on which nodes are observable. -/
theorem BCG.eval_withObsv (G : BCG F N) (O : Set N) :
    ({ G with obsv := O } : BCG F N).eval = G.eval := by
  funext s
  let G' : BCG F N := { G with obsv := O }
  have h' := G'.eval_consistent s
  exact G.consistent_unique h'.1 (G.eval_consistent s).1
    (fun f => by rw [h'.2 f, G.eval_inl])

theorem BCG.transparent_withObsv (G : BCG F N) (O : Set N) :
    ({ G with obsv := O } : BCG F N).Transparent ↔ G.Determines O := by
  unfold BCG.Transparent BCG.Determines BCG.obs BCG.obsOn
  rw [G.eval_withObsv O]

/-- **Monotonicity** (TeX `lem:observation-monotone`): observing more never hurts. -/
theorem BCG.Determines.mono (G : BCG F N) {O O' : Set N} (hsub : O ⊆ O')
    (h : G.Determines O) : G.Determines O' := by
  intro s t hst
  apply h
  funext ⟨n, hn⟩
  exact congrFun hst ⟨n, hsub hn⟩

/-- TeX `thm:possibly-transparent`:
`G` is possibly transparent iff its fully observable version is transparent. -/
theorem possiblyTransparent_iff (G : BCG F N) :
    G.PossiblyTransparent ↔ G.fullyObserved.Transparent := by
  constructor
  · rintro ⟨O, hO⟩
    rw [BCG.transparent_withObsv] at hO
    exact (BCG.transparent_withObsv G Set.univ).2 (BCG.Determines.mono G (Set.subset_univ O) hO)
  · intro h
    exact ⟨Set.univ, h⟩

/-- TeX `cor:trivial-transparent`:
observable trivial detectors for every fundamental node make `G` transparent. -/
theorem transparent_of_privateDetectors (G : BCG F N) {det : F → N}
    (h : PrivateDetectors G det) (hobs : ∀ f, det f ∈ G.obsv) : G.Transparent := by
  intro s t hst
  funext f
  have := congrFun hst ⟨det f, hobs f⟩
  simp only [BCG.obs, BCG.obsOn] at this
  rwa [detector_eq G h (G.eval_consistent s).1, detector_eq G h (G.eval_consistent t).1,
    G.eval_inl, G.eval_inl] at this

end CausalGraphs
