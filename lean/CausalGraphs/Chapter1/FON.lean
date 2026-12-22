import CausalGraphs.Chapter1.Transparency

/-!
# Fundamental Observation Node (FON) sets

TeX (`files/chapters/c1 binary causal graphs.tex`): `def:fon-set`, `def:trivial-node`,
`def:trivial-fon`, `prop:trivial-node-unique-f`, `prop:trivial-fon-is-fon`,
`thm:trivial-fon-exists`, `thm:trivial-fon-unique`.

FON sets are defined for any BCG as subsets of `𝓝`; the TeX states them for a fully
observable `G*`, where `𝓞 = 𝓝`, so "subset of `𝓞`" and "subset of `𝓝`" agree.
-/

namespace CausalGraphs

variable {F N : Type*} [Fintype F] [Fintype N]

/-- TeX `def:fon-set`: `O` is a FON set — replacing the observable nodes by `O` keeps `G`
transparent, i.e. `O` determines the signature. -/
def BCG.IsFON (G : BCG F N) (O : Set N) : Prop := G.Determines O

/-- TeX `def:fon-set`: the FON family. -/
def BCG.fonFamily (G : BCG F N) : Set (Set N) := {O | G.IsFON O}

/-- TeX `def:trivial-node`: `n` is a trivial node for `f` — it always has the state of `f`. -/
def BCG.IsTrivialFor (G : BCG F N) (n : N) (f : F) : Prop :=
  ∀ s : Signature F, G.eval s (.inr n) = s f

/-- TeX `def:trivial-node`: `n` is trivial if it is trivial for some fundamental node. -/
def BCG.IsTrivial (G : BCG F N) (n : N) : Prop := ∃ f, G.IsTrivialFor n f

/-- TeX `def:trivial-fon`: `O` consists of exactly one trivial node for each fundamental node. -/
def BCG.IsTrivialFON (G : BCG F N) (O : Set N) : Prop :=
  ∃ φ : F → N, (∀ f, G.IsTrivialFor (φ f) f) ∧ Set.range φ = O

/-- TeX `def:trivial-fon`: a non-trivial FON set contains no trivial node. -/
def BCG.IsNonTrivialFON (G : BCG F N) (O : Set N) : Prop :=
  G.IsFON O ∧ ∀ n ∈ O, ¬ G.IsTrivial n

/-- TeX `prop:trivial-node-unique-f`: a node is trivial for at most one fundamental node. -/
theorem BCG.IsTrivialFor.unique (G : BCG F N) {n : N} {f g : F}
    (hf : G.IsTrivialFor n f) (hg : G.IsTrivialFor n g) : f = g := by
  classical
  have := (hf fun x => decide (x = f)).symm.trans (hg fun x => decide (x = f))
  simpa [eq_comm] using this

/-- TeX `prop:trivial-fon-is-fon`: every trivial FON set is a FON set. -/
theorem BCG.IsTrivialFON.isFON (G : BCG F N) {O : Set N} (h : G.IsTrivialFON O) :
    G.IsFON O := by
  obtain ⟨φ, hφ, rfl⟩ := h
  intro s t hst
  funext f
  have := congrFun hst ⟨φ f, f, rfl⟩
  simp only [BCG.obsOn] at this
  rwa [hφ f s, hφ f t] at this

/-- TeX `thm:trivial-fon-exists`: a trivial FON set exists iff every fundamental node has a
trivial node. -/
theorem trivialFON_exists_iff (G : BCG F N) :
    (∃ O, G.IsTrivialFON O) ↔ ∀ f, ∃ n, G.IsTrivialFor n f := by
  constructor
  · rintro ⟨O, φ, hφ, -⟩ f
    exact ⟨φ f, hφ f⟩
  · intro h
    choose φ hφ using h
    exact ⟨Set.range φ, φ, hφ, rfl⟩

/-- TeX `thm:trivial-fon-unique`: the trivial FON set is unique iff every fundamental node has
exactly one trivial node. -/
theorem trivialFON_unique_iff (G : BCG F N) :
    (∃! O, G.IsTrivialFON O) ↔ ∀ f, ∃! n, G.IsTrivialFor n f := by
  constructor
  · rintro ⟨O, ⟨φ, hφ, rfl⟩, huniq⟩ f
    refine ⟨φ f, hφ f, fun n hn => ?_⟩
    by_contra hne
    -- swap `φ f` for `n`: another trivial FON set, which must equal `range φ`
    classical
    let ψ : F → N := Function.update φ f n
    have hψ : ∀ g, G.IsTrivialFor (ψ g) g := by
      intro g
      by_cases hg : g = f
      · subst hg; simpa [ψ] using hn
      · simpa [ψ, hg] using hφ g
    have hrange := huniq (Set.range ψ) ⟨ψ, hψ, rfl⟩
    have : n ∈ Set.range φ := hrange ▸ ⟨f, by simp [ψ]⟩
    obtain ⟨g, hg⟩ := this
    have hgf : g = f := BCG.IsTrivialFor.unique G (hg ▸ hφ g) hn
    exact hne (hgf ▸ hg).symm
  · intro h
    choose φ hφ huniq using h
    refine ⟨Set.range φ, ⟨φ, hφ, rfl⟩, ?_⟩
    rintro O ⟨ψ, hψ, rfl⟩
    have : ψ = φ := funext fun f => huniq f (ψ f) (hψ f)
    rw [this]

/-- TeX `ex:private-detectors`: nodes whose only incoming causal edge is an edge from `f` that is not
blocked
are trivial for `f`, and together they form a trivial FON set. -/
theorem privateDetectors_isTrivialFON (G : BCG F N) {det : F → N}
    (h : PrivateDetectors G det) : G.IsTrivialFON (Set.range det) :=
  ⟨det, fun f s => by rw [detector_eq G h (G.eval_consistent s).1, G.eval_inl], rfl⟩

end CausalGraphs
