import CausalGraphs.Chapter1.Control

/-!
# Fundamental observation nodes of equivalent BCGs

TeX (`files/chapters/c1 binary causal graphs.tex`): `prop:simplification-fon`.
-/

namespace CausalGraphs

variable {F N F' N' : Type*} [Fintype F] [Fintype N] [Fintype F'] [Fintype N']
  [DecidableEq F] [DecidableEq F']

/-- The observation of `s` on a set `Q` of observable nodes. -/
noncomputable def BCG.obsIn (G : BCG F N) (Q : Set G.obsv) (s : Signature F) : Q → Bool :=
  fun n => G.obs s n

/-- `Q` determines the signature. -/
def BCG.DeterminesIn (G : BCG F N) (Q : Set G.obsv) : Prop := Function.Injective (G.obsIn Q)

/-- Without degenerate fundamental nodes, equivalent BCGs have the same possible observations. -/
theorem BCG.ObsEquiv.exists_obs_eq {G : BCG F N} {G' : BCG F' N'} {e : G.obsv ≃ G'.obsv}
    (h : G.ObsEquiv G' e) (hp : ∀ f, 0 < (G.p f : ℝ) ∧ (G.p f : ℝ) < 1)
    (hp' : ∀ f, 0 < (G'.p f : ℝ) ∧ (G'.p f : ℝ) < 1) (o : G'.obsv → Bool) :
    (∃ s, G.obs s = o ∘ e) ↔ ∃ s, G'.obs s = o := by
  have h1 : o ∘ e ∈ G.obsSupport ↔ ∃ s, G.obs s = o ∘ e := by rw [G.obsSupport_eq hp]; rfl
  have h2 : o ∈ G'.obsSupport ↔ ∃ s, G'.obs s = o := by rw [G'.obsSupport_eq hp']; rfl
  rw [← h1, ← h2]
  change 0 < G.obsProb _ ↔ 0 < G'.obsProb _
  rw [h]

/-- The set of nodes of `G'` corresponding to `Q`, and the observations on it, read in `G`. -/
theorem BCG.ObsEquiv.range_eq {G : BCG F N} {G' : BCG F' N'} {e : G.obsv ≃ G'.obsv}
    (h : G.ObsEquiv G' e) (hp : ∀ f, 0 < (G.p f : ℝ) ∧ (G.p f : ℝ) < 1)
    (hp' : ∀ f, 0 < (G'.p f : ℝ) ∧ (G'.p f : ℝ) < 1) (Q : Set G.obsv) :
    Set.range (G.obsIn Q) = Set.range fun s (n : Q) => G'.obs s (e n) := by
  ext r
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨t, ht⟩ := (h.exists_obs_eq hp hp' (G.obs s ∘ e.symm)).1 ⟨s, by funext n; simp⟩
    exact ⟨t, by funext n; simp [ht, BCG.obsIn]⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := (h.exists_obs_eq hp hp' (G'.obs t)).2 ⟨t, rfl⟩
    exact ⟨s, by funext n; simp [hs, BCG.obsIn]⟩

theorem injective_iff_ncard_range {β : Type*} (g : Signature F → β) :
    Function.Injective g ↔ (Set.range g).ncard = 2 ^ Fintype.card F := by
  have hc : (Set.univ : Set (Signature F)).ncard = 2 ^ Fintype.card F := by simp [Set.ncard_univ]
  rw [← Set.image_univ, ← hc, Set.ncard_image_iff Set.finite_univ, Set.injOn_univ]

/-- TeX `prop:simplification-fon` (1): with the same number of fundamental nodes, the same sets
of observable nodes determine the signature. -/
theorem determines_iff_of_obsEquiv {G : BCG F N} {G' : BCG F' N'} {e : G.obsv ≃ G'.obsv}
    (h : G.ObsEquiv G' e) (hp : ∀ f, 0 < (G.p f : ℝ) ∧ (G.p f : ℝ) < 1)
    (hp' : ∀ f, 0 < (G'.p f : ℝ) ∧ (G'.p f : ℝ) < 1) (hF : Fintype.card F = Fintype.card F')
    (Q : Set G.obsv) :
    G.DeterminesIn Q ↔ Function.Injective fun s (n : Q) => G'.obs s (e n) := by
  rw [BCG.DeterminesIn, injective_iff_ncard_range, injective_iff_ncard_range,
    h.range_eq hp hp' Q, hF]

/-- TeX `prop:simplification-fon` (2): with different numbers of fundamental nodes, no set of
observable nodes determines the signature in both. -/
theorem not_determines_both_of_obsEquiv {G : BCG F N} {G' : BCG F' N'} {e : G.obsv ≃ G'.obsv}
    (h : G.ObsEquiv G' e) (hp : ∀ f, 0 < (G.p f : ℝ) ∧ (G.p f : ℝ) < 1)
    (hp' : ∀ f, 0 < (G'.p f : ℝ) ∧ (G'.p f : ℝ) < 1) (hF : Fintype.card F ≠ Fintype.card F')
    (Q : Set G.obsv) :
    ¬ (G.DeterminesIn Q ∧ Function.Injective fun s (n : Q) => G'.obs s (e n)) := by
  rw [BCG.DeterminesIn, injective_iff_ncard_range, injective_iff_ncard_range,
    h.range_eq hp hp' Q]
  rintro ⟨h1, h2⟩
  exact hF (Nat.pow_right_injective le_rfl (h1.symm.trans h2))

end CausalGraphs
