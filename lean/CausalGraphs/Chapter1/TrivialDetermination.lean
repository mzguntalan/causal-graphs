import CausalGraphs.Chapter1.WellDefined

/-!
# Trivial Determination of the Fundamental Nodes

TeX: `thm:trivial-determination` in `files/chapters/c1 binary causal graphs.tex`.
-/

namespace CausalGraphs

variable {F N : Type*} [Fintype F] [Fintype N]

/-- `det f` is a *private detector* of `f`: its only incoming causal edge
is `({f}, det f)`, and there is no blocking edge on it. -/
structure PrivateDetectors (G : BCG F N) (det : F → N) : Prop where
  only_parent : ∀ f S, G.edge S (det f) ↔ S = {.inl f}
  not_blocked : ∀ f K, ¬ G.block K {.inl f} (det f)

/-- In any consistent state, a private detector copies its fundamental node. -/
theorem detector_eq (G : BCG F N) {det : F → N} (h : PrivateDetectors G det)
    {x : State F N} (hx : G.Consistent x) (f : F) :
    x (.inr (det f)) = x (.inl f) := by
  have key : x (.inr (det f)) = true ↔ x (.inl f) = true := by
    rw [hx]
    constructor
    · rintro ⟨S, he, ha, -⟩
      rw [(h.only_parent f S).1 he] at ha
      exact ha _ (Finset.mem_singleton_self _)
    · intro hf
      exact ⟨{.inl f}, (h.only_parent f _).2 rfl, by simpa using hf,
        fun K hK => (h.not_blocked f K hK).elim⟩
  cases h1 : x (.inr (det f)) <;> cases h2 : x (.inl f) <;> simp_all

/-- Private detectors are distinct for distinct fundamental nodes. -/
theorem detector_injective (G : BCG F N) {det : F → N} (h : PrivateDetectors G det) :
    Function.Injective det := by
  intro f g hfg
  have h1 : G.edge {.inl f} (det g) := hfg ▸ (h.only_parent f _).2 rfl
  simpa using (h.only_parent g {.inl f}).1 h1

/-- **Trivial Determination.** The observation map `s ↦ (state of det f)_f`, taking a signature
to the observed states of the detectors in its (unique, `well_defined`) consistent state, is a
bijection — in fact the identity. -/
theorem trivial_determination (G : BCG F N) {det : F → N} (h : PrivateDetectors G det) :
    Function.Bijective (fun s : Signature F => fun f => G.eval s (.inr (det f))) := by
  have : (fun s : Signature F => fun f => G.eval s (.inr (det f))) = id := by
    funext s f
    rw [detector_eq G h (G.eval_consistent s).1 f, G.eval_inl]
    rfl
  rw [this]
  exact Function.bijective_id

end CausalGraphs
