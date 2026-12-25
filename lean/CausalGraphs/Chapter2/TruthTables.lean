import CausalGraphs.Chapter1.Control

/-! Chapter 2, prop:gtt-control. Index the common inputs by their
fundamental causes. The other nodes may differ between graphs. -/

namespace CausalGraphs.BCG
open Classical
variable {F N M : Type*} [Fintype F] [Fintype N] [Fintype M]
    {G : BCG F N} {H : BCG F M}

structure InputLayer (B : BCG F N) where
  node : F → B.obsv
  controls : ∀ n, n ∈ B.ctrl ↔ ∃ f, (node f).val = n
  single : ∀ f S, B.edge S (node f) ↔ S = {Sum.inl f}
  unblocked : ∀ f K S, ¬ B.block K S (node f)
  internal : ∀ n, n ∉ B.ctrl → ∀ f, ¬ dep B.edge B.block (.inl f) (.inr n)

namespace InputLayer
variable (L : G.InputLayer)

theorem read (s : Signature F) (f : F) : G.obs s (L.node f) = s f := by
  change G.eval s (.inr _) = _
  rw [Bool.eq_iff_iff, eval_inr]
  constructor
  · rintro ⟨S, he, ha, _⟩
    rw [(L.single f S).mp he] at ha
    simpa [eval_inl] using ha (.inl f) (by simp)
  · intro h
    exact ⟨_, (L.single f _).mpr rfl, by simpa [eval_inl] using h, fun K hk =>
      (L.unblocked f K _ hk).elim⟩

def row (i : G.Forcing) (s : Signature F) : Signature F :=
  fun f => (i.val (L.node f)).getD (s f)

theorem forced (i : G.Forcing) (s : Signature F) :
    G.obsUnder i s = G.obs (L.row i s) := by
  have aux : ∀ v, (∀ f, v ≠ Sum.inl f) →
      G.evalUnder i s v = G.eval (L.row i s) v := by
    intro v
    induction v using G.dep_wf.induction with
    | _ v ih =>
      intro hv
      cases v with
      | inl f => exact (hv f rfl).elim
      | inr n =>
        have ci := (G.evalUnder_consistent i s).1 n
        by_cases h : n ∈ G.ctrl
        · obtain ⟨f, rfl⟩ := (L.controls n).mp h
          refine Eq.trans ?_ (L.read (L.row i s) f).symm
          unfold row
          cases m : i.val (L.node f) with
          | some v => simp only [m] at ci; exact ci
          | none =>
            simp only [m] at ci
            change _ = s f
            rw [Bool.eq_iff_iff, ci]
            constructor
            · rintro ⟨S, he, ha, _⟩
              rw [(L.single f S).mp he] at ha
              simpa [evalUnder_inl] using ha (.inl f) (by simp)
            · intro a
              exact ⟨_, (L.single f _).mpr rfl, by simpa [evalUnder_inl] using a,
                fun K hk => (L.unblocked f K _ hk).elim⟩
        · have m : i.val n = none := by
            cases e : i.val n with
            | none => rfl
            | some v => exact (h (i.controllable n v e)).elim
          simp only [m] at ci
          rw [Bool.eq_iff_iff, ci, eval_inr]
          refine exists_congr fun S => G.active_congr (fun u hu => ih u hu ?_) S
          rintro f rfl
          exact L.internal n h f hu
  funext n
  exact aux (.inr n) (by simp)

end InputLayer

variable [DecidableEq F]

/-- prop:gtt-control. Each row includes the inputs themselves, which agree
automatically. Equality of rows therefore tests exactly the readouts. -/
theorem gttControl (L : G.InputLayer) (R : H.InputLayer) (e : G.obsv ≃ H.obsv)
    (align : ∀ f, e (L.node f) = R.node f) (same : G.p = H.p)
    (pos : ∀ f, 0 < (H.p f : ℝ) ∧ (H.p f : ℝ) < 1) :
    List.TFAE [∀ s, G.obs s = H.obs s ∘ e, G.CtrlEquiv H e, G.ObsEquiv H e] := by
  tfae_have 1 → 2 := by
    intro ht
    constructor
    · intro n
      rw [L.controls, R.controls]
      exact exists_congr fun f => by rw [← align, ← Subtype.ext_iff, ← Subtype.ext_iff,
        e.injective.eq_iff]
    · intro i j hi o
      have a (s : Signature F) : G.obsUnder i s = H.obsUnder j s ∘ e := by
        have hr : L.row i s = R.row j s := by
          funext f
          simp only [InputLayer.row, hi, align]
        rw [L.forced, R.forced, ht, hr]
      unfold obsProbUnder
      rw [same]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, a]
      exact ⟨fun h => funext fun n => by simpa using congrFun h (e.symm n),
        fun h => by rw [h]⟩
  tfae_have 2 → 3 := fun h => h.obsEquiv
  tfae_have 3 → 1 := by
    intro ho s
    have h : H.obs s ∘ e ∈ G.obsSupport := by
      change 0 < G.obsProb _
      rw [ho]
      have m : H.obs s ∈ H.obsSupport := by rw [H.obsSupport_eq pos]; exact ⟨s, rfl⟩
      exact m
    obtain ⟨t, ht⟩ := G.obsSupport_subset h
    have he : t = s := by
      funext f
      simpa only [Function.comp_apply, align, L.read, R.read] using congrFun ht (L.node f)
    exact he ▸ ht
  tfae_finish

end CausalGraphs.BCG
