import CausalGraphs.Chapter1.Control
import CausalGraphs.Chapter1.Wires

/-!
# Tools for proving and refuting control equivalence

Helper for the examples and case studies of `files/chapters/`: the states of a BCG given by a list
of edges, and criteria for control equivalence in terms of these states.
-/

namespace CausalGraphs

variable {F N F' N' J : Type*} [Fintype F] [Fintype N] [Fintype F'] [Fintype N']

/-- The same BCG with controllable nodes `C`. -/
def BCG.withCtrl (G : BCG F N) (C : Set N) (h : C ⊆ G.obsv) : BCG F N :=
  { G with ctrl := C, ctrl_obsv := h }

/-- A rank that increases along the dependency graph. -/
theorem BCG.exists_rank (G : BCG F N) :
    ∃ r : Node F N → ℕ, ∀ u v, dep G.edge G.block u v → r u < r v := by
  refine ⟨fun v => {w | Relation.TransGen (dep G.edge G.block) w v}.ncard, fun u v h => ?_⟩
  refine Set.ncard_lt_ncard ⟨fun w hw => hw.tail h, fun hsub => ?_⟩ (Set.toFinite _)
  exact G.acyclic u (hsub (.single h))

section wires

/-- The propagation rule of the node `b` for a list of edges. -/
def fires (w : N → List (Wire F N)) (x : State F N) (b : N) : Prop :=
  ∃ e ∈ w b, (∀ a ∈ e.1, x a = true) ∧ ∀ K ∈ e.2, ∃ c ∈ K, x c = false

theorem active_ofWires_iff {w : N → List (Wire F N)} {r obsv p hne hw}
    (hu : ∀ b, ∀ e ∈ w b, ∀ e' ∈ w b, e.1 = e'.1 → e = e') (x : State F N) (b : N) :
    (∃ S, (BCG.ofWires w r obsv p hne hw).active x S b) ↔ fires w x b := by
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hS, hK⟩
    exact ⟨e, he, hS, fun K h => hK K ⟨e, he, rfl, h⟩⟩
  · rintro ⟨e, he, hS, hK⟩
    refine ⟨e.1, ⟨e, he, rfl⟩, hS, ?_⟩
    rintro K ⟨e', he', h, hK'⟩
    rw [hu b e' he' e he h] at hK'
    exact hK K hK'

open Classical in
/-- The state of a non-fundamental node under a forcing, for a list of edges. -/
theorem evalUnder_ofWires {w : N → List (Wire F N)} {r obsv p hne hw C hC}
    (hu : ∀ b, ∀ e ∈ w b, ∀ e' ∈ w b, e.1 = e'.1 → e = e')
    (ι : ((BCG.ofWires w r obsv p hne hw).withCtrl C hC).Forcing) (s : Signature F) (n : N) :
    ((BCG.ofWires w r obsv p hne hw).withCtrl C hC).evalUnder ι s (.inr n) =
      (ι.val n).getD (decide (fires w
        (((BCG.ofWires w r obsv p hne hw).withCtrl C hC).evalUnder ι s) n)) := by
  rw [BCG.evalUnder_inr]
  exact congrArg _ (decide_eq_decide.2
    (active_ofWires_iff (r := r) (obsv := obsv) (p := p) (hne := hne) (hw := hw) hu _ n))

end wires

/-! ## Naming the observable nodes -/

/-- The identification of the observable nodes of two BCGs that are named by the same type `J`. -/
noncomputable def nameEquiv {A : Set N} {A' : Set N'} (i : J → N) (i' : J → N')
    (hi : Function.Injective i) (hi' : Function.Injective i')
    (hA : A = Set.range i) (hA' : A' = Set.range i') : A ≃ A' :=
  (Equiv.subtypeEquivRight fun x => by rw [hA]).trans <| (Equiv.ofInjective i hi).symm.trans <|
    (Equiv.ofInjective i' hi').trans (Equiv.subtypeEquivRight fun x => by rw [hA'])

theorem nameEquiv_apply {A : Set N} {A' : Set N'} {i : J → N} {i' : J → N'}
    (hi : Function.Injective i) (hi' : Function.Injective i')
    (hA : A = Set.range i) (hA' : A' = Set.range i') (j : J) (h : i j ∈ A) :
    (nameEquiv i i' hi hi' hA hA' ⟨i j, h⟩ : N') = i' j := by
  have : (Equiv.ofInjective i hi).symm ⟨i j, j, rfl⟩ = j := Equiv.ofInjective_symm_apply hi j
  simp only [nameEquiv, Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe]
  exact congrArg i' this

variable [DecidableEq F] [DecidableEq F']

/-- If the observable nodes have the same states up to a bijection of the signatures that preserves
the probabilities, the two observation distributions are equal. -/
theorem obsProbUnder_eq_of_signatures {G : BCG F N} {G' : BCG F' N'} {e : G.obsv ≃ G'.obsv}
    {ι : G.Forcing} {ι' : G'.Forcing} (σ : Signature F ≃ Signature F')
    (hw : ∀ s, sigWeight G.p s = sigWeight G'.p (σ s))
    (hx : ∀ s (n : G.obsv), G.evalUnder ι s (.inr n) = G'.evalUnder ι' (σ s) (.inr (e n)))
    (o : G'.obsv → Bool) : G.obsProbUnder ι (o ∘ e) = G'.obsProbUnder ι' o := by
  classical
  unfold BCG.obsProbUnder
  rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun s _ => ?_
  have : G.obsUnder ι s = o ∘ e ↔ G'.obsUnder ι' (σ s) = o := by
    constructor
    · intro H
      funext m
      obtain ⟨n, rfl⟩ := e.surjective m
      exact (hx s n).symm.trans (congrFun H n)
    · intro H
      funext n
      exact (hx s n).trans (congrFun H (e n))
  simp only [this, hw s]

/-- BCGs with the same fundamental nodes and probabilities are control equivalent if the observable
nodes have the same states for every signature and every forcing. -/
theorem ctrlEquiv_of_eval {G : BCG F N} {G' : BCG F N'} {e : G.obsv ≃ G'.obsv}
    (hp : G.p = G'.p) (hc : ∀ n : G.obsv, (n : N) ∈ G.ctrl ↔ (e n : N') ∈ G'.ctrl)
    (hx : ∀ (ι : G.Forcing) (ι' : G'.Forcing), (∀ n : G.obsv, ι.val n = ι'.val (e n)) →
      ∀ s (n : G.obsv), G.evalUnder ι s (.inr n) = G'.evalUnder ι' s (.inr (e n))) :
    G.CtrlEquiv G' e :=
  ⟨hc, fun ι ι' hι => obsProbUnder_eq_of_signatures (Equiv.refl _) (fun s => by rw [hp]; rfl)
    (hx ι ι' hι)⟩

/-- Observational equivalence from a bijection of the signatures. -/
theorem obsEquiv_of_signatures {G : BCG F N} {G' : BCG F' N'} {e : G.obsv ≃ G'.obsv}
    (σ : Signature F ≃ Signature F') (hw : ∀ s, sigWeight G.p s = sigWeight G'.p (σ s))
    (hx : ∀ s (n : G.obsv), G.evalUnder G.noForcing s (.inr n) =
      G'.evalUnder G'.noForcing (σ s) (.inr (e n))) : G.ObsEquiv G' e := fun o => by
  rw [← G.obsProbUnder_noForcing, ← G'.obsProbUnder_noForcing]
  exact obsProbUnder_eq_of_signatures σ hw hx o

/-- If the distributions under `ι` and `ι'` are equal, each possible observation of `G` is a possible
observation of `G'`. -/
theorem exists_signature_of_obsProbUnder_eq {G : BCG F N} {G' : BCG F' N'} {e : G.obsv ≃ G'.obsv}
    {ι : G.Forcing} {ι' : G'.Forcing}
    (h : ∀ o : G'.obsv → Bool, G.obsProbUnder ι (o ∘ e) = G'.obsProbUnder ι' o)
    {s : Signature F} (hs : 0 < sigWeight G.p s) :
    ∃ t, 0 < sigWeight G'.p t ∧
      ∀ n : G.obsv, G.evalUnder ι s (.inr n) = G'.evalUnder ι' t (.inr (e n)) := by
  classical
  let o : G'.obsv → Bool := G.obsUnder ι s ∘ e.symm
  have ho : o ∘ e = G.obsUnder ι s := by funext n; simp [o]
  have hpos : 0 < G'.obsProbUnder ι' o := by
    rw [← h o, ho]
    exact Finset.sum_pos' (fun t _ => sigWeight_nonneg _ t) ⟨s, by simp, hs⟩
  obtain ⟨t, ht, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  refine ⟨t, lt_of_le_of_ne (sigWeight_nonneg _ t) hw.symm, fun n => ?_⟩
  have := congrFun (Finset.mem_filter.1 ht).2 (e n)
  simpa [o, BCG.obsUnder] using this.symm

theorem BCG.CtrlEquiv.symm {G : BCG F N} {G' : BCG F' N'} {e : G.obsv ≃ G'.obsv}
    (h : G.CtrlEquiv G' e) : G'.CtrlEquiv G e.symm := by
  refine ⟨fun n => by simpa using (h.1 (e.symm n)).symm, fun ι ι' hι o => ?_⟩
  have := h.2 ι' ι (fun n => by simpa using (hι (e n)).symm) (o ∘ e.symm)
  simpa [Function.comp_assoc] using this.symm

/-- The forcing of a single controllable node. -/
def BCG.force [DecidableEq N] (G : BCG F N) (n : N) (v : Bool) (h : n ∈ G.ctrl) : G.Forcing where
  val m := if m = n then some v else none
  controllable m _ hm := by
    split_ifs at hm with e
    exact e ▸ h

/-- The signature with all fundamental nodes ON is possible if no probability is `0`. -/
theorem sigWeight_allOn_pos {p : F → unitInterval} (hp : ∀ f, 0 < (p f : ℝ)) :
    0 < sigWeight p fun _ => true := Finset.prod_pos fun f _ => by simpa using hp f

end CausalGraphs
