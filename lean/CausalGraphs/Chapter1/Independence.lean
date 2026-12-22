import CausalGraphs.Chapter1.Estimation

/-!
# Observational equivalence, separation and independence

TeX (`files/chapters/c1 binary causal graphs.tex`): `def:observation-distribution`,
`def:observationally-equivalent`, `prop:count-fundamental`, `def:dependency-set`,
`def:independent-sets`, `lem:dependency-set`, `thm:separation-independence`,
`thm:independence-from-fundamental`, `cor:inhibitor-free-dependent`,
`prop:determines-dependency`.

Probabilities are finite sums of the weights `w_p(s)` over signatures.
-/

namespace CausalGraphs

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

open Finset

variable {F N F' N' : Type*} [Fintype F] [Fintype N] [Fintype F'] [Fintype N']
variable [DecidableEq F] [DecidableEq F']

/-! ## Weights -/

theorem sigWeight_pos {p : F → unitInterval} (hp : ∀ f, 0 < (p f : ℝ) ∧ (p f : ℝ) < 1)
    (s : Signature F) : 0 < sigWeight p s :=
  prod_pos fun f _ => by split_ifs <;> linarith [(hp f).1, (hp f).2]

theorem sum_sigWeight (p : F → unitInterval) : ∑ s, sigWeight p s = 1 := by
  simp only [sigWeight]
  rw [← Fintype.prod_sum fun f (b : Bool) => if b then (p f : ℝ) else 1 - p f]
  simp

open Classical in
/-- The probability, under `p`, that the random signature satisfies `E`. -/
noncomputable def sigProb (p : F → unitInterval) (E : Signature F → Prop) : ℝ :=
  ∑ s with E s, sigWeight p s

theorem sigProb_lt_one {p : F → unitInterval} (hp : ∀ f, 0 < (p f : ℝ) ∧ (p f : ℝ) < 1)
    {E : Signature F → Prop} {t : Signature F} (ht : ¬ E t) : sigProb p E < 1 := by
  classical
  rw [← sum_sigWeight p]
  exact sum_lt_sum_of_subset (filter_subset _ _) (mem_univ t) (by simp [ht])
    (sigWeight_pos hp t) fun s _ _ => sigWeight_nonneg p s

/-! ## Observational equivalence -/

/-- TeX `def:observationally-equivalent`: `P_G = P_G'`. The TeX uses the same observable set for
both BCGs; here the two sets are identified by `e`. -/
def BCG.ObsEquiv (G : BCG F N) (G' : BCG F' N') (e : G.obsv ≃ G'.obsv) : Prop :=
  ∀ o : G'.obsv → Bool, G.obsProb (o ∘ e) = G'.obsProb o

/-- TeX `def:observation-distribution`: the support of `P_G`. -/
def BCG.obsSupport (G : BCG F N) : Set (G.obsv → Bool) := {o | 0 < G.obsProb o}

theorem BCG.obsSupport_subset (G : BCG F N) : G.obsSupport ⊆ Set.range G.obs := by
  intro o ho
  by_contra h
  have : G.obsProb o = 0 := by
    classical
    exact sum_eq_zero fun s hs => (h ⟨s, (mem_filter.1 hs).2⟩).elim
  exact absurd ho (by simp [BCG.obsSupport, this])

theorem BCG.obsSupport_eq (G : BCG F N) (hp : ∀ f, 0 < (G.p f : ℝ) ∧ (G.p f : ℝ) < 1) :
    G.obsSupport = Set.range G.obs := by
  refine G.obsSupport_subset.antisymm ?_
  rintro _ ⟨s, rfl⟩
  exact sum_pos (fun t _ => sigWeight_pos hp t) ⟨s, by simp⟩

/-- TeX `prop:count-fundamental`: `|supp P_G| = 2^|𝓕|`. -/
theorem card_obsSupport (G : BCG F N) (hT : G.Transparent)
    (hp : ∀ f, 0 < (G.p f : ℝ) ∧ (G.p f : ℝ) < 1) :
    G.obsSupport.ncard = 2 ^ Fintype.card F := by
  rw [G.obsSupport_eq hp, ← Set.image_univ, Set.ncard_image_of_injective _ hT, Set.ncard_univ]
  simp

/-- TeX `prop:count-fundamental`: without transparency, `|supp P_G| ≤ 2^|𝓕|`. -/
theorem card_obsSupport_le (G : BCG F N) : G.obsSupport.ncard ≤ 2 ^ Fintype.card F := by
  refine (Set.ncard_le_ncard G.obsSupport_subset (Set.toFinite _)).trans ?_
  rw [← Set.image_univ]
  exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])

/-- TeX `prop:count-fundamental`: equivalent transparent BCGs without degenerate fundamental
nodes have the same number of fundamental nodes. -/
theorem card_fundamental_eq_of_obsEquiv (G : BCG F N) (G' : BCG F' N') (e : G.obsv ≃ G'.obsv)
    (h : G.ObsEquiv G' e) (hT : G.Transparent) (hT' : G'.Transparent)
    (hp : ∀ f, 0 < (G.p f : ℝ) ∧ (G.p f : ℝ) < 1)
    (hp' : ∀ f, 0 < (G'.p f : ℝ) ∧ (G'.p f : ℝ) < 1) :
    Fintype.card F = Fintype.card F' := by
  have himg : (fun o : G'.obsv → Bool => o ∘ e) '' G'.obsSupport = G.obsSupport := by
    ext o
    constructor
    · rintro ⟨o', ho', rfl⟩
      change 0 < G.obsProb _
      rw [h]
      exact ho'
    · intro ho
      have ho' : (o ∘ e.symm) ∘ e = o := by funext v; simp
      refine ⟨o ∘ e.symm, ?_, ho'⟩
      change 0 < G'.obsProb _
      rw [← h, ho']
      exact ho
  have hinj : Function.Injective (fun o : G'.obsv → Bool => o ∘ e) :=
    e.surjective.injective_comp_right
  have := congrArg Set.ncard himg
  rw [Set.ncard_image_of_injective _ hinj, card_obsSupport G hT hp,
    card_obsSupport G' hT' hp'] at this
  exact (Nat.pow_right_injective le_rfl this).symm

/-! ## Dependency sets -/

/-- `s^f`: the signature `s` with the state of `f` switched. -/
def flip (s : Signature F) (f : F) : Signature F := Function.update s f (!s f)

/-- `x^s_A`: the states of the nodes of `A`. -/
noncomputable def BCG.stateOn (G : BCG F N) (A : Set (Node F N)) (s : Signature F) : A → Bool :=
  fun v => G.eval s v

/-- TeX `def:dependency-set`: `D(A)`. -/
def BCG.depSet (G : BCG F N) (A : Set (Node F N)) : Set F :=
  {f | ∃ s, G.stateOn A s ≠ G.stateOn A (flip s f)}

/-- TeX `def:independent-sets`: `D(A) ∩ D(B) = ∅`. -/
def BCG.Separated (G : BCG F N) (A B : Set (Node F N)) : Prop :=
  Disjoint (G.depSet A) (G.depSet B)

/-- TeX `def:independent-sets`: `A` and `B` are independent under `p`. -/
def BCG.IndepUnder (G : BCG F N) (p : F → unitInterval) (A B : Set (Node F N)) : Prop :=
  ∀ α β, sigProb p (fun s => G.stateOn A s = α ∧ G.stateOn B s = β) =
    sigProb p (fun s => G.stateOn A s = α) * sigProb p (fun s => G.stateOn B s = β)

/-- TeX `lem:dependency-set` (1): the states of `A` are determined by the signature on `D(A)`. -/
theorem BCG.stateOn_congr (G : BCG F N) (A : Set (Node F N)) {s t : Signature F}
    (h : ∀ f ∈ G.depSet A, s f = t f) : G.stateOn A s = G.stateOn A t := by
  have key : ∀ T : Finset F, G.stateOn A (T.piecewise t s) = G.stateOn A s := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert f T hf IH =>
      rw [piecewise_insert, ← IH]
      set u := T.piecewise t s with hu
      have huf : u f = s f := by simp [hu, hf]
      by_cases he : t f = u f
      · rw [he, Function.update_eq_self]
      · have hD : f ∉ G.depSet A := fun hD => he (by rw [huf, h f hD])
        have hflip : Function.update u f (t f) = flip u f := by
          unfold flip
          congr 1
          revert he
          cases t f <;> cases u f <;> simp
        rw [hflip]
        by_contra hne
        exact hD ⟨u, fun h' => hne h'.symm⟩
  simpa using (key univ).symm

/-- The state of a node is determined by its fundamental ancestors. -/
theorem BCG.eval_congr_fundAnc (G : BCG F N) {s t : Signature F} (v : Node F N)
    (h : ∀ g, G.FundAnc g v → s g = t g) : G.eval s v = G.eval t v := by
  induction v using G.dep_wf.induction with
  | _ v IH =>
    cases v with
    | inl f => rw [G.eval_inl, G.eval_inl]; exact h f .refl
    | inr n =>
      have hu : ∀ u, dep G.edge G.inhib u (.inr n) → G.eval s u = G.eval t u :=
        fun u hu => IH u hu fun g hg => h g (hg.tail hu)
      rw [Bool.eq_iff_iff, G.eval_inr, G.eval_inr]
      refine exists_congr fun a => and_congr_right fun he => ?_
      rw [hu a (Or.inl he)]
      exact and_congr_right fun _ => forall_congr' fun c => imp_congr_right fun hc => by
        rw [hu c (Or.inr ⟨a, hc⟩)]

/-- TeX `lem:dependency-set` (2): `D(v) ⊆ F(v)`. -/
theorem BCG.depSet_subset_fundAnc (G : BCG F N) (v : Node F N) :
    G.depSet {v} ⊆ {g | G.FundAnc g v} := by
  rintro f ⟨s, hs⟩
  by_contra hf
  refine hs (funext ?_)
  rintro ⟨_, rfl⟩
  refine G.eval_congr_fundAnc _ fun g hg => ?_
  have : g ≠ f := fun h => hf (h ▸ hg)
  simp [flip, this]

/-- TeX `lem:dependency-set` (2): `D(v) = F(v)` without inhibitors. -/
theorem BCG.depSet_eq_fundAnc (G : BCG F N) (hI : G.InhibitorFree) (v : Node F N) :
    G.depSet {v} = {g | G.FundAnc g v} := by
  refine (G.depSet_subset_fundAnc v).antisymm fun f hf => ⟨fun _ => false, fun h => ?_⟩
  have h' : G.eval (fun _ => false) v = G.eval (flip (fun _ => false) f) v :=
    congrFun h ⟨v, rfl⟩
  rw [G.eval_allOff, eq_comm, ← Bool.not_eq_true] at h'
  exact h' ((G.eval_inhibitorFree hI _ v).2 ⟨f, hf, by simp [flip]⟩)

theorem BCG.depSet_mono (G : BCG F N) {A B : Set (Node F N)} (h : A ⊆ B) :
    G.depSet A ⊆ G.depSet B := by
  rintro f ⟨s, hs⟩
  exact ⟨s, fun h' => hs (funext fun v => congrFun h' ⟨v, h v.2⟩)⟩

/-- `D(𝓕) = 𝓕`. -/
theorem BCG.depSet_fundamental (G : BCG F N) : G.depSet (Set.range Sum.inl) = Set.univ := by
  refine Set.eq_univ_of_forall fun f => ⟨fun _ => false, fun h => ?_⟩
  have := congrFun h ⟨.inl f, f, rfl⟩
  simp [BCG.stateOn, G.eval_inl, flip] at this

/-- TeX `prop:determines-dependency`: a set that determines the signature has `D(N) = 𝓕`. -/
theorem depSet_eq_univ_of_determines (G : BCG F N) {O : Set N} (h : G.Determines O) :
    G.depSet (Sum.inr '' O) = Set.univ := by
  refine Set.eq_univ_of_forall fun f => ⟨fun _ => false, fun hs => ?_⟩
  have : (fun _ => false) = flip (fun _ => false) f :=
    h (funext fun n => congrFun hs ⟨.inr n, n, n.2, rfl⟩)
  simpa [flip] using congrFun this f

/-! ## Separation and independence -/

/-- Exchange the states of two signatures outside `D`. -/
private def swapOutside (D : Set F) [DecidablePred (· ∈ D)] (q : Signature F × Signature F) :
    Signature F × Signature F :=
  (fun f => if f ∈ D then q.1 f else q.2 f, fun f => if f ∈ D then q.2 f else q.1 f)

private theorem swapOutside_involutive (D : Set F) [DecidablePred (· ∈ D)] :
    Function.Involutive (swapOutside D) := by
  rintro ⟨s, t⟩
  ext f <;> by_cases h : f ∈ D <;> simp [swapOutside, h]

private theorem sigWeight_swapOutside (p : F → unitInterval) (D : Set F) [DecidablePred (· ∈ D)]
    (q : Signature F × Signature F) :
    sigWeight p (swapOutside D q).1 * sigWeight p (swapOutside D q).2 =
      sigWeight p q.1 * sigWeight p q.2 := by
  simp only [sigWeight, ← prod_mul_distrib]
  refine prod_congr rfl fun f _ => ?_
  by_cases h : f ∈ D <;> simp [swapOutside, h, mul_comm]

/-- TeX `thm:separation-independence` (1 ⇒ 2). -/
theorem BCG.Separated.indepUnder {G : BCG F N} {A B : Set (Node F N)} (h : G.Separated A B)
    (p : F → unitInterval) : G.IndepUnder p A B := by
  classical
  intro α β
  let D := G.depSet A
  have hA : ∀ q, G.stateOn A (swapOutside D q).1 = G.stateOn A q.1 := fun q =>
    G.stateOn_congr A fun f hf => by simp [swapOutside, D, hf]
  have hB : ∀ q, G.stateOn B (swapOutside D q).1 = G.stateOn B q.2 := fun q =>
    G.stateOn_congr B fun f hf => by
      have : f ∉ G.depSet A := fun h' => Set.disjoint_left.1 h h' hf
      simp [swapOutside, D, this]
  simp only [sigProb, sum_filter]
  rw [← mul_one (∑ s, _), ← sum_sigWeight p, sum_mul_sum, sum_mul_sum,
    ← sum_product', ← sum_product',
    univ_product_univ, 
    ← Equiv.sum_comp (swapOutside_involutive D).toPerm]
  refine sum_congr rfl fun q _ => ?_
  change (if G.stateOn A (swapOutside D q).1 = α ∧ G.stateOn B (swapOutside D q).1 = β then _
    else _) * sigWeight p (swapOutside D q).2 = _
  rw [hA, hB]
  have hw := sigWeight_swapOutside p D q
  by_cases h1 : G.stateOn A q.1 = α <;> by_cases h2 : G.stateOn B q.2 = β <;>
    simp [h1, h2] <;> exact hw

section polynomial

open MvPolynomial

/-- `w_p(s)` as a polynomial in `p`. -/
private noncomputable def weightPoly (s : Signature F) : MvPolynomial F ℝ :=
  ∏ f, if s f then X f else 1 - X f

open Classical in
private noncomputable def probPoly (E : Signature F → Prop) : MvPolynomial F ℝ :=
  ∑ s with E s, weightPoly s

private theorem eval_probPoly (E : Signature F → Prop) (p : F → unitInterval) :
    eval (fun f => (p f : ℝ)) (probPoly E) = sigProb p E := by
  classical
  simp only [probPoly, sigProb, weightPoly, sigWeight, map_sum, map_prod]
  refine sum_congr rfl fun s _ => prod_congr rfl fun f _ => ?_
  split_ifs <;> simp

private def vertex (s : Signature F) : F → ℝ := fun f => if s f then 1 else 0

private theorem eval_weightPoly_vertex (s t : Signature F) :
    eval (vertex t) (weightPoly s) = if s = t then 1 else 0 := by
  simp only [weightPoly, map_prod]
  split_ifs with h
  · subst h
    exact prod_eq_one fun f _ => by cases hs : s f <;> simp [vertex, hs]
  · obtain ⟨f, hf⟩ := Function.ne_iff.1 h
    refine prod_eq_zero (mem_univ f) ?_
    cases hs : s f <;> cases ht : t f <;> simp_all [vertex]

open Classical in
private theorem eval_probPoly_vertex (E : Signature F → Prop) (t : Signature F) :
    eval (vertex t) (probPoly E) = if E t then 1 else 0 := by
  simp only [probPoly, map_sum, eval_weightPoly_vertex, sum_ite_eq', mem_filter, mem_univ,
    true_and]

private theorem degreeOf_weightPoly_le (s : Signature F) (f : F) :
    degreeOf f (weightPoly s) ≤ 1 := by
  refine (degreeOf_prod_le f univ _).trans ?_
  calc ∑ g, degreeOf f (if s g then (X g : MvPolynomial F ℝ) else 1 - X g)
      ≤ ∑ g, if f = g then 1 else 0 := by
        refine sum_le_sum fun g _ => ?_
        have hX : degreeOf f (X g : MvPolynomial F ℝ) = if f = g then 1 else 0 := degreeOf_X f g
        split_ifs with h1 h2 h2
        · simp [hX, h2]
        · simp [hX, h2]
        · exact (degreeOf_sub_le _ _ _).trans (by simp [h2, degreeOf_one])
        · exact (degreeOf_sub_le _ _ _).trans (by simp [hX, h2, degreeOf_one])
    _ = 1 := by simp

private theorem degreeOf_probPoly_le (E : Signature F → Prop) (f : F) :
    degreeOf f (probPoly E) ≤ 1 :=
  (degreeOf_sum_le f _ _).trans (Finset.sup_le fun s _ => degreeOf_weightPoly_le s f)

/-- If switching `f` changes `E`, the probability of `E` has positive degree in `p_f`. -/
private theorem degreeOf_probPoly_ne_zero {E : Signature F → Prop} {s : Signature F} {f : F}
    (h : E s) (h' : ¬ E (flip s f)) : degreeOf f (probPoly E) ≠ 0 := by
  rw [← mem_vars_iff_degreeOf_ne_zero]
  by_contra hf
  have := hom_congr_vars (f₁ := eval (vertex s)) (f₂ := eval (vertex (flip s f)))
    (p₁ := probPoly E) (p₂ := probPoly E) (by ext; simp) (fun g hg _ => by
      have : g ≠ f := fun e => hf (e ▸ hg)
      simp [vertex, flip, this]) rfl
  rw [eval_probPoly_vertex, eval_probPoly_vertex] at this
  simp [h, h'] at this

/-- TeX `thm:separation-independence` (3 ⇒ 1). -/
theorem separated_of_indepUnder_open (G : BCG F N) {A B : Set (Node F N)}
    {U : Set (F → unitInterval)} (hU : IsOpen U) (hne : U.Nonempty)
    (hU' : ∀ p ∈ U, ∀ f, 0 < (p f : ℝ) ∧ (p f : ℝ) < 1)
    (h : ∀ p ∈ U, G.IndepUnder p A B) : G.Separated A B := by
  refine Set.disjoint_left.2 ?_
  rintro f ⟨s, hs⟩ ⟨t, ht⟩
  let EA : Signature F → Prop := fun u => G.stateOn A u = G.stateOn A s
  let EB : Signature F → Prop := fun u => G.stateOn B u = G.stateOn B t
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU p₀ hp₀
  let I : F → Set ℝ := fun g => Set.Ioo (max 0 (p₀ g - ε)) (min 1 (p₀ g + ε))
  have hI : ∀ g, (I g).Infinite := fun g => Set.Ioo_infinite (by
    have := hU' p₀ hp₀ g
    simp only [max_lt_iff, lt_min_iff]
    exact ⟨⟨by norm_num, by linarith⟩, by linarith, by linarith⟩)
  have hpoly : probPoly (fun u => EA u ∧ EB u) = probPoly EA * probPoly EB := by
    refine funext_set I hI fun x hx => ?_
    have hx' : ∀ g, x g ∈ I g := fun g => hx g (Set.mem_univ g)
    have h01 : ∀ g, x g ∈ Set.Icc (0 : ℝ) 1 := fun g =>
      ⟨((le_max_left _ _).trans_lt (hx' g).1).le, ((hx' g).2.trans_le (min_le_left _ _)).le⟩
    let p : F → unitInterval := fun g => ⟨x g, h01 g⟩
    have hp : p ∈ U := hball <| (dist_pi_lt_iff hε).2 fun g => by
      have h1 := (le_max_right _ _).trans_lt (hx' g).1
      have h2 := (hx' g).2.trans_le (min_le_right _ _)
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      constructor <;> simp only [p] <;> linarith
    have hxp : x = fun g => (p g : ℝ) := rfl
    rw [map_mul, hxp, eval_probPoly, eval_probPoly, eval_probPoly]
    exact h p hp _ _
  have hA := degreeOf_probPoly_ne_zero (E := EA) (s := s) (f := f) rfl fun e => hs e.symm
  have hB := degreeOf_probPoly_ne_zero (E := EB) (s := t) (f := f) rfl fun e => ht e.symm
  have hdeg := degreeOf_probPoly_le (fun u => EA u ∧ EB u) f
  rw [hpoly, degreeOf_mul_eq (fun e => hA (by simp [e])) (fun e => hB (by simp [e]))] at hdeg
  omega

end polynomial

/-- TeX `thm:separation-independence`. -/
theorem separation_independence (G : BCG F N) (A B : Set (Node F N)) :
    List.TFAE [G.Separated A B,
      ∀ p, G.IndepUnder p A B,
      ∃ U : Set (F → unitInterval), IsOpen U ∧ U.Nonempty ∧
        (∀ p ∈ U, ∀ f, 0 < (p f : ℝ) ∧ (p f : ℝ) < 1) ∧ ∀ p ∈ U, G.IndepUnder p A B] := by
  tfae_have 1 → 2 := fun h p => h.indepUnder p
  tfae_have 2 → 3 := fun h => by
    refine ⟨Set.pi Set.univ fun _ => {x | 0 < (x : ℝ) ∧ (x : ℝ) < 1}, ?_, ?_, ?_, fun p _ => h p⟩
    · refine isOpen_set_pi Set.finite_univ fun _ _ => ?_
      exact (isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_subtypeVal).inter
          (isOpen_lt continuous_subtypeVal (continuous_const (y := (1 : ℝ))))
    · exact ⟨fun _ => ⟨1 / 2, by norm_num, by norm_num⟩, fun _ _ => by
        constructor <;> norm_num⟩
    · exact fun p hp f => hp f (Set.mem_univ f)
  tfae_have 3 → 1 := fun ⟨_, hU, hne, hU', h⟩ => separated_of_indepUnder_open G hU hne hU' h
  tfae_finish

/-! ## Independence from the fundamental nodes -/

theorem BCG.separated_fundamental_iff (G : BCG F N) (A : Set (Node F N)) :
    G.Separated A (Set.range Sum.inl) ↔ G.depSet A = ∅ := by
  rw [BCG.Separated, G.depSet_fundamental, Set.disjoint_univ]

/-- TeX `thm:independence-from-fundamental`. -/
theorem independence_from_fundamental (G : BCG F N) (M : Set N) {p : F → unitInterval}
    (hp : ∀ f, 0 < (p f : ℝ) ∧ (p f : ℝ) < 1) :
    List.TFAE [G.IndepUnder p (Sum.inr '' M) (Set.range Sum.inl),
      G.Separated (Sum.inr '' M) (Set.range Sum.inl),
      ∀ n ∈ M, ∀ s, G.eval s (.inr n) = false] := by
  classical
  tfae_have 1 → 3 := by
    intro h n hn t
    let A : Set (Node F N) := Sum.inr '' M
    let off : Signature F := fun _ => false
    have hfund : ∀ s, G.stateOn (Set.range Sum.inl) s = G.stateOn (Set.range Sum.inl) off ↔
        s = off := fun s => ⟨fun e => funext fun f => by
          have := congrFun e ⟨.inl f, f, rfl⟩
          simpa [BCG.stateOn, G.eval_inl] using this, fun e => e ▸ rfl⟩
    have hone := h (G.stateOn A off) (G.stateOn (Set.range Sum.inl) off)
    have hboth : ∀ s, (G.stateOn A s = G.stateOn A off ∧
        G.stateOn (Set.range Sum.inl) s = G.stateOn (Set.range Sum.inl) off) ↔ s = off :=
      fun s => ⟨fun e => (hfund s).1 e.2, fun e => by subst e; exact ⟨rfl, rfl⟩⟩
    have hsingle : sigProb p (fun s => s = off) = sigWeight p off := by
      simp [sigProb, filter_eq']
    rw [show (fun s => _ ∧ _) = (fun s => s = off) from funext fun s => propext (hboth s),
      show (fun s => G.stateOn (Set.range Sum.inl) s = _) = (fun s => s = off) from
        funext fun s => propext (hfund s), hsingle] at hone
    have hprob : sigProb p (fun s => G.stateOn A s = G.stateOn A off) = 1 :=
      (mul_right_cancel₀ (sigWeight_pos hp off).ne' (by rw [one_mul]; exact hone)).symm
    have ht : G.stateOn A t = G.stateOn A off := by
      by_contra hne
      exact (sigProb_lt_one hp hne).ne hprob
    exact (congrFun ht ⟨.inr n, n, hn, rfl⟩).trans (G.eval_allOff _)
  tfae_have 3 → 2 := by
    intro h
    rw [G.separated_fundamental_iff, Set.eq_empty_iff_forall_notMem]
    rintro f ⟨s, hs⟩
    refine hs (funext ?_)
    rintro ⟨_, n, hn, rfl⟩
    exact (h n hn _).trans (h n hn _).symm
  tfae_have 2 → 1 := fun h => h.indepUnder p
  tfae_finish

/-- TeX `cor:inhibitor-free-dependent`. -/
theorem inhibitorFree_not_indep_fundamental (G : BCG F N) (hI : G.InhibitorFree) {M : Set N}
    (hM : M.Nonempty) {p : F → unitInterval} (hp : ∀ f, 0 < (p f : ℝ) ∧ (p f : ℝ) < 1) :
    ¬ G.IndepUnder p (Sum.inr '' M) (Set.range Sum.inl) := by
  intro h
  have hsep := ((independence_from_fundamental G M hp).out 1 2).1 h
  rw [G.separated_fundamental_iff] at hsep
  obtain ⟨n, hn⟩ := hM
  obtain ⟨g, hg⟩ := G.exists_fundAnc (.inr n)
  have hmem : g ∈ G.depSet {.inr n} := by rw [G.depSet_eq_fundAnc hI]; exact hg
  have hsub : ({.inr n} : Set (Node F N)) ⊆ Sum.inr '' M :=
    Set.singleton_subset_iff.2 ⟨n, hn, rfl⟩
  have := G.depSet_mono hsub hmem
  exact Set.notMem_empty g (by rwa [hsep] at this)

end CausalGraphs
