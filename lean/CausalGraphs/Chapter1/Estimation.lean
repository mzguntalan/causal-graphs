import CausalGraphs.Chapter1.Examples
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Moments.Variance

/-!
# Estimating the fundamental probabilities from a known wiring

TeX (`files/chapters/c1 binary causal graphs.tex`): `def:wiring`, `def:decoding-estimator`,
`lem:decoded-bernoulli`, `thm:decoding-consistent`.

Sampling model: a probability space `(Ω, μ)` and random signatures `S k : Ω → Signature F`,
independent, with `μ (S k = s) = w_p(s) = ∏_f (p_f if s_f else 1 - p_f)`.
-/

namespace CausalGraphs

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology Finset

variable {F N : Type*} [Fintype F] [Fintype N]

/-! ## Wiring -/

/-- TeX `def:wiring`: the wiring `W(G)` — `G` without `p`. (The node types `F`, `N` are part
of the type of `G`.) -/
def BCG.wiring (G : BCG F N) : (Node F N → N → Prop) × (Node F N → Node F N → N → Prop) × Set N :=
  (G.edge, G.inhib, G.obsv)

/-- TeX `def:wiring`: the wiring on a set of nodes `S`. -/
def BCG.wiringOn (G : BCG F N) (S : Set (Node F N)) :
    (Node F N → N → Prop) × (Node F N → Node F N → N → Prop) × Set N :=
  (fun a b => G.edge a b ∧ a ∈ S ∧ .inr b ∈ S,
   fun c a b => G.inhib c a b ∧ c ∈ S ∧ a ∈ S ∧ .inr b ∈ S,
   {n | n ∈ G.obsv ∧ .inr n ∈ S})

/-- The states, hence the observation map, are determined by the wiring. -/
theorem BCG.eval_eq_of_wiring_eq {G G' : BCG F N} (h : G.wiring = G'.wiring) :
    G.eval = G'.eval := by
  have he : G.edge = G'.edge := congrArg (·.1) h
  have hi : G.inhib = G'.inhib := congrArg (·.2.1) h
  funext s
  have hc : G'.Consistent (G.eval s) := by
    have := (G.eval_consistent s).1
    unfold BCG.Consistent BCG.active at this ⊢
    rwa [← he, ← hi]
  exact G'.consistent_unique hc (G'.eval_consistent s).1 fun f => by rw [G.eval_inl, G'.eval_inl]

/-! ## Signature weights -/

/-- The probability `w_p(s)` of a signature. -/
noncomputable def sigWeight (p : F → unitInterval) (s : Signature F) : ℝ :=
  ∏ f, if s f then (p f : ℝ) else 1 - p f

theorem sigWeight_nonneg (p : F → unitInterval) (s : Signature F) : 0 ≤ sigWeight p s :=
  prod_nonneg fun f _ => by split_ifs <;> simp [unitInterval.nonneg, unitInterval.le_one]

/-- Under `w_p`, the fundamental node `f` is ON with probability `p_f`. -/
theorem sum_sigWeight_on [DecidableEq F] (p : F → unitInterval) (f : F) :
    ∑ s with s f = true, sigWeight p s = p f := by
  rw [sum_filter]
  set c : F → Bool → ℝ := fun g b => if g = f then (if b then (p g : ℝ) else 0) else
    (if b then (p g : ℝ) else 1 - p g) with hc
  have key : ∀ s : Signature F, (if s f = true then sigWeight p s else 0) = ∏ g, c g (s g) := by
    intro s
    rw [sigWeight, ← mul_prod_erase univ (fun g => if s g then (p g : ℝ) else 1 - p g) (mem_univ f),
      ← mul_prod_erase univ (fun g => c g (s g)) (mem_univ f)]
    have : ∏ g ∈ univ.erase f, c g (s g) =
        ∏ g ∈ univ.erase f, (if s g then (p g : ℝ) else 1 - p g) :=
      prod_congr rfl fun g hg => by simp [hc, ne_of_mem_erase hg]
    rw [this]
    cases s f <;> simp [hc]
  simp_rw [key]
  rw [← Fintype.prod_sum c, ← mul_prod_erase univ _ (mem_univ f),
    prod_eq_one fun g hg => by simp [hc, ne_of_mem_erase hg]]
  simp [hc]

/-! ## The decoding estimator -/

/-- The inverse of the observation map on its image. -/
noncomputable def BCG.decode (G : BCG F N) : (G.obsv → Bool) → Signature F :=
  Function.invFun G.obs

theorem BCG.decode_obs (G : BCG F N) (hT : G.Transparent) (s : Signature F) :
    G.decode (G.obs s) = s :=
  Function.leftInverse_invFun hT s

/-- TeX `def:decoding-estimator`: `p̂_m(f)` from observations `o 0, …, o (m-1)`. -/
noncomputable def BCG.estimator (G : BCG F N) (o : ℕ → G.obsv → Bool) (m : ℕ) (f : F) : ℝ :=
  ((range m).filter fun k => G.decode (o k) f = true).card / m

/-! ## Probability -/

section probability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The sampling model of the TeX: independent random signatures with law `w_p`. -/
structure SamplingModel (p : F → unitInterval) (μ : Measure Ω) (S : ℕ → Ω → Signature F) :
    Prop where
  measurable : ∀ k, Measurable (S k)
  indep : iIndepFun S μ
  law : ∀ k s, μ (S k ⁻¹' {s}) = ENNReal.ofReal (sigWeight p s)

variable {p : F → unitInterval} {S : ℕ → Ω → Signature F}

/-- The indicator that the `k`-th decoded signature has `f` ON. -/
noncomputable def indicatorOn (S : ℕ → Ω → Signature F) (f : F) (k : ℕ) : Ω → ℝ :=
  fun ω => if S k ω f then 1 else 0

theorem measurable_indicatorOn (hS : SamplingModel p μ S) (f : F) (k : ℕ) :
    Measurable (indicatorOn S f k) :=
  (measurable_of_finite (fun s : Signature F => if s f then (1 : ℝ) else 0)).comp
    (hS.measurable k)

theorem measure_on (hS : SamplingModel p μ S) (f : F) (k : ℕ) :
    μ {ω | S k ω f = true} = ENNReal.ofReal (p f) := by
  classical
  have : {ω | S k ω f = true} = S k ⁻¹' ↑(univ.filter fun s : Signature F => s f = true) := by
    ext ω; simp
  rw [this, ← sum_measure_preimage_singleton _ fun y _ =>
    hS.measurable k (measurableSet_singleton y)]
  simp_rw [hS.law k]
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => sigWeight_nonneg p s, sum_sigWeight_on]

theorem integral_indicatorOn (hS : SamplingModel p μ S) (f : F) (k : ℕ) :
    μ[indicatorOn S f k] = (p f : ℝ) := by
  have : indicatorOn S f k = Set.indicator {ω | S k ω f = true} 1 := by
    funext ω; simp [indicatorOn, Set.indicator]
  rw [this, integral_indicator_one, measureReal_def, measure_on hS f k,
    ENNReal.toReal_ofReal (unitInterval.nonneg (p f))]
  exact hS.measurable k (Set.toFinite {s : Signature F | s f = true}).measurableSet

theorem memLp_indicatorOn (hS : SamplingModel p μ S) (f : F) (k : ℕ) (q) :
    MemLp (indicatorOn S f k) q μ :=
  MemLp.of_bound (measurable_indicatorOn hS f k).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => by unfold indicatorOn; split_ifs <;> simp)

theorem variance_indicatorOn (hS : SamplingModel p μ S) (f : F) (k : ℕ) :
    variance (indicatorOn S f k) μ = (p f : ℝ) * (1 - p f) := by
  rw [variance_eq_sub (memLp_indicatorOn hS f k 2)]
  have hsq : indicatorOn S f k ^ 2 = indicatorOn S f k := by
    funext ω; simp only [Pi.pow_apply, indicatorOn]; split_ifs <;> simp
  rw [hsq, integral_indicatorOn hS f k]; ring

theorem indepFun_indicatorOn (hS : SamplingModel p μ S) (f : F) {i j : ℕ} (hij : i ≠ j) :
    indicatorOn S f i ⟂ᵢ[μ] indicatorOn S f j :=
  (hS.indep.indepFun hij).comp
    (measurable_of_finite fun s : Signature F => if s f then (1 : ℝ) else 0)
    (measurable_of_finite fun s : Signature F => if s f then (1 : ℝ) else 0)

theorem estimator_eq (G : BCG F N) (hT : G.Transparent) (f : F) (m : ℕ) (ω : Ω) :
    G.estimator (fun k => G.obs (S k ω)) m f =
      (m : ℝ)⁻¹ • ∑ k ∈ range m, indicatorOn S f k ω := by
  rw [BCG.estimator, smul_eq_mul, div_eq_inv_mul]
  congr 1
  simp only [indicatorOn, G.decode_obs hT, sum_boole]

/-- The estimator as a random variable. -/
noncomputable def BCG.estimatorRV (G : BCG F N) (S : ℕ → Ω → Signature F) (m : ℕ) (f : F) :
    Ω → ℝ :=
  fun ω => G.estimator (fun k => G.obs (S k ω)) m f

/-- TeX `lem:decoded-bernoulli`: the decoded indicators are independent, each is `1`
with probability `p_f`, and `E[p̂_m(f)] = p_f`, `Var[p̂_m(f)] = p_f (1 - p_f) / m`. -/
theorem decoded_bernoulli (G : BCG F N) (hT : G.Transparent) (hS : SamplingModel G.p μ S)
    (f : F) (m : ℕ) (hm : 0 < m) :
    iIndepFun (fun k ω => if G.decode (G.obs (S k ω)) f then (1 : ℝ) else 0) μ ∧
    (∀ k, μ {ω | G.decode (G.obs (S k ω)) f = true} = ENNReal.ofReal (G.p f)) ∧
    μ[G.estimatorRV S m f] = (G.p f : ℝ) ∧
    variance (G.estimatorRV S m f) μ = (G.p f : ℝ) * (1 - G.p f) / m := by
  have hX : G.estimatorRV S m f = (m : ℝ)⁻¹ • ∑ k ∈ range m, indicatorOn S f k := by
    funext ω; rw [BCG.estimatorRV, estimator_eq G hT f m ω]; simp [Finset.sum_apply]
  refine ⟨?_, fun k => ?_, ?_, ?_⟩
  · simp only [G.decode_obs hT]
    exact hS.indep.comp (fun _ (s : Signature F) => if s f then (1 : ℝ) else 0)
      fun _ => measurable_of_finite _
  · simpa only [G.decode_obs hT] using measure_on hS f k
  · rw [hX]
    simp only [Pi.smul_apply, Finset.sum_apply]
    rw [integral_smul, integral_finsetSum _ fun k _ => (memLp_indicatorOn hS f k 1).integrable
      le_rfl]
    simp only [integral_indicatorOn hS f, sum_const, card_range, nsmul_eq_mul, smul_eq_mul]
    field_simp
  · rw [hX, variance_smul, IndepFun.variance_sum (fun k _ => memLp_indicatorOn hS f k 2)
      fun i _ j _ hij => indepFun_indicatorOn hS f hij]
    simp only [variance_indicatorOn hS f, sum_const, card_range, nsmul_eq_mul]
    field_simp

/-- TeX `thm:decoding-consistent`, quantitative part (Chebyshev). -/
theorem decoding_chebyshev (G : BCG F N) (hT : G.Transparent) (hS : SamplingModel G.p μ S)
    (f : F) (m : ℕ) (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    μ {ω | ε ≤ |G.estimatorRV S m f ω - (G.p f : ℝ)|} ≤
        ENNReal.ofReal ((G.p f : ℝ) * (1 - G.p f) / (m * ε ^ 2)) ∧
      ENNReal.ofReal ((G.p f : ℝ) * (1 - G.p f) / (m * ε ^ 2)) ≤
        ENNReal.ofReal (1 / (4 * m * ε ^ 2)) := by
  obtain ⟨-, -, hE, hV⟩ := decoded_bernoulli G hT hS f m hm
  have hX : G.estimatorRV S m f = (m : ℝ)⁻¹ • ∑ k ∈ range m, indicatorOn S f k := by
    funext ω; rw [BCG.estimatorRV, estimator_eq G hT f m ω]; simp [Finset.sum_apply]
  have hmem : MemLp (G.estimatorRV S m f) 2 μ := by
    rw [hX]; exact (memLp_finsetSum' _ fun k _ => memLp_indicatorOn hS f k 2).const_smul _
  refine ⟨?_, ENNReal.ofReal_le_ofReal ?_⟩
  · have := meas_ge_le_variance_div_sq hmem hε
    rw [hE, hV] at this
    exact this.trans_eq (by rw [div_div])
  · have h4 : (G.p f : ℝ) * (1 - G.p f) ≤ 1 / 4 := by nlinarith [sq_nonneg ((G.p f : ℝ) - 1 / 2)]
    have hpos : (0 : ℝ) < m * ε ^ 2 := by positivity
    rw [div_le_div_iff₀ hpos (by positivity)]
    nlinarith

/-- TeX `thm:decoding-consistent`: the decoding estimator converges to `p_f` almost surely. -/
theorem decoding_consistent (G : BCG F N) (hT : G.Transparent) (hS : SamplingModel G.p μ S)
    (f : F) : ∀ᵐ ω ∂μ, Tendsto (fun m => G.estimatorRV S m f ω) atTop (𝓝 (G.p f : ℝ)) := by
  have hident : ∀ i, IdentDistrib (indicatorOn S f i) (indicatorOn S f 0) μ μ := by
    intro i
    have hS' : IdentDistrib (S i) (S 0) μ μ :=
      { aemeasurable_fst := (hS.measurable i).aemeasurable
        aemeasurable_snd := (hS.measurable 0).aemeasurable
        map_eq := by
          rw [Measure.ext_iff_singleton]
          intro s
          rw [Measure.map_apply (hS.measurable i) (measurableSet_singleton s),
            Measure.map_apply (hS.measurable 0) (measurableSet_singleton s), hS.law, hS.law] }
    exact hS'.comp (measurable_of_finite fun s : Signature F => if s f then (1 : ℝ) else 0)
  have h := strong_law_ae (indicatorOn S f) ((memLp_indicatorOn hS f 0 1).integrable le_rfl)
    (fun i j hij => indepFun_indicatorOn hS f hij) hident
  rw [integral_indicatorOn hS f 0] at h
  filter_upwards [h] with ω hω
  simpa only [BCG.estimatorRV, estimator_eq G hT f] using hω

end probability

/-! ## Non-identifiability without transparency -/

open Classical in
/-- The probability of observing `o`: the total weight of the signatures that produce it. -/
noncomputable def BCG.obsProb [DecidableEq F] (G : BCG F N) (o : G.obsv → Bool) : ℝ :=
  ∑ s with G.obs s = o, sigWeight G.p s

namespace OrNode

/-- `f₁ → n ← f₂`, no inhibitors, `n` observable. -/
def G (p : Fin 2 → unitInterval) : BCG (Fin 2) Unit where
  edge a _ := a = .inl 0 ∨ a = .inl 1
  inhib _ _ _ := False
  inhib_edge _ _ _ h := h.elim
  inhib_ne_source _ _ _ h := h.elim
  obsv := Set.univ
  p := p
  has_parent _ := ⟨.inl 0, Or.inl rfl⟩
  acyclic := acyclic_of_rank (fun | .inl _ => 0 | .inr _ => 1) (by
    rintro u (_ | _) h
    · exact h.elim
    · rcases h with (rfl | rfl) | ⟨_, h⟩
      · exact zero_lt_one
      · exact zero_lt_one
      · exact h.elim)

/-- The observable node `n`. -/
def nObs (p : Fin 2 → unitInterval) : (G p).obsv := ⟨(), Set.mem_univ ()⟩

theorem eval_n (p : Fin 2 → unitInterval) (s : Signature (Fin 2)) :
    (G p).eval s (.inr ()) = (s 0 || s 1) := by
  let t : State (Fin 2) Unit := fun | .inl i => s i | .inr _ => (s 0 || s 1)
  have ht : (G p).Consistent t := by
    rintro ⟨⟩
    simp only [BCG.active, G, t]
    constructor
    · intro h
      rcases Bool.or_eq_true_iff.1 h with h | h
      · exact ⟨.inl 0, Or.inl rfl, h, fun _ hc => hc.elim⟩
      · exact ⟨.inl 1, Or.inr rfl, h, fun _ hc => hc.elim⟩
    · rintro ⟨a, (rfl | rfl), ha, -⟩ <;> simp_all
  have := (G p).consistent_unique ((G p).eval_consistent s).1 ht
    fun f => by rw [(G p).eval_inl]
  rw [this]

theorem sum_fin2_bool (h : (Fin 2 → Bool) → ℝ) :
    ∑ a, h a = h ![false, false] + h ![false, true] + (h ![true, false] + h ![true, true]) := by
  rw [Fintype.sum_equiv (finTwoArrowEquiv Bool) h (fun q => h ![q.1, q.2])
    fun a => congrArg h (TwoFund.fin2_fun_eq a)]
  simp [Fintype.sum_prod_type, add_comm]

theorem obsProb_eq (p : Fin 2 → unitInterval) (o : (G p).obsv → Bool) :
    (G p).obsProb o = if o (nObs p) then 1 - (1 - (p 0 : ℝ)) * (1 - p 1)
      else (1 - (p 0 : ℝ)) * (1 - p 1) := by
  have hobs : ∀ s, ((G p).obs s = o) ↔ (s 0 || s 1) = o (nObs p) := by
    intro s
    constructor
    · rintro rfl; exact (eval_n p s).symm
    · intro h; funext ⟨⟨⟩, hm⟩; exact (eval_n p s).trans h
  simp only [BCG.obsProb, sum_filter, hobs, sigWeight]
  rw [sum_fin2_bool]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, G]
  cases o (nObs p)
  · simp
  · simp; ring

end OrNode

/-- TeX `prop:not-identifiable`: a wiring and two different probability vectors that give the
same distribution of observations. -/
theorem not_identifiable : ∃ p p' : Fin 2 → unitInterval, p ≠ p' ∧
    (OrNode.G p).wiring = (OrNode.G p').wiring ∧
    ∀ b : Bool, (OrNode.G p).obsProb (fun _ => b) = (OrNode.G p').obsProb (fun _ => b) := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨![half, 0], ![0, half], fun h => ?_, rfl, fun b => ?_⟩
  · have := congrArg (fun q => (q 0 : ℝ)) h
    norm_num [half] at this
  · rw [OrNode.obsProb_eq, OrNode.obsProb_eq]
    simp [half]

end CausalGraphs
