import KPZJT.Proofs.GeometryGluing
import KPZJT.Proofs.GeometryGeneratorCalculus
import KPZJT.Proofs.Bridge

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal

namespace KPZJT.Geometry

private def diffusionStep (p : AugmentedState) (t : ℝ) (η : Profile) : AugmentedState :=
  (p.1 + Real.sqrt t * pathEnd η, p.2)

private def driftStep (p : AugmentedState) (t : ℝ) (η : Profile) : AugmentedState :=
  (0, Real.exp p.1 * pathArea 1 (Real.sqrt t • η),
    Real.exp (2*p.1) * quadraticArea 1 (Real.sqrt t • η))

@[fun_prop] private theorem continuous_diffusionStep (p : AugmentedState) (t : ℝ) :
    Continuous (diffusionStep p t) := by
  unfold diffusionStep pathEnd
  fun_prop

@[fun_prop] private theorem continuous_driftStep (p : AugmentedState) (t : ℝ) :
    Continuous (driftStep p t) := by
  unfold driftStep
  have h₁ := continuous_pathArea 1
  have h₂ := continuous_quadraticArea 1
  fun_prop

private theorem pathArea_one_zero : pathArea 1 (0 : Profile) = 1 := by
  rw [pathArea_eq_physical_unitArea]
  change (1:ℝ) * (∫ s in (0 : ℝ)..1, Real.exp ((0 : Profile) (clampUnit s))) = 1
  simp

private theorem quadraticArea_one_zero : quadraticArea 1 (0 : Profile) = 1 := by
  unfold quadraticArea quadraticAreaAt
  change (1:ℝ) * (∫ s in (0 : ℝ)..1, Real.exp (2 * (0 : Profile) (clampUnit s))) = 1
  simp

private theorem driftStep_tendsto (p : AugmentedState) (η : Profile) :
    Tendsto (fun t => driftStep p t η) (𝓝[>] (0 : ℝ))
      (𝓝 ((0, Real.exp p.1, Real.exp (2*p.1)) : AugmentedState)) := by
  have h : Continuous fun t => driftStep p t η := by
    unfold driftStep
    have h₁ := continuous_pathArea 1
    have h₂ := continuous_quadraticArea 1
    fun_prop
  have h₀ : driftStep p 0 η = (0, Real.exp p.1, Real.exp (2*p.1)) := by
    simp [driftStep, pathArea_one_zero, quadraticArea_one_zero]
  rw [← h₀]
  exact (h.continuousAt.tendsto).mono_left nhdsWithin_le_nhds

private theorem diffusionStep_tendsto (p : AugmentedState) (η : Profile) :
    Tendsto (fun t => diffusionStep p t η) (𝓝[>] (0 : ℝ)) (𝓝 p) := by
  have h : Continuous fun t => diffusionStep p t η := by unfold diffusionStep; fun_prop
  have h₀ : diffusionStep p 0 η = p := by simp [diffusionStep]
  have hlim := h.continuousAt (x := (0 : ℝ)) |>.tendsto
  rw [h₀] at hlim
  exact hlim.mono_left nhdsWithin_le_nhds

private theorem pathArea_one_exp_bound (c : ℝ) (η : Profile) :
    pathArea 1 (c • η) ≤ Real.exp (|c| * ‖η‖) := by
  rw [pathArea_eq_physical_unitArea, one_mul]
  change (∫ s in (0 : ℝ)..1, Real.exp (c * η (clampUnit s))) ≤ _
  have h : Continuous (fun s => Real.exp (c * η (clampUnit s))) :=
    Real.continuous_exp.comp ((η.continuous.comp continuous_projIcc).const_mul c)
  have hle (s : ℝ) : Real.exp (c * η (clampUnit s)) ≤ Real.exp (|c| * ‖η‖) := by
    apply Real.exp_le_exp.mpr
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (η.norm_coe_le_norm _) (abs_nonneg _)
  simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using
    intervalIntegral.integral_mono_on (μ := volume) zero_le_one (h.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1) (fun s _ => hle s)

private theorem driftStep_bound (p : AugmentedState) {t : ℝ} (ht₁ : t ≤ 1)
    (η : Profile) :
    ‖driftStep p t η‖ ≤ (Real.exp p.1 + Real.exp (2*p.1)) * Real.exp (2 * ‖η‖) := by
  have hS₀ := Real.sqrt_nonneg t
  have hS₁ : Real.sqrt t ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ht₁
  have hA₀ : 0 ≤ pathArea 1 (Real.sqrt t • η) := by
    rw [pathArea_eq_physical_unitArea, one_mul]
    exact (exponentialUnitArea_pos _).le
  have hBexp : quadraticArea 1 (Real.sqrt t • η) = pathArea 1 ((2*Real.sqrt t) • η) := by
    rw [pathArea_eq_physical_unitArea]
    change (1 : ℝ) * (∫ s in (0 : ℝ)..1, Real.exp (2 * (Real.sqrt t * η (clampUnit s)))) =
      1 * ∫ s in (0 : ℝ)..1, Real.exp ((2*Real.sqrt t) * η (clampUnit s))
    simp only [mul_assoc]
  have hB₀ : 0 ≤ quadraticArea 1 (Real.sqrt t • η) := by
    rw [hBexp, pathArea_eq_physical_unitArea, one_mul]
    exact (exponentialUnitArea_pos _).le
  have hA : pathArea 1 (Real.sqrt t • η) ≤ Real.exp (2*‖η‖) := by
    refine (pathArea_one_exp_bound _ _).trans (Real.exp_le_exp.mpr ?_)
    rw [abs_of_nonneg hS₀]
    exact mul_le_mul_of_nonneg_right (hS₁.trans (by norm_num)) (norm_nonneg _)
  have hB : quadraticArea 1 (Real.sqrt t • η) ≤ Real.exp (2*‖η‖) := by
    rw [hBexp]
    refine (pathArea_one_exp_bound _ _).trans (Real.exp_le_exp.mpr ?_)
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hA' := mul_le_mul_of_nonneg_left hA (Real.exp_pos p.1).le
  have hB' := mul_le_mul_of_nonneg_left hB (Real.exp_pos (2*p.1)).le
  simp only [driftStep, Prod.norm_def, norm_zero,
    Real.norm_of_nonneg (mul_nonneg (Real.exp_pos p.1).le hA₀),
    Real.norm_of_nonneg (mul_nonneg (Real.exp_pos (2*p.1)).le hB₀)]
  rw [max_le_iff, max_le_iff, add_mul]
  exact ⟨by positivity, hA'.trans (le_add_of_nonneg_right (by positivity)),
    hB'.trans (le_add_of_nonneg_left (by positivity))⟩

private theorem wienerLaw_scale {t variance : ℝ} (ht : 0 < t) :
    (wienerLaw 1 variance).map (fun η => Real.sqrt t • η) = wienerLaw t variance := by
  rw [wienerLaw, wienerMeasure_map_smul, Real.sq_sqrt ht.le, wienerLaw, mul_one,
    mul_comm variance t, Real.toNNReal_mul ht.le]

private theorem cuttingTransition_step {t : ℝ} (ht : 0 < t) (variance : ℝ) (p : AugmentedState) :
    cuttingTransition variance t p = (wienerLaw 1 variance).map
      (fun η => diffusionStep p t η + t • driftStep p t η) := by
  unfold cuttingTransition cuttingLaw
  rw [← wienerLaw_scale (variance := variance) ht,
    Measure.map_map (continuous_cuttingState_terminal ht).measurable (measurable_const_smul _)]
  have hState : Measurable (cuttingState t t ∘ fun η : Profile => Real.sqrt t • η) :=
    (continuous_cuttingState_terminal ht).measurable.comp (measurable_const_smul _)
  have hProd : Measurable (cuttingProduct p) :=
    (continuous_cuttingProduct.comp (continuous_const.prodMk continuous_id)).measurable
  rw [Measure.map_map hProd hState]
  apply Measure.map_congr
  filter_upwards with η
  have hArea (f : Profile) : pathArea t f = t * pathArea 1 f := by simp [pathArea]
  have hQuadratic (f : Profile) : quadraticArea t f = t * quadraticArea 1 f := by
    simp [quadraticArea, quadraticAreaAt]
  change cuttingProduct p (cuttingState t t (Real.sqrt t • η)) =
    diffusionStep p t η + t • driftStep p t η
  rw [cuttingState_terminal ht, cuttingProduct, hArea, hQuadratic]
  simp only [diffusionStep, driftStep, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero]
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

private theorem slice_compactSupport {f : AugmentedState → ℝ} (hf : HasCompactSupport f)
    (a b : ℝ) : HasCompactSupport (fun x => f (x,a,b)) := by
  have hC : IsCompact (Prod.fst '' tsupport f) := hf.image continuous_fst
  apply hC.of_isClosed_subset isClosed_closure
  refine closure_minimal (fun x hx => ?_) hC.isClosed
  exact ⟨(x,a,b), subset_tsupport _ hx, rfl⟩

private theorem endpoint_memLp (variance : ℝ) : MemLp pathEnd 2 (wienerLaw 1 variance) := by
  have h : HasLaw pathEnd (gaussianReal 0 (variance*1).toNNReal) (wienerLaw 1 variance) :=
    ⟨(continuous_eval_const _).aemeasurable, endpoint_wiener_law 1 variance⟩
  exact h.hasGaussianLaw.memLp_two

private theorem endpoint_sq_integral {variance : ℝ} (hvar : 0 ≤ variance) :
    (∫ η, (pathEnd η)^2 ∂wienerLaw 1 variance) = variance := by
  have h : HasLaw pathEnd (gaussianReal 0 variance.toNNReal) (wienerLaw 1 variance) := by
    refine ⟨(continuous_eval_const _).aemeasurable, ?_⟩
    simpa only [mul_one] using endpoint_wiener_law 1 variance
  have hMean : ∫ η, pathEnd η ∂wienerLaw 1 variance = 0 :=
    h.integral_eq.trans integral_id_gaussianReal
  have hVar : Var[pathEnd; wienerLaw 1 variance] = variance := by
    rw [h.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ hvar]
  rw [variance_eq_integral h.aemeasurable, hMean] at hVar
  simpa only [sub_zero] using hVar

private theorem endpoint_integral_zero (variance : ℝ) :
    (∫ η, pathEnd η ∂wienerLaw 1 variance) = 0 := by
  have h : HasLaw pathEnd (gaussianReal 0 (variance*1).toNNReal) (wienerLaw 1 variance) :=
    ⟨(continuous_eval_const _).aemeasurable, endpoint_wiener_law 1 variance⟩
  exact h.integral_eq.trans integral_id_gaussianReal

private theorem endpoint_sq_integrable (variance : ℝ) :
    Integrable (fun η => (pathEnd η)^2) (wienerLaw 1 variance) := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    (endpoint_memLp variance).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)

private def diffusionQuotient (f : ℝ → ℝ) (x t : ℝ) (η : Profile) : ℝ :=
  quadraticRemainder f x (x + Real.sqrt t * pathEnd η) / t

private theorem continuous_diffusionQuotient {f : ℝ → ℝ} (hf : Continuous f) (x t : ℝ) :
    Continuous (diffusionQuotient f x t) := by
  unfold diffusionQuotient quadraticRemainder pathEnd
  fun_prop

private theorem diffusionQuotient_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M : ℝ}
    (hM : ∀ y, ‖deriv (deriv f) y‖ ≤ M) (x : ℝ) {t : ℝ} (ht : 0 < t) (η : Profile) :
    ‖diffusionQuotient f x t η‖ ≤ (M/2) * (pathEnd η)^2 := by
  unfold diffusionQuotient
  rw [norm_div, Real.norm_of_nonneg ht.le]
  calc
    _ ≤ (M*(x+Real.sqrt t*pathEnd η-x)^2/2)/t :=
      div_le_div_of_nonneg_right (quadraticRemainder_norm_bound hf M hM _ _) ht.le
    _ = _ := by
      rw [add_sub_cancel_left, mul_pow, Real.sq_sqrt ht.le]
      field_simp

private theorem diffusionQuotient_tendsto {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (x : ℝ) (η : Profile) :
    Tendsto (fun t => diffusionQuotient f x t η) (𝓝[>] (0 : ℝ))
      (𝓝 ((deriv (deriv f) x/2) * (pathEnd η)^2)) := by
  by_cases hy : pathEnd η = 0
  · simp [diffusionQuotient, quadraticRemainder, hy]
  · have h : Continuous (fun t : ℝ => x + Real.sqrt t * pathEnd η) := by fun_prop
    have hlim : Tendsto (fun t : ℝ => x + Real.sqrt t * pathEnd η) (𝓝[>] (0 : ℝ)) (𝓝[≠] x) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have he := h.continuousAt (x := (0 : ℝ)) |>.tendsto
        simpa only [Real.sqrt_zero, zero_mul, add_zero] using he.mono_left nhdsWithin_le_nhds
      · exact (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).mono
          fun t ht => by
            intro he
            change x + Real.sqrt t * pathEnd η = x at he
            exact (mul_ne_zero (Real.sqrt_pos.2 ht).ne' hy) (by linarith)
    have h := ((quadraticRemainder_tendsto hf x).comp hlim).mul_const ((pathEnd η)^2)
    refine h.congr' ?_
    filter_upwards [show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin] with t ht
    change quadraticRemainder f x (x+Real.sqrt t*pathEnd η) /
      (x+Real.sqrt t*pathEnd η-x)^2 * (pathEnd η)^2 = _
    rw [diffusionQuotient, add_sub_cancel_left, mul_pow, Real.sq_sqrt ht.le]
    field_simp

private theorem diffusionQuotient_integral_tendsto {variance : ℝ} (hvar : 0 ≤ variance)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hComp : HasCompactSupport f) (x : ℝ) :
    Tendsto (fun t => ∫ η, diffusionQuotient f x t η ∂wienerLaw 1 variance) (𝓝[>] (0 : ℝ))
      (𝓝 (variance/2 * deriv (deriv f) x)) := by
  have h₂ : Continuous (deriv (deriv f)) := by
    have hf₂ := hf
    change ContDiff ℝ (1+1) f at hf₂
    exact (contDiff_one_iff_deriv.mp (contDiff_succ_iff_deriv.mp hf₂).2.2).2
  obtain ⟨M,hM⟩ := h₂.bounded_above_of_compact_support hComp.deriv.deriv
  have hLimit := tendsto_integral_filter_of_dominated_convergence (μ := wienerLaw 1 variance)
    (F := fun t => diffusionQuotient f x t)
    (f := fun η => (deriv (deriv f) x/2)*(pathEnd η)^2)
    (fun η => (M/2)*(pathEnd η)^2)
    (Eventually.of_forall fun t => (continuous_diffusionQuotient hf.continuous x t).aestronglyMeasurable)
    ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).mono fun t ht =>
      ae_of_all _ (diffusionQuotient_bound hf hM x ht))
    ((endpoint_sq_integrable variance).const_mul _)
    (ae_of_all _ (diffusionQuotient_tendsto hf x))
  rw [integral_const_mul, endpoint_sq_integral hvar] at hLimit
  convert hLimit using 2
  ring

private def driftQuotient (f : AugmentedState → ℝ) (p : AugmentedState) (t : ℝ) (η : Profile) : ℝ :=
  (f (diffusionStep p t η + t • driftStep p t η) - f (diffusionStep p t η)) / t

private theorem continuous_driftQuotient {f : AugmentedState → ℝ} (hf : Continuous f)
    (p : AugmentedState) (t : ℝ) : Continuous (driftQuotient f p t) := by
  unfold driftQuotient
  fun_prop

private theorem driftQuotient_integral_tendsto (variance : ℝ)
    {f : AugmentedState → ℝ} (hf : ContDiff ℝ 2 f) (hComp : HasCompactSupport f)
    (p : AugmentedState) :
    Tendsto (fun t => ∫ η, driftQuotient f p t η ∂wienerLaw 1 variance) (𝓝[>] (0 : ℝ))
      (𝓝 (fderiv ℝ f p (0, Real.exp p.1, Real.exp (2*p.1)))) := by
  have hFc : HasCompactSupport (fderiv ℝ f) := hComp.fderiv ℝ
  obtain ⟨M,hM⟩ := (hf.continuous_fderiv (by norm_num)).bounded_above_of_compact_support hFc
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM p)
  let c := M * (Real.exp p.1 + Real.exp (2*p.1))
  have hLimit := tendsto_integral_filter_of_dominated_convergence (μ := wienerLaw 1 variance)
    (F := fun t => driftQuotient f p t)
    (f := fun _ => fderiv ℝ f p (0, Real.exp p.1, Real.exp (2*p.1)))
    (fun η => c * Real.exp (2*‖η‖))
    (Eventually.of_forall fun t => (continuous_driftQuotient hf.continuous p t).aestronglyMeasurable)
    ?_ ((wiener_exp_norm 1 variance 2).const_mul c)
    (ae_of_all _ fun η => movingDifference_tendsto (hf.of_le (by norm_num))
      (diffusionStep_tendsto p η) (driftStep_tendsto p η))
  · simpa only [integral_const, probReal_univ, one_smul] using hLimit
  · have hPos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    have hLe : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
    filter_upwards [hPos, hLe] with t ht ht₁
    refine ae_of_all _ fun η => ?_
    calc
      _ ≤ M * ‖driftStep p t η‖ :=
        movingDifference_norm_bound (hf.differentiable (by norm_num)) M hM _ _ ht
      _ ≤ _ := by
        unfold c
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (driftStep_bound p ht₁.le η) hM₀

private theorem drift_directional {f : AugmentedState → ℝ} (hf : Differentiable ℝ f)
    (p : AugmentedState) :
    fderiv ℝ f p (0, Real.exp p.1, Real.exp (2*p.1)) =
      Real.exp p.1 * deriv (fun a => f (p.1,a,p.2.2)) p.2.1 +
      Real.exp (2*p.1) * deriv (fun b => f (p.1,p.2.1,b)) p.2.2 := by
  have h₁ : HasDerivAt (fun a : ℝ => (p.1,a,p.2.2)) ((0,1,0) : AugmentedState) p.2.1 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
  have h₂ : HasDerivAt (fun b : ℝ => (p.1,p.2.1,b)) ((0,0,1) : AugmentedState) p.2.2 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  have he₁ : deriv (fun a => f (p.1,a,p.2.2)) p.2.1 = fderiv ℝ f p (0,1,0) :=
    ((hf p).hasFDerivAt.comp_hasDerivAt _ h₁).deriv
  have he₂ : deriv (fun b => f (p.1,p.2.1,b)) p.2.2 = fderiv ℝ f p (0,0,1) :=
    ((hf p).hasFDerivAt.comp_hasDerivAt _ h₂).deriv
  rw [he₁, he₂]
  rw [show ((0, Real.exp p.1, Real.exp (2*p.1)) : AugmentedState) =
      Real.exp p.1 • ((0,1,0) : AugmentedState) + Real.exp (2*p.1) • ((0,0,1) : AugmentedState) by
      simp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem cuttingGenerator_limit {variance : ℝ} (hvar : 0 ≤ variance)
    (f : AugmentedState → ℝ) (p : AugmentedState) (hf : ContDiff ℝ 2 f) (hComp : HasCompactSupport f) :
    Tendsto (fun t => ((∫ q, f q ∂cuttingTransition variance t p) - f p) / t)
      (𝓝[>] 0) (𝓝 (cuttingGenerator variance f p)) := by
  let g := fun z : ℝ => f (z,p.2)
  have hg : ContDiff ℝ 2 g := hf.comp (by fun_prop)
  have hgComp : HasCompactSupport g := slice_compactSupport hComp p.2.1 p.2.2
  have hD := driftQuotient_integral_tendsto variance hf hComp p
  have hQ := diffusionQuotient_integral_tendsto hvar hg hgComp p.1
  have hCombine : (fderiv ℝ f p (0, Real.exp p.1, Real.exp (2*p.1))) +
      variance/2 * deriv (deriv g) p.1 = cuttingGenerator variance f p := by
    rw [drift_directional (hf.differentiable (by norm_num)), cuttingGenerator]
    unfold g
    ring
  have h := hD.add hQ
  rw [hCombine] at h
  refine h.congr' ?_
  filter_upwards [show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin] with t ht
  let w := wienerLaw 1 variance
  let F := fun η => f (diffusionStep p t η + t • driftStep p t η)
  let Q := diffusionQuotient g p.1 t
  let D := driftQuotient f p t
  let J := fun η => Real.sqrt t * deriv g p.1 * pathEnd η
  have hF : Continuous F := by unfold F; fun_prop
  have hbase : Continuous (fun η => f (diffusionStep p t η)) := by fun_prop
  obtain ⟨M,hM⟩ := hf.continuous.bounded_above_of_compact_support hComp
  have hFi : Integrable F w :=
    (integrable_const M).mono' hF.aestronglyMeasurable (ae_of_all _ fun η => hM _)
  have hFi' : Integrable (fun η => f (diffusionStep p t η)) w :=
    (integrable_const M).mono' hbase.aestronglyMeasurable (ae_of_all _ fun η => hM _)
  have hJi : Integrable J w := ((endpoint_memLp variance).integrable (by norm_num)).const_mul _
  have hDi : Integrable D w := (hFi.sub hFi').div_const _
  have hQη (η : Profile) : Q η = (f (diffusionStep p t η)-f p-J η)/t := by
    unfold Q diffusionQuotient quadraticRemainder J diffusionStep g
    rw [add_sub_cancel_left]
    ring
  have hQi : Integrable Q w :=
    (((hFi'.sub (integrable_const (f p))).sub hJi).div_const _).congr
      (ae_of_all _ fun η => (hQη η).symm)
  have hSum (η : Profile) : D η + Q η = (F η - f p - J η)/t := by
    change (F η -f (diffusionStep p t η))/t + Q η = _
    rw [hQη]
    ring
  have hJ : (∫ η, J η ∂w) = 0 := by
    change (∫ η, (Real.sqrt t * deriv g p.1) * pathEnd η ∂w) = _
    rw [integral_const_mul, endpoint_integral_zero, mul_zero]
  change (∫ η, D η ∂w) + (∫ η, Q η ∂w) = _
  rw [← integral_add hDi hQi]
  simp_rw [hSum]
  have hFj : Integrable (fun η => F η - f p) w := hFi.sub (integrable_const _)
  have hStep : Measurable (fun η => diffusionStep p t η + t • driftStep p t η) :=
    ((continuous_diffusionStep p t).add ((continuous_driftStep p t).const_smul t)).measurable
  rw [integral_div, integral_sub hFj hJi, integral_sub hFi (integrable_const (f p)),
    hJ, integral_const, probReal_univ, one_smul, sub_zero, cuttingTransition_step ht variance p,
    integral_map hStep.aemeasurable hf.continuous.aestronglyMeasurable]

end KPZJT.Geometry
