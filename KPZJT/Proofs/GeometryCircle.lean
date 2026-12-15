import KPZJT.Claims.GeometryCircle
import KPZJT.Proofs.GeometryInterval

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace KPZJT.Geometry

theorem circleDerivative_endpoints (φ : CircleDiffeomorphism) :
    circleDerivative φ 1 = circleDerivative φ 0 := by
  simp [circleDerivative, intervalClock_derivative, φ.2.property.1, φ.2.property.2]

private theorem wiener_ae_endpoint_ne_zero {L variance : ℝ} (hL : 0 < L)
    (hvariance : 0 < variance) :
    ∀ᵐ η ∂wienerLaw L variance, pathEnd η ≠ 0 := by
  have hEnd : Measurable pathEnd := (continuous_eval_const _).measurable
  have hMap : (wienerLaw L variance).map pathEnd =
      gaussianReal 0 (variance * L).toNNReal := by
    change (wienerMeasure (variance * L).toNNReal : Measure Profile).map (fun η => η 1) = _
    rw [map_eval_wienerMeasure]
    change gaussianReal 0 ((variance * L).toNNReal * (1 : ℝ≥0)) = _
    rw [mul_one]
  have hVar : (variance * L).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr (mul_pos hvariance hL)).ne'
  have := nullSingletonClass_gaussianReal (μ := 0) hVar
  have hNull : wienerLaw L variance (pathEnd ⁻¹' {(0 : ℝ)}) = 0 := by
    rw [← Measure.map_apply hEnd (measurableSet_singleton 0), hMap, measure_singleton]
  simpa only [ae_iff, not_not, Set.preimage, Set.mem_singleton_iff] using hNull

private theorem wiener_ae_derivative_mismatch {L variance : ℝ} (hL : 0 < L)
    (hvariance : 0 < variance) :
    ∀ᵐ η ∂wienerLaw L variance,
      intervalDerivative L (intervalClock η) 1 ≠ intervalDerivative L (intervalClock η) 0 := by
  have hStart := ae_eval_zero_wienerMeasure (variance * L).toNNReal
  filter_upwards [hStart, wiener_ae_endpoint_ne_zero hL hvariance] with η hη₀ hη₁
  have hArea : pathArea L η ≠ 0 := by
    rw [pathArea_eq_physical_unitArea]
    exact (mul_pos hL (exponentialUnitArea_pos η)).ne'
  intro h
  simp only [intervalClock_derivative] at h
  exact hη₁ (Real.exp_injective ((div_left_inj₀ hArea).mp h) |>.trans hη₀)

private theorem ae_intervalLaw_derivative_mismatch {L variance : ℝ} (hL : 0 < L)
    (hvariance : 0 < variance) (Q : Measure Profile) (hQ : Q ≪ wienerLaw L variance) :
    ∀ᵐ φ ∂Q.map intervalClock, intervalDerivative L φ 1 ≠ intervalDerivative L φ 0 := by
  let : BorelSpace IntervalDiffeomorphism :=
    inferInstanceAs (BorelSpace {d : Profile // (∀ t, 0 < d t) ∧ unitPrimitive d 1 = 1})
  have hDeriv (t : unitInterval) : Continuous fun φ : IntervalDiffeomorphism =>
      intervalDerivative L φ t :=
    ((continuous_eval_const t).comp continuous_subtype_val).div_const L
  have hSet : MeasurableSet {φ : IntervalDiffeomorphism |
      intervalDerivative L φ 1 ≠ intervalDerivative L φ 0} :=
    (isClosed_eq (hDeriv 1) (hDeriv 0)).measurableSet.compl
  rw [ae_map_iff continuous_intervalClock.measurable.aemeasurable hSet]
  exact hQ.ae_le (wiener_ae_derivative_mismatch hL hvariance)

theorem rawIntervalLaw_ae_derivative_mismatch {L variance : ℝ} (hL : 0 < L)
    (hvariance : 0 < variance) (u v : ℝ) :
    ∀ᵐ φ ∂rawIntervalLaw L variance u v,
      intervalDerivative L φ 1 ≠ intervalDerivative L φ 0 :=
  ae_intervalLaw_derivative_mismatch hL hvariance _ (withDensity_absolutelyContinuous _ _)

theorem suppressiveIntervalLaw_ae_derivative_mismatch {L variance : ℝ} (hL : 0 < L)
    (hvariance : 0 < variance) (u v : ℝ) :
    ∀ᵐ φ ∂suppressiveIntervalLaw L variance u v,
      intervalDerivative L φ 1 ≠ intervalDerivative L φ 0 :=
  ae_intervalLaw_derivative_mismatch hL hvariance _ (withDensity_absolutelyContinuous _ _)

theorem circleClock_identities {L : ℝ} (hL : 0 < L) (η : Profile)
    (hη₀ : η 0 = 0) (hη₁ : pathEnd η = 0) (θ : UnitCircle) :
    (∀ t, circleValue (circleClock (η,θ)) t = θ + ((areaAt L η t / pathArea L η) : UnitCircle)) ∧
    (∀ t, circleDerivative (circleClock (η,θ)) t = L * Real.exp (η t) / pathArea L η) ∧
    circleEnergy (circleClock (η,θ)) = L * quadraticArea L η / (pathArea L η)^2 := by
  have hPin := pinProfile_of_pinned η hη₀ hη₁
  have hArea : pathArea L η = L * pathArea 1 η := by
    simp only [pathArea_eq_physical_unitArea, one_mul]
  have hQuad : quadraticArea L η = L * quadraticArea 1 η := by
    simp only [quadraticArea, quadraticAreaAt, one_mul]
  refine ⟨fun t => ?_, fun t => ?_, ?_⟩
  · change θ + (intervalValue (intervalClock (pinProfile η).val) t : UnitCircle) = _
    rw [hPin, intervalClock_value hL]
  · change intervalDerivative 1 (intervalClock (pinProfile η).val) t = _
    rw [hPin, intervalClock_derivative, hArea]
    field_simp
  · change intervalDerivativeEnergy 1 (intervalClock (pinProfile η).val) = _
    rw [hPin, intervalClock_energy, hArea, hQuad]
    field_simp

theorem conditionedGapBridge_ae_circleClock_identities {L : ℝ} (hL : 0 < L)
    (variance u v : ℝ) :
    ∀ᵐ η ∂conditionedGapBridge L variance u v, ∀ θ,
      (∀ t, circleValue (circleClock (η,θ)) t =
        θ + ((areaAt L η t / pathArea L η) : UnitCircle)) ∧
      (∀ t, circleDerivative (circleClock (η,θ)) t = L * Real.exp (η t) / pathArea L η) ∧
      circleEnergy (circleClock (η,θ)) = L * quadraticArea L η / (pathArea L η)^2 := by
  filter_upwards [endpointConditionedLaw_endpoints L variance (u + v) 0] with η hη
  exact circleClock_identities hL η hη.1 hη.2

private theorem continuous_bridgeChart (z : ℝ) : Continuous (bridgeChart z) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Profile × unitInterval =>
    p.1 p.2 - (p.2 : ℝ) * p.1 1 + (p.2 : ℝ) * z)
  fun_prop

theorem bridgeChart_norm_le (z : ℝ) (η : Profile) :
    ‖bridgeChart z η‖ ≤ 2 * ‖η‖ + |z| := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  have ht : |(t : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg t.property.1]
    exact t.property.2
  change |η t - (t : ℝ) * η 1 + (t : ℝ) * z| ≤ _
  calc
    _ ≤ |η t - (t : ℝ) * η 1| + |(t : ℝ) * z| := abs_add_le _ _
    _ ≤ |η t| + |(t : ℝ) * η 1| + |(t : ℝ) * z| := by gcongr; exact abs_sub _ _
    _ ≤ ‖η‖ + 1 * ‖η‖ + 1 * |z| := by
      simp only [abs_mul]
      gcongr
      exacts [η.norm_coe_le_norm t, η.norm_coe_le_norm 1]
    _ = _ := by ring

theorem bridgeLaw_integrable_exp_norm (L variance z c : ℝ) :
    Integrable (fun η : Profile => Real.exp (c * ‖η‖)) (bridgeLaw L variance z) := by
  have hCont : Continuous (fun η : Profile => Real.exp (c * ‖η‖)) := by fun_prop
  rw [bridgeLaw, integrable_map_measure hCont.aestronglyMeasurable
    (continuous_bridgeChart z).measurable.aemeasurable]
  refine ((wiener_exp_norm L variance (2 * |c|)).const_mul (Real.exp (|c| * |z|))).mono'
    (hCont.comp (continuous_bridgeChart z)).aestronglyMeasurable ?_
  exact ae_of_all _ fun η => by
    rw [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add,
      Real.exp_le_exp]
    calc
      _ ≤ |c| * ‖bridgeChart z η‖ := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
      _ ≤ |c| * (2 * ‖η‖ + |z|) :=
        mul_le_mul_of_nonneg_left (bridgeChart_norm_le z η) (abs_nonneg _)
      _ = _ := by ring

private theorem pathArea_positive {L : ℝ} (hL : 0 < L) (η : Profile) :
    0 < pathArea L η := by
  rw [pathArea_eq_physical_unitArea]
  exact mul_pos hL (exponentialUnitArea_pos η)

private theorem continuous_pathArea_rpow {L : ℝ} (hL : 0 < L) (c : ℝ) :
    Continuous (fun η : Profile => (pathArea L η)^c) := by
  apply continuous_iff_continuousAt.mpr
  intro η
  exact (Real.continuousAt_rpow_const _ c (Or.inl (pathArea_positive hL η).ne')).comp
    (f := pathArea L) (continuous_pathArea L).continuousAt

private instance bridgeLaw_probability (L variance z : ℝ) :
    IsProbabilityMeasure (bridgeLaw L variance z) :=
  (Measure.isProbabilityMeasure_map_iff (continuous_bridgeChart z).measurable.aemeasurable).2
    (wienerLaw_prob L variance)

theorem bridgeLaw_integrable_area_power {L : ℝ} (hL : 0 < L) (variance S z : ℝ) :
    Integrable (fun η => (pathArea L η)^(-S)) (bridgeLaw L variance z) := by
  have hEq : rawGapWeight L S 0 = fun η => (pathArea L η)^(-S) := by
    funext η
    simp only [rawGapWeight, add_zero, zero_mul, Real.exp_zero, mul_one]
  rw [← hEq]
  exact integrable_rawGapWeight_of_exp_norm hL S 0 (bridgeLaw_integrable_exp_norm L variance z)

theorem bridgeZ_positive {L : ℝ} (hL : 0 < L) (variance S : ℝ) :
    0 < bridgeZ L variance S :=
  integral_pos_of_pos_weight (bridgeLaw_integrable_area_power hL variance S 0)
    (fun η => Real.rpow_pos_of_pos (pathArea_positive hL η) _)

theorem endpointConditionedLaw_probability {L : ℝ} (hL : 0 < L) (variance S z : ℝ) :
    IsProbabilityMeasure (endpointConditionedLaw L variance S z) := by
  have hi := bridgeLaw_integrable_area_power hL variance S z
  have hp (η : Profile) : 0 < (pathArea L η)^(-S) :=
    Real.rpow_pos_of_pos (pathArea_positive hL η) _
  exact normalizedWeight_probability hi (fun η => (hp η).le) (integral_pos_of_pos_weight hi hp)

theorem conditionedGapBridge_untilt {L : ℝ} (hL : 0 < L) (variance u v : ℝ) :
    (conditionedGapBridge L variance u v).withDensity (fun η =>
      ENNReal.ofReal (bridgeZ L variance (u+v) * (pathArea L η)^(u+v))) =
      bridgeLaw L variance 0 := by
  let S := u+v
  let Z := bridgeZ L variance S
  have hZ : 0 < Z := bridgeZ_positive hL variance S
  have hneg := ((continuous_pathArea_rpow hL (-S)).div_const Z).measurable.ennreal_ofReal
  have hpos := ((continuous_pathArea_rpow hL S).const_mul Z).measurable.ennreal_ofReal
  change ((bridgeLaw L variance 0).withDensity
      (fun η => ENNReal.ofReal ((pathArea L η)^(-S) / Z))).withDensity _ = _
  rw [← withDensity_mul _ hneg hpos]
  suffices
    (fun η => ENNReal.ofReal ((pathArea L η)^(-S) / Z)) *
      (fun η => ENNReal.ofReal (Z * (pathArea L η)^S)) = 1 by
    rw [this, withDensity_one]
  funext η
  have hA := pathArea_positive hL η
  have hpower := Real.rpow_pos_of_pos hA S
  simp only [Pi.mul_apply, Pi.one_apply]
  rw [← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hA.le _) hZ.le),
    Real.rpow_neg hA.le, show (pathArea L η ^ S)⁻¹ / Z * (Z * pathArea L η ^ S) = 1 by
      field_simp, ENNReal.ofReal_one]

private instance uniformRotation_probability : IsProbabilityMeasure uniformRotation := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  exact inferInstanceAs (IsProbabilityMeasure (AddCircle.haarAddCircle (T := 1)))

private theorem continuous_circleClock : Continuous circleClock := by
  have hpin : Continuous pinProfile := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : Profile × unitInterval =>
      p.1 p.2 - p.1 0 - (p.2 : ℝ) * (p.1 1 - p.1 0))
    fun_prop
  exact continuous_snd.prodMk (hpin.comp continuous_fst)

private theorem continuous_circleEnhancement {L : ℝ} (hL : 0 < L) (variance : ℝ) :
    Continuous (circleEnhancement L variance) := by
  unfold circleEnhancement
  exact Real.continuous_exp.comp (((continuous_quadraticArea L).const_mul _).div
    ((continuous_pathArea L).pow 2) (fun η => pow_ne_zero _ (pathArea_positive hL η).ne'))

private theorem gapCircle_density {L : ℝ} (hL : 0 < L) (variance u v : ℝ) :
    (((conditionedGapBridge L variance u v).prod uniformRotation).withDensity
      (fun p => ENNReal.ofReal ((pathArea L p.1) ^ (u+v) * circleEnhancement L variance p.1))) =
      (ENNReal.ofReal (bridgeZ L variance (u+v)))⁻¹ •
        ((bridgeLaw L variance 0).prod uniformRotation).withDensity
          (fun p => ENNReal.ofReal (circleEnhancement L variance p.1)) := by
  let S := u+v
  let Z := bridgeZ L variance S
  have hZ : 0 < Z := bridgeZ_positive hL variance S
  let g : Profile → ℝ≥0∞ := fun η => ENNReal.ofReal ((pathArea L η)^(-S) / Z)
  let a : Profile × UnitCircle → ℝ≥0∞ :=
    fun p => ENNReal.ofReal ((pathArea L p.1)^S * circleEnhancement L variance p.1)
  let f : Profile × UnitCircle → ℝ≥0∞ :=
    fun p => ENNReal.ofReal (circleEnhancement L variance p.1)
  have hg : Measurable g :=
    ((continuous_pathArea_rpow hL (-S)).div_const Z).measurable.ennreal_ofReal
  have hgProj : Measurable (fun p : Profile × UnitCircle => g p.1) := hg.comp measurable_fst
  have haCont : Continuous (fun η => (pathArea L η)^S * circleEnhancement L variance η) :=
    (continuous_pathArea_rpow hL S).mul (continuous_circleEnhancement hL variance)
  have ha : Measurable a := haCont.measurable.ennreal_ofReal.comp measurable_fst
  have hf : Measurable f :=
    (continuous_circleEnhancement hL variance).measurable.ennreal_ofReal.comp measurable_fst
  change (((bridgeLaw L variance 0).withDensity g).prod uniformRotation).withDensity a =
    (ENNReal.ofReal Z)⁻¹ • ((bridgeLaw L variance 0).prod uniformRotation).withDensity f
  rw [prod_withDensity_left hg, ← withDensity_mul _ hgProj ha,
    ← withDensity_smul _ hf]
  congr 1
  funext p
  have hA := pathArea_positive hL p.1
  have hpower : 0 < (pathArea L p.1)^S := Real.rpow_pos_of_pos hA _
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, g, a, f]
  rw [← ENNReal.ofReal_inv_of_pos hZ,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le),
    ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hA.le _) hZ.le),
    Real.rpow_neg hA.le]
  congr 1
  field_simp

set_option maxHeartbeats 900000 in
theorem gapCircleConstruction_eq_unquotiented {L variance : ℝ} (hL : 0 < L)
    (hvariance : 0 < variance) (u v : ℝ) :
    gapCircleConstruction L variance u v = unquotientedSchwarzian (circleVariance variance L) := by
  let sig := circleVariance variance L
  let Z := bridgeZ L variance (u+v)
  have hZ : 0 < Z := bridgeZ_positive hL variance (u+v)
  have hSqrt : 0 < Real.sqrt (2 * Real.pi * sig) :=
    Real.sqrt_pos.2 (mul_pos (mul_pos two_pos Real.pi_pos) (mul_pos hvariance hL))
  have hScalar : ENNReal.ofReal (Z / Real.sqrt (2 * Real.pi * sig)) * (ENNReal.ofReal Z)⁻¹ =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi * sig))⁻¹) := by
    rw [← ENNReal.ofReal_inv_of_pos hZ,
      ← ENNReal.ofReal_mul (div_nonneg hZ.le hSqrt.le)]
    congr 1
    field_simp
  have hDensity : ((bridgeLaw L variance 0).prod uniformRotation).withDensity
      (fun p => ENNReal.ofReal (circleEnhancement L variance p.1)) =
      ((bridgeLaw 1 sig 0).prod uniformRotation).withDensity
        (fun p => ENNReal.ofReal (Real.exp (thermalCoefficient sig * circleEnergy (circleClock p)))) := by
    rw [← bridgeLaw_circleVariance L variance 0]
    apply withDensity_congr_ae
    have hFst : MeasurePreserving Prod.fst
        ((bridgeLaw L variance 0).prod uniformRotation) (bridgeLaw L variance 0) :=
      measurePreserving_fst
    filter_upwards [hFst.quasiMeasurePreserving.tendsto_ae (bridgeLaw_endpoints L variance 0)]
      with p hp
    have hEnergy := (circleClock_identities hL p.1 hp.1 hp.2 p.2).2.2
    simp only [hEnergy, circleEnhancement, sig,
      circleThermalScaling hL hvariance (pathArea L p.1) (quadraticArea L p.1)]
  unfold gapCircleConstruction unquotientedSchwarzian
  rw [gapCircle_density hL, Measure.map_smul _ continuous_circleClock.measurable.aemeasurable,
    smul_smul, hScalar, hDensity]

theorem tiltedCircleConstruction_zero_endpoint_power {L variance u v : ℝ}
    (hL : 0 < L) (hvariance : 0 < variance) (hS : u + v = 0) :
    conditionedGapBridge L variance u v = bridgeLaw L variance 0 ∧
    tiltedCircleConstruction L variance u v = unquotientedSchwarzian (circleVariance variance L) := by
  have hBridge : conditionedGapBridge L variance u v = bridgeLaw L variance 0 := by
    unfold conditionedGapBridge
    rw [hS]
    unfold endpointConditionedLaw
    simp only [neg_zero, Real.rpow_zero, integral_const, probReal_univ, one_smul, div_one,
      ENNReal.ofReal_one]
    exact withDensity_one
  have hConstruction : tiltedCircleConstruction L variance u v =
      gapCircleConstruction L variance u v := by
    unfold tiltedCircleConstruction gapCircleConstruction
    simp only [hS, Real.rpow_zero, one_mul]
  exact ⟨hBridge, hConstruction.trans (gapCircleConstruction_eq_unquotiented hL hvariance u v)⟩

private theorem radialHaarIntegral (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    (∫⁻ t in Icc 0 r, ENNReal.ofReal (4 * t / (1-t^2)^2)) =
      ENNReal.ofReal (2*r^2 / (1-r^2)) := by
  let f : ℝ → ℝ := fun t => 4 * t / (1-t^2)^2
  let F : ℝ → ℝ := fun t => 2 * t^2 / (1-t^2)
  have hDen (t : ℝ) (ht : t ∈ Icc 0 r) : 1 - t^2 ≠ 0 := by
    have ht₁ := ht.2.trans_lt hr₁
    nlinarith [ht.1, mul_pos (sub_pos.mpr ht₁) (show 0 < 1 + t by linarith [ht.1])]
  have hF (t : ℝ) (ht : t ∈ Icc 0 r) : HasDerivAt F (f t) t := by
    have hx := hasDerivAt_pow 2 t
    have hy := (hasDerivAt_const t (1 : ℝ)).sub hx
    convert (hx.const_mul 2).div hy (hDen t ht) using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_sub, Pi.sub_apply, f]
    field_simp
    ring
  have hCont : ContinuousOn f (Icc 0 r) := by
    have hNum : Continuous (fun t : ℝ => 4 * t) := by fun_prop
    have hD : Continuous (fun t : ℝ => (1-t^2)^2) := by fun_prop
    exact hNum.continuousOn.div hD.continuousOn (fun t ht => pow_ne_zero _ (hDen t ht))
  have hInt : IntervalIntegrable f volume 0 r := hCont.intervalIntegrable_of_Icc hr₀
  have hNonneg : 0 ≤ᵐ[volume.restrict (Icc 0 r)] f := by
    change ∀ᵐ t ∂volume.restrict (Icc 0 r), 0 ≤ f t
    rw [ae_restrict_iff' measurableSet_Icc]
    exact ae_of_all _ fun t ht => div_nonneg (mul_nonneg (by norm_num) ht.1) (sq_nonneg _)
  change (∫⁻ t in Icc 0 r, ENNReal.ofReal (f t)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal (hCont.integrableOn_Icc) hNonneg,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr₀,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hF t (uIcc_of_le hr₀ ▸ ht)) hInt]
  simp [F]

set_option maxHeartbeats 900000 in
theorem projectiveHaar_subdisk (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    projectiveHaar {g | ‖g.1.val‖ ≤ r} = ENNReal.ofReal (2*r^2 / (1-r^2)) := by
  let R := Ico (0 : ℝ) 1
  let d : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (4 * t / (1-t^2)^2)
  let ρLaw : Measure R := (volume.comap Subtype.val).withDensity (fun t => d t.val)
  let ray : R × UnitCircle × UnitCircle → ℂ := fun p =>
    (p.1.val : ℂ) * (p.2.1.toCircle : ℂ)
  have hNorm (p : R × UnitCircle × UnitCircle) : ‖ray p‖ = p.1.val := by
    simp only [ray, norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe, mul_one]
    exact abs_of_nonneg p.1.property.1
  let P : R × UnitCircle × UnitCircle → ProjectiveGroup := fun p =>
    (⟨ray p, by rw [hNorm]; exact p.1.property.2⟩, p.2.2)
  have hRay : Continuous ray := by
    dsimp only [ray]
    exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
        (continuous_fst.comp continuous_snd)))
  have hP : Continuous P := (hRay.subtype_mk _).prodMk (continuous_snd.comp continuous_snd)
  let E : Set ProjectiveGroup := {g | ‖g.1.val‖ ≤ r}
  let A : Set R := {t | t.val ≤ r}
  have hE : MeasurableSet E :=
    measurableSet_le (measurable_subtype_coe.comp measurable_fst).norm measurable_const
  have hA : MeasurableSet A := measurableSet_le measurable_subtype_coe measurable_const
  have hPre : P ⁻¹' E = A ×ˢ univ := by
    ext p
    simp only [E, mem_preimage, mem_ofPred_eq, P, hNorm, A, mem_prod, mem_univ, and_true]
  have hImage : Subtype.val '' A = Icc 0 r := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t.property.1, ht⟩
    · intro hx
      exact ⟨⟨x, hx.1, hx.2.trans_lt hr₁⟩, hx.2, rfl⟩
  change ((ρLaw.prod (uniformRotation.prod uniformRotation)).map P) E = _
  rw [Measure.map_apply hP.measurable hE, hPre, Measure.prod_prod, measure_univ, mul_one]
  change ((volume.comap Subtype.val).withDensity (fun t : R => d t.val)) A = _
  rw [withDensity_apply _ hA, setLIntegral_subtype measurableSet_Ico, hImage]
  exact radialHaarIntegral r hr₀ hr₁

theorem projectiveHaar_sigmaFinite : SigmaFinite projectiveHaar := by
  let r (n : ℕ) : ℝ := 1 - 1 / (n+1)
  have h₀ (n : ℕ) : 0 ≤ r n := by
    unfold r
    apply sub_nonneg.mpr
    exact (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h₁ (n : ℕ) : r n < 1 := by dsimp only [r]; linarith [show 0 < 1 / (n+1 : ℝ) by positivity]
  let ball (n : ℕ) : Set ProjectiveGroup := {g | ‖g.1.val‖ ≤ r n}
  refine Measure.sigmaFinite_of_countable (countable_range ball) ?_ ?_
  · rintro s ⟨n, rfl⟩
    change projectiveHaar {g | ‖g.1.val‖ ≤ r n} < ∞
    rw [projectiveHaar_subdisk (r n) (h₀ n) (h₁ n)]
    exact ENNReal.ofReal_lt_top
  · apply eq_univ_of_forall
    intro g
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr g.1.property)
    exact mem_sUnion.mpr ⟨ball n, mem_range_self n, show ‖g.1.val‖ ≤ r n from by
      dsimp only [r]; linarith⟩

end KPZJT.Geometry
