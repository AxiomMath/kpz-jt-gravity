import KPZJT.Claims.Geometry
import Mathlib.Tactic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import KPZJT.Proofs.Wiener

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace KPZJT.Geometry

private theorem unitPrimitive_smul (c : ℝ) (f : Profile) (t : unitInterval) :
    unitPrimitive (c • f) t = c * unitPrimitive f t := by
  change (∫ s in (0 : ℝ)..(t : ℝ), c * f (clampUnit s)) =
    c * ∫ s in (0 : ℝ)..(t : ℝ), f (clampUnit s)
  exact intervalIntegral.integral_const_mul c _

private theorem continuous_unitPrimitive_at_one :
    Continuous (fun f : Profile => unitPrimitive f 1) := by
  let I : Profile →ₗ[ℝ] ℝ :=
    { toFun := fun f => unitPrimitive f 1
      map_add' := fun f g => by
        change (∫ s in (0 : ℝ)..1, f (clampUnit s) + g (clampUnit s)) = _
        have hf : Continuous (fun s => f (clampUnit s)) := f.continuous.comp continuous_projIcc
        have hg : Continuous (fun s => g (clampUnit s)) := g.continuous.comp continuous_projIcc
        exact intervalIntegral.integral_add (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)
      map_smul' := fun c f => unitPrimitive_smul c f 1 }
  have hI : ∀ f : Profile, ‖I f‖ ≤ 1 * ‖f‖ := by
    intro f
    change ‖∫ s in (0 : ℝ)..1, f (clampUnit s)‖ ≤ 1 * ‖f‖
    simpa using (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun s _ => f.norm_coe_le_norm (clampUnit s)) :
        ‖∫ s in (0 : ℝ)..1, f (clampUnit s)‖ ≤ ‖f‖ * |1 - 0|)
  exact (I.mkContinuous 1 hI).continuous

private theorem continuous_exponentialVelocity : Continuous exponentialVelocity := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Profile × unitInterval => Real.exp (p.1 p.2))
  fun_prop

theorem continuous_intervalClock : Continuous intervalClock := by
  apply Continuous.subtype_mk
  change Continuous (fun η : Profile => (unitPrimitive (exponentialVelocity η) 1)⁻¹ •
    exponentialVelocity η)
  exact ((continuous_unitPrimitive_at_one.comp continuous_exponentialVelocity).inv₀
    (fun η => (exponentialUnitArea_pos η).ne')).smul continuous_exponentialVelocity

private theorem continuous_inverseIntervalClock : Continuous inverseIntervalClock := by
  let logDerivative (φ : IntervalDiffeomorphism) : Profile :=
    ⟨fun t => Real.log (φ.val t), by
      apply continuous_iff_continuousAt.mpr
      intro t
      exact (Real.continuousAt_log (φ.property.1 t).ne').comp φ.val.continuous.continuousAt⟩
  have hlog : Continuous logDerivative := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : IntervalDiffeomorphism × unitInterval => Real.log (p.1.val p.2))
    have hEval : Continuous (fun p : IntervalDiffeomorphism × unitInterval => p.1.val p.2) :=
      continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    exact continuous_iff_continuousAt.mpr fun p =>
      (Real.continuousAt_log (p.1.property.1 p.2).ne').comp
        (f := fun q : IntervalDiffeomorphism × unitInterval => q.1.val q.2) hEval.continuousAt
  have hAnchor : Continuous anchor := by
    apply Continuous.subtype_mk
    exact continuous_id.sub (ContinuousMap.continuous_const'.comp
      (continuous_eval_const (0 : unitInterval)))
  exact hAnchor.comp hlog

private theorem inverseIntervalClock_intervalClock (η : AnchoredProfile) :
    inverseIntervalClock (intervalClock η.val) = η := by
  apply Subtype.ext
  ext t
  let q := unitPrimitive (exponentialVelocity η.val) 1
  have hq : 0 < q := exponentialUnitArea_pos η.val
  change Real.log (q⁻¹ * Real.exp (η.val t)) - Real.log (q⁻¹ * Real.exp (η.val 0)) = η.val t
  rw [Real.log_mul (inv_ne_zero hq.ne') (Real.exp_ne_zero _),
    Real.log_mul (inv_ne_zero hq.ne') (Real.exp_ne_zero _),
    Real.log_exp, Real.log_exp, η.property]
  ring

theorem intervalClock_inverseIntervalClock (φ : IntervalDiffeomorphism) :
    intervalClock (inverseIntervalClock φ).val = φ := by
  let v := exponentialVelocity (inverseIntervalClock φ).val
  have h0 : 0 < φ.val 0 := φ.property.1 0
  have hv : v = (φ.val 0)⁻¹ • φ.val := by
    ext t
    change Real.exp (Real.log (φ.val t) - Real.log (φ.val 0)) =
      (φ.val 0)⁻¹ * φ.val t
    rw [Real.exp_sub, Real.exp_log (φ.property.1 t), Real.exp_log h0, div_eq_mul_inv, mul_comm]
  apply Subtype.ext
  change (unitPrimitive v 1)⁻¹ • v = φ.val
  rw [hv, unitPrimitive_smul, φ.property.2, mul_one, smul_smul, inv_inv,
    mul_inv_cancel₀ h0.ne', one_smul]

private def intervalClockHomeomorph : AnchoredProfile ≃ₜ IntervalDiffeomorphism where
  toFun η := intervalClock η.val
  invFun := inverseIntervalClock
  left_inv := inverseIntervalClock_intervalClock
  right_inv := intervalClock_inverseIntervalClock
  continuous_toFun := continuous_intervalClock.comp continuous_subtype_val
  continuous_invFun := continuous_inverseIntervalClock

theorem pathArea_eq_physical_unitArea (L : ℝ) (η : Profile) :
    pathArea L η = L * unitPrimitive (exponentialVelocity η) 1 := by
  rw [← areaAt_terminal_eq_pathArea]
  rfl

theorem intervalClock_value {L : ℝ} (hL : 0 < L) (η : Profile) (t : unitInterval) :
    intervalValue (intervalClock η) t = areaAt L η t / pathArea L η := by
  let q := unitPrimitive (exponentialVelocity η) 1
  have hq : 0 < q := exponentialUnitArea_pos η
  rw [pathArea_eq_physical_unitArea]
  change unitPrimitive (q⁻¹ • exponentialVelocity η) t =
    L * unitPrimitive (exponentialVelocity η) t / (L * q)
  rw [unitPrimitive_smul]
  field_simp

theorem intervalClock_derivative (L : ℝ) (η : Profile) (t : unitInterval) :
    intervalDerivative L (intervalClock η) t = Real.exp (η t) / pathArea L η := by
  rw [pathArea_eq_physical_unitArea]
  let q := unitPrimitive (exponentialVelocity η) 1
  change (q⁻¹ * Real.exp (η t)) / L = Real.exp (η t) / (L * q)
  rw [mul_comm L q, ← div_div, div_eq_mul_inv (Real.exp (η t)) q, mul_comm q⁻¹]

theorem intervalClock_energy (L : ℝ) (η : Profile) :
    intervalDerivativeEnergy L (intervalClock η) = quadraticArea L η / (pathArea L η)^2 := by
  unfold intervalDerivativeEnergy quadraticArea quadraticAreaAt
  simp only [intervalClock_derivative, div_pow]
  have hExp (s : ℝ) : (Real.exp (η (clampUnit s)))^2 =
      Real.exp (2 * η (clampUnit s)) := by
    rw [pow_two, ← Real.exp_add, two_mul]
  simp only [hExp, div_eq_mul_inv, intervalIntegral.integral_mul_const,
    show ((1 : unitInterval) : ℝ) = 1 from rfl]
  ring

theorem intervalClockIdentities (L : ℝ) (hL : 0 < L) : IntervalClockIdentities L :=
  ⟨⟨intervalClockHomeomorph, fun _ => rfl, fun _ => rfl⟩, fun η =>
    ⟨areaAt_terminal_eq_pathArea L η.val, intervalClock_value hL η.val,
      intervalClock_derivative L η.val, intervalClock_energy L η.val⟩⟩

private theorem wienerFDD_map_smul (v : ℝ≥0) (J : Finset unitInterval) (c : ℝ) :
    (wienerFDD v J).map (fun x => c • x) = wienerFDD ((c^2).toNNReal * v) J := by
  classical
  let e := MeasurableEquiv.toLp 2 (J → ℝ)
  apply e.measurableEmbedding.map_injective
  have hc₁ : Measurable (fun x : J → ℝ => c • x) := measurable_const_smul c
  have hc₂ : Measurable (fun x : EuclideanSpace ℝ J => c • x) := measurable_const_smul c
  have he : e ∘ (fun x => c • x) = (fun x => c • x) ∘ e :=
    funext fun x => WithLp.toLp_smul 2 c x
  rw [Measure.map_map e.measurable hc₁, he, ← Measure.map_map hc₂ e.measurable]
  change ((wienerFDD v J).map (WithLp.toLp 2)).map (fun x => c • x) =
    (wienerFDD ((c^2).toNNReal * v) J).map (WithLp.toLp 2)
  apply Measure.ext_of_charFun
  funext ξ
  rw [charFun_map_smul, charFun_map_toLp_wienerFDD, charFun_map_toLp_wienerFDD]
  have hquad : (v : ℝ) * (∑ s : J, ∑ t : J,
      (c • ξ).ofLp s * (c • ξ).ofLp t * min (s : ℝ) (t : ℝ)) =
      (((c^2).toNNReal * v : ℝ≥0) : ℝ) * (∑ s : J, ∑ t : J,
        ξ.ofLp s * ξ.ofLp t * min (s : ℝ) (t : ℝ)) := by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul,
      Real.coe_toNNReal _ (sq_nonneg c), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hquad]

theorem wienerMeasure_map_smul (v : ℝ≥0) (c : ℝ) :
    (wienerMeasure v : Measure Profile).map (fun x => c • x) =
      (wienerMeasure ((c^2).toNNReal * v) : Measure Profile) := by
  apply eq_wienerMeasure_of_isWienerMeasure
  apply isWienerMeasure_iff.mpr
  intro J
  have hf : ContinuousMap.evalFinset J ∘ (fun x : Profile => c • x) =
      (fun x : J → ℝ => c • x) ∘ ContinuousMap.evalFinset J := by
    ext x t
    rfl
  rw [Measure.map_map (ContinuousMap.measurable_evalFinset _) (measurable_const_smul _),
    hf, ← Measure.map_map (measurable_const_smul _) (ContinuousMap.measurable_evalFinset _),
    map_evalFinset_wienerMeasure, wienerFDD_map_smul]

theorem layerLaw_map_neg_gap_of_rotation (L : ℝ)
    (hrotation : (layerLaw L).map (ContinuousLinearMap.rotation (Real.pi / 4)) = layerLaw L) :
    (layerLaw L).map (fun p => -gap p) = wienerLaw L 2 := by
  let F : Profile × Profile → Profile := fun p => (ContinuousLinearMap.rotation (Real.pi / 4) p).2
  have hW : IsProbabilityMeasure (wienerLaw L 1) :=
    (wienerMeasure (1 * L).toNNReal).property
  have hF : Measurable F := measurable_snd.comp
    (ContinuousLinearMap.rotation (Real.pi / 4)).continuous.measurable
  have hFmap : (layerLaw L).map F = wienerLaw L 1 := by
    have hproj : (layerLaw L).map Prod.snd = wienerLaw L 1 :=
      measurePreserving_snd.map_eq
    change (layerLaw L).map (Prod.snd ∘ ContinuousLinearMap.rotation (Real.pi / 4)) = _
    rw [← Measure.map_map measurable_snd (ContinuousLinearMap.rotation _).continuous.measurable,
      hrotation, hproj]
  have hTwo : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hscale : (fun p => -gap p) = (fun x => Real.sqrt 2 • x) ∘ F := by
    funext p
    simp only [F, gap, Function.comp_apply, ContinuousLinearMap.rotation_apply,
      Real.sin_pi_div_four, Real.cos_pi_div_four, smul_add, smul_smul]
    rw [show Real.sqrt 2 * -(Real.sqrt 2 / 2) = -1 by nlinarith,
      show Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 by nlinarith, neg_one_smul, one_smul]
    abel
  rw [hscale, ← Measure.map_map (measurable_const_smul _) hF, hFmap,
    wienerLaw, wienerMeasure_map_smul, hTwo, wienerLaw, one_mul, Real.toNNReal_mul (by norm_num : 0 ≤ (2 : ℝ))]

theorem layerLaw_map_neg_gap (L : ℝ) :
    (layerLaw L).map (fun p => -gap p) = wienerLaw L 2 :=
  layerLaw_map_neg_gap_of_rotation L (wiener_rotation L 1 (Real.pi / 4))

theorem continuous_pathArea (L : ℝ) : Continuous (pathArea L) := by
  rw [funext (pathArea_eq_physical_unitArea L)]
  exact continuous_const.mul (continuous_unitPrimitive_at_one.comp continuous_exponentialVelocity)

private theorem pathArea_pos {L : ℝ} (hL : 0 < L) (η : Profile) :
    0 < pathArea L η := by
  rw [pathArea_eq_physical_unitArea]
  exact mul_pos hL (exponentialUnitArea_pos η)

theorem continuous_rawGapWeight {L : ℝ} (hL : 0 < L) (u v : ℝ) :
    Continuous (rawGapWeight L u v) := by
  have hArea : Continuous (fun η => Real.log (pathArea L η)) :=
    (continuous_pathArea L).log fun η => (pathArea_pos hL η).ne'
  have hEnd : Continuous pathEnd := continuous_eval_const _
  have hEq (η : Profile) : rawGapWeight L u v η =
      Real.exp (Real.log (pathArea L η) * -(u+v)) * Real.exp (v * pathEnd η) := by
    rw [rawGapWeight, Real.rpow_def_of_pos (pathArea_pos hL η)]
  rw [funext hEq]
  exact (Real.continuous_exp.comp (hArea.mul_const _)).mul
    (Real.continuous_exp.comp (hEnd.const_mul _))

private theorem quadraticArea_eq (L : ℝ) (η : Profile) :
    quadraticArea L η = L * unitPrimitive (exponentialVelocity ((2 : ℝ) • η)) 1 := rfl

theorem continuous_quadraticArea (L : ℝ) : Continuous (quadraticArea L) := by
  rw [funext (quadraticArea_eq L)]
  have hScale : Continuous (fun η : Profile => (2 : ℝ) • η) := by fun_prop
  exact continuous_const.mul (continuous_unitPrimitive_at_one.comp
    (continuous_exponentialVelocity.comp hScale))

private theorem continuous_suppressiveFactor {L : ℝ} (hL : 0 < L) (variance : ℝ) :
    Continuous (suppressiveFactor L variance) := by
  unfold suppressiveFactor
  exact Real.continuous_exp.comp (((continuous_quadraticArea L).const_mul _).div
    ((continuous_pathArea L).pow 2) (fun η => pow_ne_zero _ (pathArea_pos hL η).ne'))

theorem log_unitArea_abs_le (η : Profile) :
    |Real.log (unitPrimitive (exponentialVelocity η) 1)| ≤ ‖η‖ := by
  let q := unitPrimitive (exponentialVelocity η) 1
  have hq : 0 < q := exponentialUnitArea_pos η
  have hEval : Continuous (fun s : ℝ => Real.exp (η (clampUnit s))) :=
    Real.continuous_exp.comp (η.continuous.comp continuous_projIcc)
  have hInt : IntervalIntegrable (fun s => Real.exp (η (clampUnit s))) volume 0 1 :=
    hEval.intervalIntegrable 0 1
  have hLow : Real.exp (-‖η‖) ≤ q := by
    change Real.exp (-‖η‖) ≤ ∫ s in (0 : ℝ)..1, Real.exp (η (clampUnit s))
    simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using
      intervalIntegral.integral_mono_on zero_le_one
        (continuous_const.intervalIntegrable 0 1) hInt
        (fun s _ => Real.exp_le_exp.mpr (η.neg_norm_le_apply (clampUnit s)))
  have hHigh : q ≤ Real.exp ‖η‖ := by
    change (∫ s in (0 : ℝ)..1, Real.exp (η (clampUnit s))) ≤ Real.exp ‖η‖
    simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using
      intervalIntegral.integral_mono_on zero_le_one hInt
        (continuous_const.intervalIntegrable 0 1)
        (fun s _ => Real.exp_le_exp.mpr (η.apply_le_norm (clampUnit s)))
  exact abs_le.mpr ⟨(Real.le_log_iff_exp_le hq).mpr hLow, (Real.log_le_iff_le_exp hq).mpr hHigh⟩

theorem rawGapWeight_bound {L : ℝ} (hL : 0 < L) (u v : ℝ) (η : Profile) :
    rawGapWeight L u v η ≤ L ^ (-(u + v)) * Real.exp ((|u + v| + |v|) * ‖η‖) := by
  rw [rawGapWeight, pathArea_eq_physical_unitArea,
    Real.mul_rpow hL.le (exponentialUnitArea_pos η).le, mul_assoc,
    Real.rpow_def_of_pos (exponentialUnitArea_pos η), ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hL.le _)
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ |Real.log (unitPrimitive (exponentialVelocity η) 1) * -(u+v)| + |v * pathEnd η| :=
      add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ (|u+v| + |v|) * ‖η‖ := by
      rw [abs_mul, abs_mul, abs_neg, add_mul, mul_comm |u + v|]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (log_unitArea_abs_le η) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (η.norm_coe_le_norm 1) (abs_nonneg _))

private theorem rawGapWeight_pos {L : ℝ} (hL : 0 < L) (u v : ℝ) (η : Profile) :
    0 < rawGapWeight L u v η :=
  mul_pos (Real.rpow_pos_of_pos (pathArea_pos hL η) _) (Real.exp_pos _)

theorem integrable_rawGapWeight_of_exp_norm {L : ℝ} (hL : 0 < L) (u v : ℝ)
    {P : Measure Profile} (hP : ∀ c : ℝ, Integrable (fun η : Profile => Real.exp (c * ‖η‖)) P) :
    Integrable (rawGapWeight L u v) P := by
  refine ((hP (|u + v| + |v|)).const_mul (L ^ (-(u+v)))).mono'
    (continuous_rawGapWeight hL u v).aestronglyMeasurable ?_
  exact ae_of_all _ fun η => by
    rw [Real.norm_of_nonneg (rawGapWeight_pos hL u v η).le]
    exact rawGapWeight_bound hL u v η

private theorem suppressiveFactor_le_one {L variance : ℝ} (hL : 0 < L)
    (hvariance : 0 < variance) (η : Profile) : suppressiveFactor L variance η ≤ 1 := by
  have hQuad : 0 ≤ quadraticArea L η := by
    rw [quadraticArea_eq]
    exact mul_nonneg hL.le (exponentialUnitArea_pos _).le
  rw [suppressiveFactor, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by unfold thermalCoefficient; positivity))
      hQuad) (sq_nonneg _)

private theorem suppressiveGapWeight_pos {L : ℝ} (hL : 0 < L) (variance u v : ℝ)
    (η : Profile) : 0 < suppressiveGapWeight L variance u v η :=
  mul_pos (rawGapWeight_pos hL u v η) (Real.exp_pos _)

private theorem integrable_suppressiveGapWeight {L variance : ℝ} (hL : 0 < L)
    (hvariance : 0 < variance) (u v : ℝ) :
    Integrable (suppressiveGapWeight L variance u v) (wienerLaw L variance) := by
  have hc : Continuous (suppressiveGapWeight L variance u v) :=
    (continuous_rawGapWeight hL u v).mul (continuous_suppressiveFactor hL variance)
  refine (integrable_rawGapWeight_of_exp_norm hL u v (wiener_exp_norm L variance)).mono'
    hc.aestronglyMeasurable ?_
  exact ae_of_all _ fun η => by
    rw [Real.norm_of_nonneg (suppressiveGapWeight_pos hL variance u v η).le]
    exact mul_le_of_le_one_right (rawGapWeight_pos hL u v η).le
      (suppressiveFactor_le_one hL hvariance η)

theorem integral_pos_of_pos_weight {X : Type*} [MeasurableSpace X] {P : Measure X}
    [IsProbabilityMeasure P] {f : X → ℝ} (hf : Integrable f P) (hPos : ∀ x, 0 < f x) :
    0 < ∫ x, f x ∂P := by
  have hSupport : Function.support f = univ := by
    ext x
    simp [Function.mem_support, (hPos x).ne']
  rw [integral_pos_iff_support_of_nonneg (fun x => (hPos x).le) hf, hSupport, measure_univ]
  exact zero_lt_one

theorem normalizedWeight_probability {X : Type*} [MeasurableSpace X] {P : Measure X}
    {f : X → ℝ} (hf : Integrable f P) (hNonneg : ∀ x, 0 ≤ f x)
    (hZ : 0 < ∫ x, f x ∂P) :
    IsProbabilityMeasure (P.withDensity (fun x => ENNReal.ofReal (f x / ∫ y, f y ∂P))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hf.div_const _)
      (ae_of_all _ fun x => div_nonneg (hNonneg x) hZ.le),
    integral_div, div_self hZ.ne', ENNReal.ofReal_one]

theorem map_withDensity_of_ae_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} {clock : X → Y} {f : X → ℝ≥0∞} {g : Y → ℝ≥0∞}
    (hclock : Measurable clock) (hg : Measurable g)
    (heq : f =ᵐ[P] fun x => g (clock x)) :
    (P.withDensity f).map clock = (P.map clock).withDensity g := by
  ext E hE
  rw [Measure.map_apply hclock hE, withDensity_apply _ (hclock hE), withDensity_apply _ hE,
    setLIntegral_map hE hg hclock]
  exact setLIntegral_congr_fun_ae (hclock hE) (heq.mono fun _ h _ => h)

private theorem rawGapLaw_eq_map_tiltedLayer {L : ℝ} (hL : 0 < L) (u v : ℝ) :
    rawGapLaw L 2 u v = (tiltedLayerLaw L u v).map (fun p => -gap p) := by
  have hMap : Measurable (fun p => -gap p) := by
    unfold gap
    fun_prop
  have hWeight (p : Profile × Profile) : layerWeight L u v p = rawGapWeight L u v (-gap p) := by
    simp [layerWeight, rawGapWeight, pathEnd]
  have hContinuous := continuous_rawGapWeight hL u v
  have hZ : rawZ L 2 u v = brownianZ L u v := by
    rw [rawZ, ← layerLaw_map_neg_gap, integral_map hMap.aemeasurable hContinuous.aestronglyMeasurable,
      brownianZ]
    exact integral_congr_ae (ae_of_all _ fun p => (hWeight p).symm)
  unfold rawGapLaw tiltedLayerLaw
  rw [hZ, ← layerLaw_map_neg_gap]
  symm
  apply map_withDensity_of_ae_eq hMap ((hContinuous.div_const _).measurable.ennreal_ofReal)
  exact ae_of_all _ fun p => by simp only [hWeight]

private theorem intervalEndpointWeight_intervalClock {L : ℝ} (hL : 0 < L) (u v : ℝ)
    (η : Profile) (hη : η 0 = 0) :
    intervalEndpointWeight L u v (intervalClock η) = rawGapWeight L u v η := by
  have hArea := pathArea_pos hL η
  simp only [intervalEndpointWeight, intervalClock_derivative, rawGapWeight, pathEnd,
    Real.rpow_def_of_pos (div_pos (Real.exp_pos _) hArea), Real.rpow_def_of_pos hArea,
    Real.log_div (Real.exp_ne_zero _) hArea.ne', Real.log_exp, hη, ← Real.exp_add]
  congr 1
  ring

local instance intervalDiffeomorphismBorel : BorelSpace IntervalDiffeomorphism :=
  inferInstanceAs (BorelSpace {d : Profile // (∀ t, 0 < d t) ∧ unitPrimitive d 1 = 1})

private theorem continuous_intervalEndpointWeight {L : ℝ} (hL : 0 < L) (u v : ℝ) :
    Continuous (intervalEndpointWeight L u v) := by
  have hc (t : unitInterval) : Continuous (fun φ : IntervalDiffeomorphism => intervalDerivative L φ t) :=
    ((continuous_eval_const t).comp continuous_subtype_val).div_const L
  have hp (t : unitInterval) (φ : IntervalDiffeomorphism) : 0 < intervalDerivative L φ t :=
    div_pos (φ.property.1 t) hL
  have hEq (φ : IntervalDiffeomorphism) : intervalEndpointWeight L u v φ =
      Real.exp (Real.log (intervalDerivative L φ 0) * u) *
        Real.exp (Real.log (intervalDerivative L φ 1) * v) := by
    rw [intervalEndpointWeight, Real.rpow_def_of_pos (hp 0 φ), Real.rpow_def_of_pos (hp 1 φ)]
  rw [funext hEq]
  exact (Real.continuous_exp.comp (((hc 0).log (fun φ => (hp 0 φ).ne')).mul_const u)).mul
    (Real.continuous_exp.comp (((hc 1).log (fun φ => (hp 1 φ).ne')).mul_const v))

private theorem continuous_intervalDerivativeEnergy (L : ℝ) :
    Continuous (intervalDerivativeEnergy L) := by
  have hEnergy (φ : IntervalDiffeomorphism) :
      intervalDerivativeEnergy L φ = L * unitPrimitive (((L⁻¹ : ℝ) • φ.val) ^ 2) 1 := by
    unfold intervalDerivativeEnergy unitPrimitive
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    change (φ.val (clampUnit s) / L)^2 = (L⁻¹ * φ.val (clampUnit s))^2
    rw [div_eq_mul_inv, mul_comm]
  rw [funext hEnergy]
  have hScale : Continuous (fun φ : IntervalDiffeomorphism => ((L⁻¹ : ℝ) • φ.val) ^ 2) :=
    (Continuous.const_smul (c := (L⁻¹ : ℝ)) continuous_subtype_val).pow 2
  exact continuous_const.mul (continuous_unitPrimitive_at_one.comp hScale)

theorem rawIntervalTransport {L variance : ℝ} (hL : 0 < L) (u v : ℝ) :
    RawIntervalTransport L variance u v := by
  have hInt := integrable_rawGapWeight_of_exp_norm hL u v (wiener_exp_norm L variance)
  have hPos : 0 < rawZ L variance u v :=
    integral_pos_of_pos_weight hInt (rawGapWeight_pos hL u v)
  refine ⟨hInt, hPos, normalizedWeight_probability hInt
    (fun η => (rawGapWeight_pos hL u v η).le) hPos, ?_, ?_⟩
  · unfold rawIntervalLaw rawGapLaw intervalMS
    apply map_withDensity_of_ae_eq continuous_intervalClock.measurable
      (((continuous_intervalEndpointWeight hL u v).div_const _).measurable.ennreal_ofReal)
    filter_upwards [ae_eval_zero_wienerMeasure (variance * L).toNNReal] with η hη
    rw [intervalEndpointWeight_intervalClock hL u v η hη]
  · rintro rfl
    exact rawGapLaw_eq_map_tiltedLayer hL u v

theorem suppressiveIntervalTransport {L variance : ℝ} (hL : 0 < L) (hvariance : 0 < variance)
    (u v : ℝ) : SuppressiveIntervalTransport L variance u v := by
  have hInt := integrable_suppressiveGapWeight hL hvariance u v
  have hPos : 0 < suppressiveZ L variance u v :=
    integral_pos_of_pos_weight hInt (suppressiveGapWeight_pos hL variance u v)
  refine ⟨hInt, hPos, normalizedWeight_probability hInt
    (fun η => (suppressiveGapWeight_pos hL variance u v η).le) hPos, ?_⟩
  have hc : Continuous (intervalSuppressiveWeight L variance u v) :=
    (continuous_intervalEndpointWeight hL u v).mul
      (Real.continuous_exp.comp ((continuous_intervalDerivativeEnergy L).const_mul _))
  unfold suppressiveIntervalLaw suppressiveGapLaw intervalMS
  apply map_withDensity_of_ae_eq continuous_intervalClock.measurable
    ((hc.div_const _).measurable.ennreal_ofReal)
  filter_upwards [ae_eval_zero_wienerMeasure (variance * L).toNNReal] with η hη
  simp only [intervalSuppressiveWeight, suppressiveGapWeight, suppressiveFactor,
    intervalEndpointWeight_intervalClock hL u v η hη, intervalClock_energy]
  ring_nf

theorem intervalTransport {L variance : ℝ} (hL : 0 < L) (hvariance : 0 < variance)
    (u v : ℝ) : IntervalTransport L variance u v :=
  ⟨intervalClockIdentities L hL, rawIntervalTransport hL u v, suppressiveIntervalTransport hL hvariance u v⟩

theorem cuttingProduct_assoc (p q r : AugmentedState) :
    cuttingProduct (cuttingProduct p q) r = cuttingProduct p (cuttingProduct q r) := by
  simp only [cuttingProduct, mul_add, Real.exp_add, ← add_assoc, ← mul_assoc]

theorem cuttingLaw_zero (variance : ℝ) :
    cuttingLaw variance 0 = Measure.dirac ((0,0,0) : AugmentedState) := by
  rw [cuttingLaw, wienerLaw, mul_zero, Real.toNNReal_zero, coe_wienerMeasure_zero,
    Measure.map_dirac]
  simp [cuttingState, areaAt, quadraticAreaAt]

theorem cuttingState_terminal {L : ℝ} (hL : 0 < L) (η : Profile) :
    cuttingState L L η = (pathEnd η, pathArea L η, quadraticArea L η) := by
  have hClamp : clampUnit 1 = 1 := by
    change Set.projIcc 0 1 zero_le_one 1 = 1
    exact Set.projIcc_of_mem zero_le_one (by exact ⟨zero_le_one, le_rfl⟩)
  rw [cuttingState, div_self hL.ne', hClamp, areaAt_terminal_eq_pathArea]
  rfl

theorem suppressiveGapLaw_terminal_tilt {L : ℝ} (hL : 0 < L) (variance u v : ℝ) :
    suppressiveGapLaw L variance u v = (wienerLaw L variance).withDensity
      (fun η => ENNReal.ofReal (cuttingTerminalWeight variance u v (cuttingState L L η) /
        suppressiveZ L variance u v)) := by
  unfold suppressiveGapLaw
  congr 1
  funext η
  rw [cuttingState_terminal hL, cuttingTerminalWeight, suppressiveGapWeight, rawGapWeight,
    suppressiveFactor, mul_assoc, ← Real.exp_add]
  ring_nf

theorem intervalLength_intervalClock (L : ℝ) (η : Profile) (hη : η 0 = 0) :
    intervalLength L (intervalClock η) = lengthValue L η := by
  rw [intervalLength, intervalClock_derivative, lengthValue_eq_pi_pathArea, hη, Real.exp_zero]
  simp [div_eq_mul_inv]

end KPZJT.Geometry
