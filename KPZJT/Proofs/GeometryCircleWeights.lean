import KPZJT.Proofs.GeometryCircleDisintegration

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal

namespace KPZJT.Geometry

private theorem measurable_circleClock : Measurable circleClock :=
  (continuous_snd.prodMk (continuous_pinProfile.comp continuous_fst)).measurable

private theorem map_withDensity_pullback {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (m : Measure X) {f : X → Y} (hf : Measurable f) {w : Y → ℝ≥0∞} (hw : Measurable w) :
    (m.withDensity (fun x => w (f x))).map f = (m.map f).withDensity w := by
  refine Measure.ext_of_lintegral _ (fun g hg => ?_)
  have h₁ : Measurable (fun x => w (f x)) := hw.comp hf
  have h₂ : Measurable (fun x => g (f x)) := hg.comp hf
  have h₃ : Measurable (fun y => w y*g y) := hw.mul hg
  rw [lintegral_map hg hf,lintegral_withDensity_eq_lintegral_mul m h₁ h₂,
    lintegral_withDensity_eq_lintegral_mul (m.map f) hw hg]
  exact (lintegral_map h₃ hf).symm

theorem continuous_circleDerivative_at (t : unitInterval) :
    Continuous (fun φ : CircleDiffeomorphism => circleDerivative φ t) := by
  have hp : Continuous (fun φ : CircleDiffeomorphism => φ.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hClock : Continuous (fun φ : CircleDiffeomorphism => (intervalClock φ.2.val).val) :=
    continuous_subtype_val.comp (continuous_intervalClock.comp hp)
  exact ((continuous_eval_const t).comp hClock).div_const _

theorem circleDerivative_pos_at (φ : CircleDiffeomorphism) (t : unitInterval) :
    0 < circleDerivative φ t := by
  unfold circleDerivative intervalDerivative
  exact div_pos ((intervalClock φ.2.val).property.1 t) one_pos

theorem continuous_retainedEndpointPower (S : ℝ) : Continuous (retainedEndpointPower S) := by
  apply continuous_iff_continuousAt.mpr
  intro φ
  exact (Real.continuousAt_rpow_const _ S (Or.inl (circleDerivative_pos_at φ 0).ne')).comp
    (f := fun φ => circleDerivative φ 0) (continuous_circleDerivative_at 0).continuousAt

theorem retainedEndpointPower_postcompose (S : ℝ) (g : ProjectiveGroup) (φ : CircleDiffeomorphism) :
    retainedEndpointPower S (projectivePostcompose g φ) =
      (projectiveDerivative g φ.1)^S * retainedEndpointPower S φ := by
  unfold retainedEndpointPower
  rw [projectivePostcompose_derivative,circleValue_zero,
    Real.mul_rpow (projectiveDerivative_pos _ _).le (circleDerivative_pos_at _ _).le]

theorem continuous_circleEnergy : Continuous circleEnergy := by
  have hp : Continuous (fun φ : CircleDiffeomorphism => φ.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hClock : Continuous (fun φ : CircleDiffeomorphism => (intervalClock φ.2.val).val) :=
    continuous_subtype_val.comp (continuous_intervalClock.comp hp)
  have h₁ : Continuous (fun φ : CircleDiffeomorphism =>
      unitPrimitive ((intervalClock φ.2.val).val ^ 2) 1) :=
    (continuous_eval_const 1).comp (continuous_unitPrimitive.comp (hClock.pow 2))
  convert h₁ using 1
  funext φ
  change (1 : ℝ) * ∫ t in (0 : ℝ)..1, ((intervalClock φ.2.val).val (clampUnit t) / 1)^2 = _
  simp
  rfl

theorem bridgeLaw_one_prob (sig : ℝ) : IsProbabilityMeasure (bridgeLaw 1 sig 0) := by
  have h : Continuous (bridgeChart 0) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : Profile × unitInterval => p.1 p.2-p.2.val*p.1 1+p.2.val*0)
    fun_prop
  exact (Measure.isProbabilityMeasure_map_iff h.measurable.aemeasurable).2 (wienerLaw_prob 1 sig)

private theorem uniformRotation_isProbabilityMeasure : IsProbabilityMeasure uniformRotation := by
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  exact inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private def circleReference (sig : ℝ) : Measure CircleDiffeomorphism :=
  ((bridgeLaw 1 sig 0).prod uniformRotation).map circleClock

private theorem circleReference_prob (sig : ℝ) : IsProbabilityMeasure (circleReference sig) := by
  letI := bridgeLaw_one_prob sig
  letI := uniformRotation_isProbabilityMeasure
  exact (Measure.isProbabilityMeasure_map_iff measurable_circleClock.aemeasurable).2 inferInstance

private def circleDensity (sig : ℝ) (φ : CircleDiffeomorphism) : ℝ :=
  (Real.sqrt (2*Real.pi*sig))⁻¹ * Real.exp (thermalCoefficient sig * circleEnergy φ)

private theorem continuous_circleDensity (sig : ℝ) : Continuous (circleDensity sig) :=
  continuous_const.mul (Real.continuous_exp.comp (continuous_circleEnergy.const_mul _))

private theorem circleDensity_pos {sig : ℝ} (hs : 0 < sig) (φ : CircleDiffeomorphism) :
    0 < circleDensity sig φ :=
  mul_pos (inv_pos.mpr (Real.sqrt_pos.2 (by positivity))) (Real.exp_pos _)

theorem unquotientedSchwarzian_eq_withDensity (sig : ℝ) :
    unquotientedSchwarzian sig =
      (circleReference sig).withDensity (fun φ => ENNReal.ofReal (circleDensity sig φ)) := by
  let W := fun φ : CircleDiffeomorphism => ENNReal.ofReal
    (Real.exp (thermalCoefficient sig * circleEnergy φ))
  have hW : Measurable W := (Real.continuous_exp.comp
    (continuous_circleEnergy.const_mul _)).measurable.ennreal_ofReal
  unfold unquotientedSchwarzian
  change ENNReal.ofReal ((Real.sqrt (2*Real.pi*sig))⁻¹) •
    ((((bridgeLaw 1 sig 0).prod uniformRotation).withDensity (fun p => W (circleClock p))).map circleClock) = _
  rw [map_withDensity_pullback _ measurable_circleClock hW]
  unfold circleReference
  rw [← withDensity_smul _ hW]
  congr 1
  funext φ
  change _ * W φ = _
  rw [show W φ = ENNReal.ofReal (Real.exp (thermalCoefficient sig * circleEnergy φ)) from rfl]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  rfl

theorem sigmaFinite_unquotientedSchwarzian (sig : ℝ) : SigmaFinite (unquotientedSchwarzian sig) := by
  letI := circleReference_prob sig
  rw [unquotientedSchwarzian_eq_withDensity]
  infer_instance

theorem unquotientedSchwarzian_ne_zero {sig : ℝ} (hs : 0 < sig) : unquotientedSchwarzian sig ≠ 0 := by
  letI := circleReference_prob sig
  have hm := (continuous_circleDensity sig).measurable.ennreal_ofReal
  intro hz
  have hP : 0 < ∫⁻ φ, ENNReal.ofReal (circleDensity sig φ) ∂circleReference sig := by
    rw [lintegral_pos_iff_support hm,
      show Function.support (fun φ => ENNReal.ofReal (circleDensity sig φ)) = univ from
        eq_univ_of_forall (fun φ => (ENNReal.ofReal_pos.mpr (circleDensity_pos hs φ)).ne'),measure_univ]
    exact zero_lt_one
  have h := congrArg (fun μ : Measure CircleDiffeomorphism => μ univ) hz
  rw [unquotientedSchwarzian_eq_withDensity,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  simp only [Measure.coe_zero,Pi.zero_apply] at h
  exact hP.ne' h

private theorem endpoint_power_on_clock {L : ℝ} (hL : 0 < L) (S : ℝ)
    (η : Profile) (h0 : η 0 = 0) (h1 : pathEnd η = 0) (θ : UnitCircle) :
    L^(-S) * retainedEndpointPower S (circleClock (η,θ)) = ((pathArea L η)^S)⁻¹ := by
  have hArea : 0 < pathArea L η := by
    rw [pathArea_eq_physical_unitArea]
    exact mul_pos hL (exponentialUnitArea_pos η)
  unfold retainedEndpointPower
  rw [(circleClock_identities hL η h0 h1 θ).2.1 0,h0,Real.exp_zero,mul_one,
    Real.div_rpow hL.le hArea.le,Real.rpow_neg hL.le,div_eq_mul_inv,← mul_assoc,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hL S).ne',one_mul]

set_option maxHeartbeats 900000 in
theorem tiltedCircleConstruction_eq_withDensity {L variance : ℝ} (hL : 0 < L)
    (hvar : 0 < variance) (u v : ℝ) :
    tiltedCircleConstruction L variance u v = (unquotientedSchwarzian (circleVariance variance L)).withDensity
      (fun φ => ENNReal.ofReal (L^(-(u+v)) * retainedEndpointPower (u+v) φ)) := by
  let S := u+v
  let W := fun φ => ENNReal.ofReal (L^(-S)*retainedEndpointPower S φ)
  let m := (conditionedGapBridge L variance u v).prod uniformRotation
  let a := fun p : Profile × UnitCircle =>
    ENNReal.ofReal ((pathArea L p.1)^S * circleEnhancement L variance p.1)
  let b := fun p : Profile × UnitCircle => ENNReal.ofReal (circleEnhancement L variance p.1)
  have hw : Measurable W := ((continuous_retainedEndpointPower S).const_mul _).measurable.ennreal_ofReal
  have ha : Measurable a := by
    have hPos (η : Profile) : (pathArea L η) ≠ 0 := by
      rw [pathArea_eq_physical_unitArea]
      exact (mul_pos hL (exponentialUnitArea_pos η)).ne'
    have hp : Continuous (fun η => (pathArea L η)^S) := by
      apply continuous_iff_continuousAt.mpr
      intro η
      exact (Real.continuousAt_rpow_const _ S (Or.inl (hPos η))).comp
        (f := pathArea L) (continuous_pathArea L).continuousAt
    have he : Continuous (circleEnhancement L variance) := Real.continuous_exp.comp
      (((continuous_quadraticArea L).const_mul _).div ((continuous_pathArea L).pow 2)
        (fun η => pow_ne_zero _ (hPos η)))
    exact (hp.mul he).measurable.ennreal_ofReal.comp measurable_fst
  rw [← gapCircleConstruction_eq_unquotiented hL hvar u v]
  unfold tiltedCircleConstruction gapCircleConstruction
  change _ • (m.withDensity b).map circleClock = (_ • (m.withDensity a).map circleClock).withDensity W
  have hw' : Measurable (fun p => W (circleClock p)) := hw.comp measurable_circleClock
  rw [withDensity_smul_measure, ← map_withDensity_pullback _ measurable_circleClock hw,
    ← withDensity_mul _ ha hw']
  have hAE : ∀ᵐ p ∂m, p.1 0 = 0 ∧ pathEnd p.1 = 0 := by
    letI := uniformRotation_isProbabilityMeasure
    have hFst : MeasurePreserving Prod.fst m (conditionedGapBridge L variance u v) :=
      measurePreserving_fst
    exact hFst.quasiMeasurePreserving.tendsto_ae (endpointConditionedLaw_endpoints L variance S 0)
  suffices (m.withDensity b) = m.withDensity (a * fun p => W (circleClock p)) by rw [this]
  apply withDensity_congr_ae
  filter_upwards [hAE] with p hp
  have hArea : 0 < (pathArea L p.1)^S := by
    apply Real.rpow_pos_of_pos
    rw [pathArea_eq_physical_unitArea]
    exact mul_pos hL (exponentialUnitArea_pos _)
  simp only [a,b,W,Pi.mul_apply,endpoint_power_on_clock hL S p.1 hp.1 hp.2 p.2]
  unfold circleEnhancement
  rw [← ENNReal.ofReal_mul (mul_nonneg hArea.le (Real.exp_pos _).le)]
  congr 1
  field_simp

private theorem dilation_derivative_eq_one {c : ℝ} (hc : 0 < c) (hne : c ≠ 1) (x : UnitCircle)
    (h : projectiveDerivative (projectiveDilation c hc) x = 1) :
    (x.toCircle : ℂ).re = (c-1)/(c+1) := by
  let r := (c-1)/(c+1)
  let w : ℂ := x.toCircle
  have hr : r ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) (by positivity)
  have hw : Complex.normSq w = 1 := by
    rw [Complex.normSq_eq_norm_sq,show ‖w‖ = 1 from Circle.norm_coe _,one_pow]
  have hDen : 1-(r : ℂ)*w ≠ 0 := by
    have H := projectiveDenominator_ne_zero (projectiveDilation c hc) x
    change 1-star (r : ℂ)*w ≠ 0 at H
    rwa [show star (r : ℂ) = (r : ℂ) from Complex.conj_ofReal r] at H
  have hEq : 1-r^2 = Complex.normSq (1-(r:ℂ)*w) := by
    change (1-‖(r:ℂ)‖^2)/‖1-star (r:ℂ)*w‖^2 = 1 at h
    rw [show star (r : ℂ) = (r : ℂ) from Complex.conj_ofReal r, Complex.norm_real,
      Real.norm_eq_abs,sq_abs, (div_eq_iff (pow_ne_zero _ (norm_ne_zero_iff.mpr hDen))),
      one_mul,← Complex.normSq_eq_norm_sq] at h
    exact h
  have hCalc : Complex.normSq (1-(r:ℂ)*w) = 1-2*r*w.re+r^2*Complex.normSq w := by
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,
      Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [hCalc,hw,mul_one] at hEq
  have hFact : r*(w.re-r) = 0 := by
    linear_combination (1/2 : ℝ)*hEq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hFact).resolve_left hr)

theorem endpointPowerObstruction_of_invariant {L variance : ℝ} (hL : 0 < L)
    (hvar : 0 < variance) (u v : ℝ)
    (hInvar : ProjectivelyInvariant (unquotientedSchwarzian (circleVariance variance L))) :
    EndpointPowerObstruction L variance u v := by
  let S := u+v
  let sig := circleVariance variance L
  let μ := unquotientedSchwarzian sig
  let W := fun φ => ENNReal.ofReal (L^(-S)*retainedEndpointPower S φ)
  letI : SigmaFinite μ := sigmaFinite_unquotientedSchwarzian sig
  have hμ : μ ≠ 0 := unquotientedSchwarzian_ne_zero (mul_pos hvar hL)
  have hw : Measurable W := ((continuous_retainedEndpointPower S).const_mul _).measurable.ennreal_ofReal
  have hDensity : tiltedCircleConstruction L variance u v = μ.withDensity W :=
    tiltedCircleConstruction_eq_withDensity hL hvar u v
  refine ⟨hDensity,retainedEndpointPower_postcompose S,?_,?_⟩
  · intro hn
    have hCancel (g : ProjectiveGroup) (φ : CircleDiffeomorphism)
        (h : retainedEndpointPower S (projectivePostcompose g φ) = retainedEndpointPower S φ) :
        projectiveDerivative g φ.1 = 1 := by
      rw [retainedEndpointPower_postcompose] at h
      have hPos : 0 < retainedEndpointPower S φ :=
        Real.rpow_pos_of_pos (circleDerivative_pos_at φ 0) S
      have hEq : (projectiveDerivative g φ.1)^S = 1 :=
        (mul_left_inj' hPos.ne').mp (h.trans (one_mul _).symm)
      rw [← Real.one_rpow S] at hEq
      exact (Real.rpow_left_inj (projectiveDerivative_pos _ _).le zero_le_one hn).1 hEq
    constructor
    · let φ : CircleDiffeomorphism := (0,pinProfile 0)
      refine ⟨projectiveDilation 2 (by norm_num),φ,fun hp => ?_⟩
      have h := hCancel _ _ hp
      change projectiveDerivative (projectiveDilation 2 (by norm_num)) 0 = 1 at h
      rw [projectiveDilation_derivative_zero] at h
      norm_num at h
    · intro hTilt
      have hAE (g : ProjectiveGroup) :
          ∀ᵐ φ ∂μ, projectiveDerivative g φ.1 = 1 := by
        have hCont (k : ProjectiveGroup) : Continuous (projectivePostcompose k) :=
          continuous_projectivePostcompose.comp₂ continuous_const continuous_id
        have hLift :
            W = fun φ => W (projectivePostcompose g (projectivePostcompose (projectiveInverse g) φ)) := by
          funext φ
          rw [← projectivePostcompose_product,(projectiveProduct_inverse _).2,projectivePostcompose_identity]
        let f := fun φ => W (projectivePostcompose g φ)
        have hf : Measurable f := hw.comp (hCont g).measurable
        have hMap : (μ.withDensity W).map (projectivePostcompose (projectiveInverse g)) =
            μ.withDensity f := by
          calc
            _ = (μ.withDensity (fun φ => f (projectivePostcompose (projectiveInverse g) φ))).map
                (projectivePostcompose (projectiveInverse g)) :=
              congrArg (fun w => (μ.withDensity w).map (projectivePostcompose (projectiveInverse g))) hLift
            _ = _ := by
              rw [map_withDensity_pullback _ (hCont _).measurable hf,hInvar (projectiveInverse g)]
        rw [hDensity] at hTilt
        have he := (withDensity_eq_iff_of_sigmaFinite hf.aemeasurable hw.aemeasurable).mp
          (hMap.symm.trans (hTilt (projectiveInverse g)))
        filter_upwards [he] with φ hφ
        apply hCancel g φ
        change ENNReal.ofReal (L^(-S)*retainedEndpointPower S (projectivePostcompose g φ)) =
          ENNReal.ofReal (L^(-S)*retainedEndpointPower S φ) at hφ
        have hPos : 0 < L^(-S) := Real.rpow_pos_of_pos hL _
        apply (mul_right_inj' hPos.ne').1
        exact (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg hPos.le (Real.rpow_nonneg (circleDerivative_pos_at _ _).le _))
          (mul_nonneg hPos.le (Real.rpow_nonneg (circleDerivative_pos_at _ _).le _))).mp hφ
      have hFalse : ∀ᵐ φ ∂μ, False := by
        filter_upwards [hAE (projectiveDilation 2 (by norm_num)),
          hAE (projectiveDilation 3 (by norm_num))] with φ h₂ h₃
        have h₂' := dilation_derivative_eq_one (by norm_num : (0 : ℝ) < 2) (by norm_num) φ.1 h₂
        have h₃' := dilation_derivative_eq_one (by norm_num : (0 : ℝ) < 3) (by norm_num) φ.1 h₃
        linarith
      apply hμ
      exact Measure.measure_univ_eq_zero.mp (by simpa using ae_iff.mp hFalse)
  · exact tiltedCircleConstruction_zero_endpoint_power hL hvar

end KPZJT.Geometry
