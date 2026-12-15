import KPZJT.Proofs.GeometryCircleMeshVariation
import TauCeti.Analysis.Calculus.ContinuousMap.Local

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

namespace KPZJT.Geometry

def circleLiftProfile (θ : ℝ) (η : Profile) : Profile :=
  ContinuousMap.const _ θ + clockPrimitiveProfile η

def circleCoordinateFlow (g : ProjectiveGroup) (p : ℝ × Profile) : ℝ × Profile :=
  let l : C(ℝ,ℝ) := ⟨projectiveLogDerivative g,(contDiff_projectiveLogDerivative g).continuous⟩
  (projectiveLift g p.1,p.2 + l.comp (circleLiftProfile p.1 p.2) - ContinuousMap.const _ (l p.1))

theorem circleCoordinateFlow_apply (g : ProjectiveGroup) (p : ℝ × Profile) (t : unitInterval) :
    (circleCoordinateFlow g p).2 t =
      p.2 t + projectiveLogDerivative g (p.1+clockPrimitiveProfile p.2 t) -
        projectiveLogDerivative g p.1 := rfl

theorem circleCoordinateFlow_endpoints (g : ProjectiveGroup) (p : ℝ × Profile) :
    (circleCoordinateFlow g p).2 0 = p.2 0 ∧ (circleCoordinateFlow g p).2 1 = p.2 1 := by
  have h₀ : clockPrimitiveProfile p.2 0 = 0 := by
    change (∫ x in (0 : ℝ)..0, clockVelocityProfile p.2 (clampUnit x)) = 0
    simp
  have h₁ : clockPrimitiveProfile p.2 1 = 1 := clockVelocityProfile_area p.2
  rw [circleCoordinateFlow_apply,circleCoordinateFlow_apply,h₀,h₁,add_zero,
    projectiveLogDerivative_periodic g p.1,add_sub_cancel_right]
  simp

theorem circleCoordinateFlow_clock_data (g : ProjectiveGroup) (p : ℝ × Profile) :
    (circleLiftProfile (circleCoordinateFlow g p).1 (circleCoordinateFlow g p).2 =
      (⟨projectiveLift g, continuous_iff_continuousAt.mpr (fun x =>
        (projectiveLift_hasDerivAt g x).continuousAt)⟩ : C(ℝ,ℝ)).comp (circleLiftProfile p.1 p.2)) ∧
    (∀ t : unitInterval, clockVelocityProfile (circleCoordinateFlow g p).2 t =
      projectiveDerivative g ((circleLiftProfile p.1 p.2 t : ℝ) : UnitCircle)*clockVelocityProfile p.2 t) := by
  let φ := circleMeshLift p.2 p.1
  let H := projectiveLift g ∘ φ
  let p₀ := clockVelocityProfile p.2
  let A := unitPrimitive (exponentialVelocity p.2) 1
  let c := A*Real.exp (-(projectiveLogDerivative g p.1))
  let q : Profile := ⟨fun t => projectiveDerivative g ((circleLiftProfile p.1 p.2 t : ℝ) : UnitCircle)*p₀ t,
    ((continuous_projectiveDerivative g).comp
      ((AddCircle.continuous_mk' 1).comp (circleLiftProfile p.1 p.2).continuous)).mul p₀.continuous⟩
  have hPoint (t : unitInterval) : circleLiftProfile p.1 p.2 t = φ (t : ℝ) :=
    clockPrimitiveProfile_apply p.2 p.1 t
  have hI (t : unitInterval) : unitPrimitive q t = H (t : ℝ)-H 0 := by
    change (∫ s in (0 : ℝ)..(t : ℝ), q (clampUnit s)) = _
    have ht : 0 ≤ (t : ℝ) := t.property.1
    rw [intervalIntegral.integral_congr (g := fun s => projectiveDerivative g ((φ s : ℝ) : UnitCircle) *
      circleMeshVelocity p.2 s) (fun s hs => by
        rw [uIcc_of_le ht] at hs
        have hc : (clampUnit s : ℝ) = s :=
          congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hs.1,hs.2.trans t.property.2⟩)
        change projectiveDerivative g ((circleLiftProfile p.1 p.2 (clampUnit s) : ℝ) : UnitCircle)*
          p₀ (clampUnit s) = _
        rw [hPoint,hc]
        unfold p₀
        rw [clockVelocityProfile_apply]
        rfl)]
    have hcφ : Continuous φ := continuous_iff_continuousAt.mpr
      (fun s => (circleMeshLift_hasDerivAt p.2 p.1 s).continuousAt)
    have hContinuous : Continuous (fun s => projectiveDerivative g ((φ s : ℝ) : UnitCircle) *
        circleMeshVelocity p.2 s) :=
      ((continuous_projectiveDerivative g).comp ((AddCircle.continuous_mk' 1).comp hcφ)).mul
        (continuous_circleMeshVelocity p.2)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => (projectiveLift_hasDerivAt g (φ s)).comp s (circleMeshLift_hasDerivAt p.2 p.1 s))
      (hContinuous.intervalIntegrable _ _)
  have hQ : unitPrimitive q 1 = 1 := by
    rw [hI]
    change projectiveLift g (circleMeshLift p.2 p.1 1) -
      projectiveLift g (circleMeshLift p.2 p.1 0) = 1
    rw [circleMeshLift_one,circleMeshLift_zero]
    rw [projectiveLift_period]
    ring
  have hExp : exponentialVelocity (circleCoordinateFlow g p).2 = c • q := by
    ext t
    change Real.exp ((circleCoordinateFlow g p).2 t) = c*q t
    rw [circleCoordinateFlow_apply,Real.exp_sub,Real.exp_add]
    have hE : Real.exp (projectiveLogDerivative g (p.1+clockPrimitiveProfile p.2 t)) =
        projectiveDerivative g ((p.1+clockPrimitiveProfile p.2 t : ℝ) : UnitCircle) :=
      Real.exp_log (projectiveDerivative_pos g _)
    rw [hE]
    change _ = (A*Real.exp (-projectiveLogDerivative g p.1)) *
      (projectiveDerivative g ((p.1+clockPrimitiveProfile p.2 t : ℝ) : UnitCircle)*
        clockVelocityProfile p.2 t)
    rw [clockVelocityProfile_apply,Real.exp_neg]
    have hA : A ≠ 0 := (exponentialUnitArea_pos p.2).ne'
    unfold A at hA ⊢
    field_simp [hA,Real.exp_ne_zero]
  have hc : c ≠ 0 := (mul_pos (exponentialUnitArea_pos p.2) (Real.exp_pos _)).ne'
  have hVel : clockVelocityProfile (circleCoordinateFlow g p).2 = q := by
    unfold clockVelocityProfile
    rw [hExp]
    have h := congrArg (fun f : Profile => f 1) (unitPrimitiveCLM.map_smul c q)
    change unitPrimitive (c • q) 1 = c*unitPrimitive q 1 at h
    rw [h,hQ,mul_one,smul_smul, inv_mul_cancel₀ hc, one_smul]
  refine ⟨?_,fun t => by rw [hVel]; rfl⟩
  ext t
  change projectiveLift g p.1 + unitPrimitive (clockVelocityProfile (circleCoordinateFlow g p).2) t =
    projectiveLift g (circleLiftProfile p.1 p.2 t)
  rw [hVel,hI,hPoint]
  simp [H,φ,circleMeshLift_zero]

theorem contDiff_circleCoordinateFlow (g : ProjectiveGroup) : ContDiff ℝ 1 (circleCoordinateFlow g) := by
  have hL : ContDiff ℝ 1 (projectiveLift g) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (projectiveLift_hasDerivAt g x).differentiableAt,?_⟩
    rw [funext fun x => (projectiveLift_hasDerivAt g x).deriv]
    exact (continuous_projectiveDerivative g).comp (AddCircle.continuous_mk' 1)
  let L : C(ℝ,ℝ) := ⟨projectiveLogDerivative g,(contDiff_projectiveLogDerivative g).continuous⟩
  let d : ℝ →L[ℝ] Profile := ContinuousLinearMap.const ℝ unitInterval
  have hLift : ContDiff ℝ 1 (fun p : ℝ × Profile => circleLiftProfile p.1 p.2) :=
    (d.contDiff.comp contDiff_fst).add (contDiff_clockPrimitiveProfile.comp contDiff_snd)
  have hPost : ContDiff ℝ 1 (fun p : Profile => L.comp p) :=
    ContinuousMap.contDiff_postcomp 1 L (contDiff_projectiveLogDerivative g)
  exact (hL.comp contDiff_fst).prodMk
    ((contDiff_snd.add (hPost.comp hLift)).sub (d.contDiff.comp ((contDiff_projectiveLogDerivative g).comp contDiff_fst)))

set_option maxHeartbeats 1300000 in
/-- Differentiating the projective one-parameter action in the flow parameter gives its
circle dilation vector field on the real log-derivative chart. -/
theorem circleCoordinateFlow_dilation_hasDerivAt (s : ℝ) (p : ℝ × Profile) :
    HasDerivAt (fun t => circleCoordinateFlow (circleDilation t) p)
      (circleDilationGenerator (circleCoordinateFlow (circleDilation s) p).1,
       dilationTangent (circleCoordinateFlow (circleDilation s) p).1
         (circleCoordinateFlow (circleDilation s) p).2) s := by
  let G (t : ℝ) := projectiveLift (circleDilation t)
  let H (t : ℝ) := (circleCoordinateFlow (circleDilation t) p).2
  let V (z : ℝ × unitInterval) := circleDilationGeneratorFirst (G z.1 (circleLiftProfile p.1 p.2 z.2)) -
    circleDilationGeneratorFirst (G z.1 p.1)
  have hV : Continuous V := by
    let a : ℝ × unitInterval → ℝ × ℝ := fun z => (z.1,circleLiftProfile p.1 p.2 z.2)
    let b : ℝ × unitInterval → ℝ × ℝ := fun z => (z.1,p.1)
    have ha : Continuous a := continuous_fst.prodMk
      ((circleLiftProfile p.1 p.2).continuous.comp continuous_snd)
    have hb : Continuous b := continuous_fst.prodMk continuous_const
    let k : ℝ × ℝ → ℝ := fun z => G z.1 z.2
    have hk : Continuous k := continuous_circleDilation_lift_joint
    change Continuous (fun z => circleDilationGeneratorFirst (k (a z)) - circleDilationGeneratorFirst (k (b z)))
    exact (continuous_circleDilationGeneratorFirst.comp (hk.comp ha)).sub
      (continuous_circleDilationGeneratorFirst.comp (hk.comp hb))
  let W (t : ℝ) : Profile := ⟨fun x => V (t,x),hV.comp (continuous_const.prodMk continuous_id)⟩
  have hA (t : ℝ) (x : unitInterval) : HasDerivAt (fun s => H s x) (W t x) t := by
    change HasDerivAt (fun s => (circleCoordinateFlow (circleDilation s) p).2 x) _ t
    simp_rw [circleCoordinateFlow_apply]
    change HasDerivAt _ (circleDilationGeneratorFirst
      (projectiveLift (circleDilation t) (p.1+clockPrimitiveProfile p.2 x)) -
        circleDilationGeneratorFirst (projectiveLift (circleDilation t) p.1)) t
    exact (((circleDilation_logDerivative_hasDerivAt_time t (p.1+clockPrimitiveProfile p.2 x)).const_add
      (p.2 x)).sub (circleDilation_logDerivative_hasDerivAt_time t p.1))
  let R (t : ℝ) : C(unitInterval,ℝ →L[ℝ] ℝ) := ⟨fun x => (1 : ℝ →L[ℝ] ℝ).smulRight (W t x), by
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp (W t).continuous⟩
  have hR : Continuous R := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp hV
  have hD := ContinuousMap.hasFDerivAt_of_apply
    (f := H) (g := R) (a := s) (Eventually.of_forall (fun t x => (hA t x).hasFDerivAt)) hR.continuousAt
  have hD' : HasDerivAt H (W s) s := by
    have h := hD.hasDerivAt
    refine h.congr_deriv ?_
    ext x
    simp only [ContinuousLinearMap.comp_apply, ContinuousMap.applyContinuousLinearMap_apply]
    change (1 : ℝ →L[ℝ] ℝ).smulRight (W s x) 1 = W s x
    simp
  have hFlow : W s = dilationTangent (G s p.1) (H s) := by
    ext t
    have hEq := congrArg (fun f : Profile => f t) (circleCoordinateFlow_clock_data (circleDilation s) p).1
    change G s p.1 + clockPrimitiveProfile (H s) t = G s (circleLiftProfile p.1 p.2 t) at hEq
    simp only [W,V,dilationTangent,clockFlowTangent,ContinuousMap.coe_mk]
    rw [← hEq]
  change HasDerivAt (fun t => (G t p.1,H t))
    (circleDilationGenerator (G s p.1),dilationTangent (G s p.1) (H s)) s
  rw [← hFlow]
  exact (circleDilation_lift_hasDerivAt_time s p.1).prodMk hD'

theorem circleDilation_zero : circleDilation 0 = projectiveIdentity := by
  apply Prod.ext
  · apply Subtype.ext
    change (((Real.exp 0-1)/(Real.exp 0+1) : ℝ) : ℂ) = 0
    simp
  · rfl

theorem circleCoordinateFlow_dilation_zero (p : ℝ × Profile) :
    circleCoordinateFlow (circleDilation 0) p = p := by
  rw [circleDilation_zero]
  have hLift : projectiveLift projectiveIdentity p.1 = p.1 := by
    simp [projectiveLift,projectiveIdentity,projectiveAngleShift,projectiveDenominator]
  apply Prod.ext hLift
  ext t
  rw [circleCoordinateFlow_apply]
  simp [projectiveLogDerivative,projectiveDerivative_identity]

theorem norm_dilation_logDerivative_le (s x : ℝ) :
    ‖projectiveLogDerivative (circleDilation s) x‖ ≤ ‖s‖ := by
  have h : LipschitzWith 1 (fun t => projectiveLogDerivative (circleDilation t) x) := by
    refine lipschitzWith_of_nnNorm_deriv_le
      (fun a => (circleDilation_logDerivative_hasDerivAt_time a x).differentiableAt) fun a => ?_
    apply NNReal.coe_le_coe.mp
    rw [coe_nnNorm,NNReal.coe_one,(circleDilation_logDerivative_hasDerivAt_time a x).deriv]
    exact Real.abs_cos_le_one _
  have h' := h.dist_le_mul s 0
  rw [circleDilation_zero] at h'
  simpa [projectiveLogDerivative,projectiveDerivative_identity,dist_eq_norm] using h'

theorem dilation_derivative_bounds (s x : ℝ) :
    Real.exp (-‖s‖) ≤ projectiveDerivative (circleDilation s) (x : UnitCircle) ∧
      projectiveDerivative (circleDilation s) (x : UnitCircle) ≤ Real.exp ‖s‖ := by
  have h := abs_le.mp (norm_dilation_logDerivative_le s x)
  have hE := Real.exp_log (projectiveDerivative_pos (circleDilation s) (x : UnitCircle))
  exact ⟨(Real.exp_le_exp.mpr h.1).trans_eq hE,hE.symm.trans_le (Real.exp_le_exp.mpr h.2)⟩

theorem circleCoordinateFlow_energy_le (s : ℝ) (p : ℝ × Profile) :
    clockProfileEnergy p.2 ≤ Real.exp (2*‖s‖) *
      clockProfileEnergy (circleCoordinateFlow (circleDilation s) p).2 := by
  let q := (circleCoordinateFlow (circleDilation s) p).2
  let F (t : ℝ) := (clockVelocityProfile p.2 (clampUnit t))^2
  let G (t : ℝ) := (clockVelocityProfile q (clampUnit t))^2
  have hF : Continuous F := ((clockVelocityProfile p.2).continuous.comp continuous_projIcc).pow 2
  have hG : Continuous G := ((clockVelocityProfile q).continuous.comp continuous_projIcc).pow 2
  change (∫ t in (0 : ℝ)..1, F t) ≤ Real.exp (2*‖s‖)*∫ t in (0 : ℝ)..1, G t
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one (hF.intervalIntegrable _ _)
    ((hG.const_mul _).intervalIntegrable _ _)
  intro t _
  have h := (circleCoordinateFlow_clock_data (circleDilation s) p).2 (clampUnit t)
  change F t ≤ Real.exp (2*‖s‖)*G t
  unfold F G q
  rw [h,mul_pow,← mul_assoc]
  have hE : (Real.exp (-‖s‖))^2 =
      (Real.exp (2*‖s‖))⁻¹ := by rw [pow_two,← Real.exp_add,← Real.exp_neg]; congr 1; ring
  have hD := pow_le_pow_left₀ (Real.exp_pos _).le
    (dilation_derivative_bounds s (circleLiftProfile p.1 p.2 (clampUnit t))).1 2
  rw [hE] at hD
  have hD' := mul_le_mul_of_nonneg_left hD (Real.exp_pos (2*‖s‖)).le
  rw [mul_inv_cancel₀ (Real.exp_ne_zero _)] at hD'
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hD' (sq_nonneg (clockVelocityProfile p.2 (clampUnit t)))

end KPZJT.Geometry
