import KPZJT.Proofs.GeometryCircleMeshEnergy
import Mathlib.Analysis.SpecialFunctions.Exponential

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace KPZJT.Geometry

theorem exponentialVelocity_eq_exp (η : Profile) :
    exponentialVelocity η = NormedSpace.exp η := by
  ext t
  have h := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℚ ℝ t)
    (continuous_eval_const t) η
  change (NormedSpace.exp η : Profile) t = NormedSpace.exp (η t) at h
  change Real.exp (η t) = (NormedSpace.exp η : Profile) t
  rw [h, Real.exp_eq_exp_ℝ]

theorem contDiff_exponentialVelocity : ContDiff ℝ 1 exponentialVelocity := by
  rw [funext exponentialVelocity_eq_exp]
  exact contDiff_iff_contDiffAt.mpr fun η => (NormedSpace.exp_analytic (𝕂 := ℝ) η).contDiffAt

theorem hasFDerivAt_exponentialVelocity (η : Profile) :
    HasFDerivAt exponentialVelocity (exponentialVelocity η • (1 : Profile →L[ℝ] Profile)) η := by
  rw [funext exponentialVelocity_eq_exp]
  exact hasFDerivAt_exp (𝕂 := ℝ) (𝔸 := Profile) (x := η)

/-- The normalized derivative of the circle clock, viewed as a continuous real-valued path. -/
def clockVelocityProfile (η : Profile) : Profile :=
  (unitPrimitive (exponentialVelocity η) 1)⁻¹ • exponentialVelocity η

theorem clockVelocityProfile_apply (η : Profile) (t : unitInterval) :
    clockVelocityProfile η t = Real.exp (η t)/unitPrimitive (exponentialVelocity η) 1 := by
  change (unitPrimitive (exponentialVelocity η) 1)⁻¹ * Real.exp (η t) = _
  ring

/-- The ratio of two primitive evaluations, used as a coordinate of the cumulative clock. -/
def clockPrimitiveProfile (η : Profile) : Profile :=
  unitPrimitive (clockVelocityProfile η)

private def clockNormalizer (η : Profile) : ℝ :=
  unitPrimitive (exponentialVelocity η) 1

private def clockNormalizerCLM : Profile →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ 1).comp unitPrimitiveCLM

private theorem clockNormalizerCLM_apply (η : Profile) :
    clockNormalizerCLM η = unitPrimitive η 1 := rfl

private theorem clockNormalizer_pos (η : Profile) : 0 < clockNormalizer η :=
  exponentialUnitArea_pos η

theorem contDiff_clockVelocityProfile : ContDiff ℝ 1 clockVelocityProfile := by
  have h : ContDiff ℝ 1 clockNormalizer := clockNormalizerCLM.contDiff.comp contDiff_exponentialVelocity
  exact (h.inv (fun η => (clockNormalizer_pos η).ne')).smul contDiff_exponentialVelocity

theorem contDiff_clockPrimitiveProfile : ContDiff ℝ 1 clockPrimitiveProfile :=
  unitPrimitiveCLM.contDiff.comp contDiff_clockVelocityProfile

theorem clockVelocityProfile_deriv_apply (η h : Profile) (t : unitInterval) :
    fderiv ℝ clockVelocityProfile η h t =
      clockVelocityProfile η t * (h t - unitPrimitive (clockVelocityProfile η * h) 1) := by
  let A := clockNormalizer η
  let X := exponentialVelocity η
  let U : Profile →L[ℝ] ℝ := clockNormalizerCLM.comp (X • (1 : Profile →L[ℝ] Profile))
  have hA : HasFDerivAt clockNormalizer U η :=
    clockNormalizerCLM.hasFDerivAt.comp η (hasFDerivAt_exponentialVelocity η)
  have hInv := (hasDerivAt_inv (clockNormalizer_pos η).ne').comp_hasFDerivAt η hA
  have hV := hInv.smul (hasFDerivAt_exponentialVelocity η)
  change HasFDerivAt clockVelocityProfile _ η at hV
  rw [hV.fderiv]
  have hPrimitive :
      unitPrimitive ((A⁻¹ • X)*h) 1 = A⁻¹*unitPrimitive (X*h) 1 := by
    have hh : ((A⁻¹ • X)*h) = A⁻¹ • (X*h) := by ext s; simp [mul_assoc]
    rw [hh]
    exact (congrArg (fun q : Profile => q 1) (unitPrimitiveCLM.map_smul A⁻¹ (X*h)))
  have hU : U h = unitPrimitive (X*h) 1 := by
    simp only [U,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply,clockNormalizerCLM_apply,smul_eq_mul]
  change (A⁻¹ • (X*h) + (-(A^2)⁻¹ * U h) • X) t =
    (A⁻¹ • X) t*(h t-unitPrimitive ((A⁻¹ • X)*h) 1)
  rw [hPrimitive,hU]
  simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,smul_eq_mul]
  ring

theorem clockPrimitiveProfile_deriv_apply (η h : Profile) (t : unitInterval) :
    fderiv ℝ clockPrimitiveProfile η h t =
      unitPrimitive (clockVelocityProfile η * h) t -
        clockPrimitiveProfile η t * unitPrimitive (clockVelocityProfile η * h) 1 := by
  let p := clockVelocityProfile η
  let q := unitPrimitive (p*h) 1
  have hD := unitPrimitiveCLM.hasFDerivAt.comp η
    (contDiff_clockVelocityProfile.differentiable (by norm_num) η).hasFDerivAt
  change HasFDerivAt clockPrimitiveProfile _ η at hD
  rw [hD.fderiv]
  change unitPrimitive (fderiv ℝ clockVelocityProfile η h) t = _
  have hh : fderiv ℝ clockVelocityProfile η h = p*h-q • p := by
    ext s
    rw [clockVelocityProfile_deriv_apply]
    change p s*(h s - q) = p s*h s-q*p s
    ring
  rw [hh]
  change unitPrimitiveCLM (p*h-q • p) t = _
  rw [map_sub,map_smul]
  change unitPrimitive (p*h) t-q*unitPrimitive p t = _
  unfold clockPrimitiveProfile p q
  ring

theorem clockPrimitiveProfile_apply (η : Profile) (θ : ℝ) (t : unitInterval) :
    θ + clockPrimitiveProfile η t = circleMeshLift η θ (t : ℝ) := by
  unfold clockPrimitiveProfile circleMeshLift
  congr 1
  change (∫ s in (0 : ℝ)..(t : ℝ), clockVelocityProfile η (clampUnit s)) =
    (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (η (clampUnit s)))/unitPrimitive (exponentialVelocity η) 1
  simp_rw [clockVelocityProfile_apply, intervalIntegral.integral_div]

/-- The energy as a function of the real logarithmic-derivative coordinates. -/
def clockProfileEnergy (η : Profile) : ℝ :=
  unitPrimitive (clockVelocityProfile η ^ 2) 1

theorem contDiff_clockProfileEnergy : ContDiff ℝ 1 clockProfileEnergy :=
  clockNormalizerCLM.contDiff.comp (contDiff_clockVelocityProfile.pow 2)

set_option maxHeartbeats 750000 in
theorem clockProfileEnergy_deriv_apply (η h : Profile) :
    fderiv ℝ clockProfileEnergy η h =
      2*unitPrimitive ((clockVelocityProfile η)^2 *
        (h-ContinuousMap.const _ (unitPrimitive (clockVelocityProfile η*h) 1))) 1 := by
  let p := clockVelocityProfile η
  let q := unitPrimitive (p*h) 1
  have hD := (contDiff_clockVelocityProfile.differentiable (by norm_num) η).hasFDerivAt
  have hE := clockNormalizerCLM.hasFDerivAt.comp η (hD.pow 2)
  change HasFDerivAt clockProfileEnergy _ η at hE
  rw [hE.fderiv]
  change unitPrimitive (((2 : ℕ) • p^1)*fderiv ℝ clockVelocityProfile η h) 1 = _
  have hS : ((2 : ℕ) • p^1)*fderiv ℝ clockVelocityProfile η h =
      (2 : ℝ) • (p^1*fderiv ℝ clockVelocityProfile η h) := by
    ext t
    simp only [pow_one,two_nsmul,ContinuousMap.mul_apply,ContinuousMap.add_apply,
      ContinuousMap.smul_apply,smul_eq_mul]
    ring
  rw [hS]
  have hh : p^1*fderiv ℝ clockVelocityProfile η h = p^2*(h-ContinuousMap.const _ q) := by
    ext t
    simp only [ContinuousMap.mul_apply,ContinuousMap.pow_apply,ContinuousMap.sub_apply,
      ContinuousMap.const_apply,pow_one,clockVelocityProfile_deriv_apply]
    change p t*(p t*(h t-q)) = (p t)^2*(h t-q)
    ring
  rw [hh]
  exact congrArg (fun f : Profile => f 1) (unitPrimitiveCLM.map_smul 2 _)

/-- The tangent of the pinned logarithmic derivative under postcomposition by a flow. -/
def clockFlowTangent {v₁ : ℝ → ℝ} (hv₁ : Continuous v₁) (θ : ℝ) (η : Profile) : Profile :=
  ⟨fun t => v₁ (θ+clockPrimitiveProfile η t)-v₁ θ,
    (hv₁.comp (continuous_const.add (clockPrimitiveProfile η).continuous)).sub continuous_const⟩

theorem clockFlowTangent_mean {v v₁ : ℝ → ℝ}
    (hv : ∀ x, HasDerivAt v (v₁ x) x) (hv₁ : Continuous v₁)
    (hPer : Function.Periodic v 1) (θ : ℝ) (η : Profile) :
    unitPrimitive (clockVelocityProfile η * clockFlowTangent hv₁ θ η) 1 = -v₁ θ := by
  let φ := circleMeshLift η θ
  let p := circleMeshVelocity η
  have hφ : Continuous φ := continuous_iff_continuousAt.mpr (fun t =>
    (circleMeshLift_hasDerivAt η θ t).continuousAt)
  have hp := continuous_circleMeshVelocity η
  have hA : (∫ t in (0 : ℝ)..1, p t*v₁ (φ t)) = 0 := by
    have hD (t : ℝ) : HasDerivAt (v ∘ φ) (p t*v₁ (φ t)) t := by
      exact ((hv (φ t)).comp t (circleMeshLift_hasDerivAt η θ t)).congr_deriv (mul_comm _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t)
      ((hp.mul (hv₁.comp hφ)).intervalIntegrable _ _)]
    simp only [Function.comp_apply, φ,circleMeshLift_one,circleMeshLift_zero,hPer θ,sub_self]
  have hpI : (∫ t in (0 : ℝ)..1, p t) = 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => circleMeshLift_hasDerivAt η θ t) (hp.intervalIntegrable _ _)]
    rw [circleMeshLift_one,circleMeshLift_zero]
    ring
  change (∫ t in (0 : ℝ)..1, clockVelocityProfile η (clampUnit t) *
    (v₁ (θ+clockPrimitiveProfile η (clampUnit t))-v₁ θ)) = _
  have hEq : (∫ t in (0 : ℝ)..1, clockVelocityProfile η (clampUnit t) *
    (v₁ (θ+clockPrimitiveProfile η (clampUnit t))-v₁ θ)) =
      ∫ t in (0 : ℝ)..1, p t*(v₁ (φ t)-v₁ θ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have ht' : (clampUnit t : ℝ) = t := congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ht)
    dsimp only
    rw [clockVelocityProfile_apply,clockPrimitiveProfile_apply,ht']
    rfl
  rw [hEq]
  simp_rw [mul_sub]
  have hI₁ : IntervalIntegrable (fun t => p t*v₁ (φ t)) volume 0 1 :=
    (hp.mul (hv₁.comp hφ)).intervalIntegrable _ _
  have hI₂ : IntervalIntegrable (fun t => p t*v₁ θ) volume 0 1 :=
    (hp.mul_const (v₁ θ)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hI₁ hI₂,intervalIntegral.integral_mul_const,hA,hpI,one_mul,zero_sub]

theorem clockVelocityProfile_pos (η : Profile) (t : unitInterval) : 0 < clockVelocityProfile η t := by
  rw [clockVelocityProfile_apply]
  exact div_pos (Real.exp_pos _) (exponentialUnitArea_pos η)

theorem clockVelocityProfile_area (η : Profile) : unitPrimitive (clockVelocityProfile η) 1 = 1 := by
  have h := clockPrimitiveProfile_apply η 0 1
  change 0+unitPrimitive (clockVelocityProfile η) 1 = circleMeshLift η 0 1 at h
  simpa only [circleMeshLift_one,zero_add] using h

theorem clockPrimitiveProfile_mem_Icc (η : Profile) (t : unitInterval) :
    clockPrimitiveProfile η t ∈ Icc (0 : ℝ) 1 := by
  let p := fun x => clockVelocityProfile η (clampUnit x)
  have hp : Continuous p := (clockVelocityProfile η).continuous.comp continuous_projIcc
  change (∫ x in (0 : ℝ)..(t : ℝ), p x) ∈ _
  refine ⟨intervalIntegral.integral_nonneg t.property.1 (fun x _ => (clockVelocityProfile_pos η _).le),?_⟩
  have h₁ : (∫ x in (0 : ℝ)..(t : ℝ), p x)+(∫ x in (t : ℝ)..1, p x) = 1 := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hp.intervalIntegrable _ _)
      (hp.intervalIntegrable _ _)]
    exact clockVelocityProfile_area η
  have hPos : 0 ≤ ∫ x in (t : ℝ)..1, p x :=
    intervalIntegral.integral_nonneg t.property.2 (fun x _ => (clockVelocityProfile_pos η (clampUnit x)).le)
  linarith

theorem norm_clockVelocityProfile_le (η : Profile) :
    ‖clockVelocityProfile η‖ ≤ Real.exp (2*‖η‖) := by
  refine (ContinuousMap.norm_le _ (Real.exp_pos _).le).mpr fun t => ?_
  rw [Real.norm_of_nonneg (clockVelocityProfile_pos η t).le,clockVelocityProfile_apply]
  have hEt (s : unitInterval) : -‖η‖ ≤ η s ∧ η s ≤ ‖η‖ :=
    abs_le.mp (η.norm_coe_le_norm s)
  have hA : Real.exp (-‖η‖) ≤ unitPrimitive (exponentialVelocity η) 1 := by
    have hC : Continuous (fun x => Real.exp (η (clampUnit x))) :=
      Real.continuous_exp.comp (η.continuous.comp continuous_projIcc)
    have hI := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := 1) zero_le_one
      (intervalIntegrable_const (c := Real.exp (-‖η‖))) (hC.intervalIntegrable _ _)
      (fun x _ => Real.exp_le_exp.mpr (hEt (clampUnit x)).1)
    change Real.exp (-‖η‖) ≤ ∫ x in (0 : ℝ)..1, Real.exp (η (clampUnit x))
    simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using hI
  calc
    _ ≤ Real.exp ‖η‖/Real.exp (-‖η‖) := div_le_div₀ (Real.exp_pos _).le
      (Real.exp_le_exp.mpr (hEt t).2) (Real.exp_pos _) hA
    _ = _ := by rw [← Real.exp_sub]; congr 1; ring

private theorem norm_unitPrimitive_mul_clockVelocity_le (η h : Profile) (t : unitInterval) :
    ‖unitPrimitive (clockVelocityProfile η*h) t‖ ≤ ‖h‖ := by
  let p (x : ℝ) := clockVelocityProfile η (clampUnit x)
  let g (x : ℝ) := h (clampUnit x)
  have hp : Continuous p := (clockVelocityProfile η).continuous.comp continuous_projIcc
  have hg : Continuous g := h.continuous.comp continuous_projIcc
  have ht : 0 ≤ (t : ℝ) := t.property.1
  change ‖∫ x in (0 : ℝ)..(t : ℝ), p x*g x‖ ≤ _
  calc
    _ ≤ ∫ x in (0 : ℝ)..(t : ℝ), ‖p x*g x‖ := intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ ∫ x in (0 : ℝ)..(t : ℝ), ‖h‖*p x := by
      apply intervalIntegral.integral_mono_on ht (((hp.mul hg).norm).intervalIntegrable _ _)
        ((hp.const_mul _).intervalIntegrable _ _)
      intro x _
      have hx : 0 ≤ p x := (clockVelocityProfile_pos η _).le
      change ‖p x*g x‖ ≤ ‖h‖*p x
      rw [norm_mul,Real.norm_of_nonneg hx,mul_comm ‖h‖]
      exact mul_le_mul_of_nonneg_left (h.norm_coe_le_norm _) hx
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (clockPrimitiveProfile_mem_Icc η t).2

theorem norm_fderiv_clockPrimitiveProfile_apply_le (η h : Profile) :
    ‖fderiv ℝ clockPrimitiveProfile η h‖ ≤ 2*‖h‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  rw [clockPrimitiveProfile_deriv_apply]
  have ht := clockPrimitiveProfile_mem_Icc η t
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Real.norm_of_nonneg ht.1]
  have h₂ := mul_le_mul ht.2 (norm_unitPrimitive_mul_clockVelocity_le η h 1) (norm_nonneg _) zero_le_one
  linarith [norm_unitPrimitive_mul_clockVelocity_le η h t]

theorem norm_fderiv_clockVelocityProfile_apply_le (η h : Profile) :
    ‖fderiv ℝ clockVelocityProfile η h‖ ≤ (2*Real.exp (2*‖η‖))*‖h‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  rw [clockVelocityProfile_deriv_apply,norm_mul]
  have hp := ((clockVelocityProfile η).norm_coe_le_norm t).trans (norm_clockVelocityProfile_le η)
  have hh : ‖h t - unitPrimitive (clockVelocityProfile η*h) 1‖ ≤ 2*‖h‖ :=
    (norm_sub_le _ _).trans
      (by linarith [h.norm_coe_le_norm t,norm_unitPrimitive_mul_clockVelocity_le η h 1])
  exact (mul_le_mul hp hh (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)

theorem clockProfileEnergy_nonneg (η : Profile) : 0 ≤ clockProfileEnergy η := by
  unfold clockProfileEnergy
  exact intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)

set_option maxHeartbeats 1000000 in
theorem norm_fderiv_clockProfileEnergy_apply_le (η h : Profile) :
    ‖fderiv ℝ clockProfileEnergy η h‖ ≤ 4*clockProfileEnergy η*‖h‖ := by
  rw [clockProfileEnergy_deriv_apply,norm_mul,Real.norm_of_nonneg two_pos.le]
  let p (t : ℝ) := clockVelocityProfile η (clampUnit t)
  let u (t : ℝ) := h (clampUnit t)-unitPrimitive (clockVelocityProfile η*h) 1
  have hp : Continuous p := (clockVelocityProfile η).continuous.comp continuous_projIcc
  have hu : Continuous u := (h.continuous.comp continuous_projIcc).sub continuous_const
  have hDef : unitPrimitive ((clockVelocityProfile η)^2 *
      (h-ContinuousMap.const _ (unitPrimitive (clockVelocityProfile η*h) 1))) 1 =
      ∫ t in (0 : ℝ)..1, p t^2*u t := rfl
  rw [hDef]
  apply le_trans (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm zero_le_one) two_pos.le)
  have hI : (∫ t in (0 : ℝ)..1, ‖p t^2*u t‖) ≤ ∫ t in (0 : ℝ)..1, (2*‖h‖)*p t^2 := by
    apply intervalIntegral.integral_mono_on zero_le_one
      (((hp.pow 2).mul hu).norm.intervalIntegrable _ _) (((hp.pow 2).const_mul _).intervalIntegrable _ _)
    intro t _
    change ‖p t^2*u t‖ ≤ (2*‖h‖)*p t^2
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _),mul_comm (2*‖h‖)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact (norm_sub_le _ _).trans (by
      linarith [h.norm_coe_le_norm (clampUnit t),norm_unitPrimitive_mul_clockVelocity_le η h 1])
  apply le_trans (mul_le_mul_of_nonneg_left hI two_pos.le)
  rw [intervalIntegral.integral_const_mul]
  change 2*((2*‖h‖)*clockProfileEnergy η) ≤ _
  ring_nf
  exact le_rfl

end KPZJT.Geometry
