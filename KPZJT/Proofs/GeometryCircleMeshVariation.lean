import KPZJT.Proofs.GeometryCircleMeshTrace
import KPZJT.Proofs.GeometryCircleDilationFlow

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace KPZJT.Geometry

theorem continuous_circleDilationGeneratorFirst : Continuous circleDilationGeneratorFirst := by
  unfold circleDilationGeneratorFirst
  fun_prop

theorem circleDilationGenerator_periodic : Function.Periodic circleDilationGenerator 1 := by
  intro x
  unfold circleDilationGenerator
  rw [show 2*Real.pi*(x+1) = 2*Real.pi*x+2*Real.pi by ring,Real.sin_add_two_pi]

theorem circleDilationGeneratorFirst_periodic : Function.Periodic circleDilationGeneratorFirst 1 := by
  intro x
  unfold circleDilationGeneratorFirst
  rw [show 2*Real.pi*(x+1) = 2*Real.pi*x+2*Real.pi by ring,Real.cos_add_two_pi]

theorem circleDilationGeneratorSecond_periodic : Function.Periodic circleDilationGeneratorSecond 1 := by
  intro x
  unfold circleDilationGeneratorSecond
  rw [show 2*Real.pi*(x+1) = 2*Real.pi*x+2*Real.pi by ring,Real.sin_add_two_pi]

theorem circleDilationGeneratorSecond_lipschitz :
    LipschitzWith ((2*Real.pi)^2).toNNReal circleDilationGeneratorSecond := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  unfold circleDilationGeneratorSecond
  rw [Real.dist_eq,Real.dist_eq,← mul_sub,abs_mul,abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi),Real.coe_toNNReal _ (sq_nonneg _)]
  calc
    _ ≤ (2*Real.pi)*|(2*Real.pi*x)-(2*Real.pi*y)| :=
      mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) (by positivity)
    _ = _ := by rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]; ring

theorem circleDilationGeneratorThird_lipschitz :
    LipschitzWith ((2*Real.pi)^3).toNNReal circleDilationGeneratorThird := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  unfold circleDilationGeneratorThird
  rw [Real.dist_eq,Real.dist_eq,← mul_sub,abs_mul,abs_neg,
    abs_of_nonneg (sq_nonneg _),Real.coe_toNNReal _ (by positivity : 0 ≤ (2*Real.pi)^3)]
  calc
    _ ≤ (2*Real.pi)^2*|(2*Real.pi*x)-(2*Real.pi*y)| :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le _ _) (sq_nonneg _)
    _ = _ := by rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]; ring

theorem norm_circleDilationGeneratorSecond (x : ℝ) : ‖circleDilationGeneratorSecond x‖ ≤ 2*Real.pi := by
  rw [circleDilationGeneratorSecond,norm_mul,norm_neg,Real.norm_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

theorem norm_circleDilationGeneratorThird (x : ℝ) : ‖circleDilationGeneratorThird x‖ ≤ (2*Real.pi)^2 := by
  rw [circleDilationGeneratorThird,norm_mul,norm_neg,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)

def dilationTangent (θ : ℝ) (η : Profile) : Profile :=
  clockFlowTangent continuous_circleDilationGeneratorFirst θ η

theorem continuous_dilationTangent (θ : ℝ) : Continuous (dilationTangent θ) := by
  have h : LipschitzWith (2*Real.pi).toNNReal circleDilationGeneratorFirst := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (by positivity)]
    exact (Real.abs_cos_sub_cos_le _ _).trans (by
      rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)])
  have hEq : dilationTangent θ = fun η =>
      sampledTraceProfile h.continuous θ η - ContinuousMap.const _ (circleDilationGeneratorFirst θ) := by
    funext η
    ext t
    rfl
  rw [hEq]
  exact (continuous_sampledTraceProfile h θ).sub continuous_const

theorem norm_dilationTangent_le (θ : ℝ) (η : Profile) : ‖dilationTangent θ η‖ ≤ 2 := by
  refine (ContinuousMap.norm_le _ two_pos.le).mpr fun t => ?_
  change ‖Real.cos (2*Real.pi*(θ+clockPrimitiveProfile η t))-Real.cos (2*Real.pi*θ)‖ ≤ 2
  refine (norm_sub_le _ _).trans ?_
  exact le_trans (add_le_add (Real.abs_cos_le_one (2*Real.pi*(θ+clockPrimitiveProfile η t)))
    (Real.abs_cos_le_one (2*Real.pi*θ))) (by norm_num)

theorem dilationTangent_endpoints (θ : ℝ) (η : Profile) :
    dilationTangent θ η 0 = 0 ∧ dilationTangent θ η 1 = 0 := by
  have h₀ : clockPrimitiveProfile η 0 = 0 := by
    change (∫ x in (0 : ℝ)..0, clockVelocityProfile η (clampUnit x)) = 0
    simp
  have h₁ : clockPrimitiveProfile η 1 = 1 := clockVelocityProfile_area η
  change (circleDilationGeneratorFirst (θ+clockPrimitiveProfile η 0)-circleDilationGeneratorFirst θ=0) ∧
    (circleDilationGeneratorFirst (θ+clockPrimitiveProfile η 1)-circleDilationGeneratorFirst θ=0)
  rw [h₀,h₁,add_zero,circleDilationGeneratorFirst_periodic,sub_self]
  exact ⟨rfl,rfl⟩

def dilationEnergyPairing (θ : ℝ) (η : Profile) : ℝ :=
  ∫ t in (0 : ℝ)..1, circleDilationGeneratorThird (circleMeshLift η θ t)*(circleMeshVelocity η t)^2

theorem dilationEnergyPairing_eq (θ : ℝ) (η : Profile) :
    dilationEnergyPairing θ η =
      unitPrimitive (sampledTraceProfile circleDilationGeneratorThird_lipschitz.continuous θ η *
        clockVelocityProfile η ^ 2) 1 := by
  unfold dilationEnergyPairing
  change _ = ∫ t in (0 : ℝ)..1,
    circleDilationGeneratorThird (θ+clockPrimitiveProfile η (clampUnit t)) *
      (clockVelocityProfile η (clampUnit t))^2
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have ht' : (clampUnit t : ℝ) = t := congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ht)
  dsimp only
  rw [clockPrimitiveProfile_apply,ht',clockVelocityProfile_apply]
  rfl

theorem continuous_dilationEnergyPairing (θ : ℝ) : Continuous (dilationEnergyPairing θ) := by
  rw [funext (dilationEnergyPairing_eq θ)]
  exact (continuous_eval_const _).comp (continuous_unitPrimitive.comp
    ((continuous_sampledTraceProfile circleDilationGeneratorThird_lipschitz θ).mul
      (contDiff_clockVelocityProfile.continuous.pow 2)))

set_option maxHeartbeats 600000 in
theorem norm_dilationEnergyPairing_le (θ : ℝ) (η : Profile) :
    ‖dilationEnergyPairing θ η‖ ≤ (2*Real.pi)^2*Real.exp (4*‖η‖) := by
  unfold dilationEnergyPairing
  have hPoint (t : ℝ) :
      ‖circleDilationGeneratorThird (circleMeshLift η θ t) *
        (circleMeshVelocity η t)^2‖ ≤ (2*Real.pi)^2*Real.exp (4*‖η‖) := by
    rw [norm_mul,norm_pow, show circleMeshVelocity η t = clockVelocityProfile η (clampUnit t) from
      (clockVelocityProfile_apply η (clampUnit t)).symm]
    refine mul_le_mul (norm_circleDilationGeneratorThird _) ?_ (by positivity) (sq_nonneg _)
    have h := pow_le_pow_left₀ (norm_nonneg _) (((clockVelocityProfile η).norm_coe_le_norm (clampUnit t)).trans
      (norm_clockVelocityProfile_le η)) 2
    simpa only [← Real.exp_nat_mul, Nat.cast_ofNat,show 2*(2*‖η‖)=4*‖η‖ by ring] using h
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun t => circleDilationGeneratorThird (circleMeshLift η θ t) *
      (circleMeshVelocity η t)^2) (fun t _ => hPoint t)
  simpa only [sub_zero,abs_one,mul_one] using h

theorem dilationEnergyPairing_eq_derivative (θ : ℝ) (η : Profile) :
    dilationEnergyPairing θ η = -(2*Real.pi)^2/2 *
      fderiv ℝ clockProfileEnergy η (dilationTangent θ η) := by
  have hMean := clockFlowTangent_mean circleDilationGenerator_hasDerivAt
    continuous_circleDilationGeneratorFirst circleDilationGenerator_periodic θ η
  change unitPrimitive (clockVelocityProfile η*dilationTangent θ η) 1 = _ at hMean
  rw [clockProfileEnergy_deriv_apply,hMean,dilationEnergyPairing_eq]
  have hPoint :
      sampledTraceProfile circleDilationGeneratorThird_lipschitz.continuous θ η * clockVelocityProfile η^2 =
      (-(2*Real.pi)^2 : ℝ) • ((clockVelocityProfile η)^2 *
        (dilationTangent θ η-ContinuousMap.const _ (-circleDilationGeneratorFirst θ))) := by
    ext t
    change circleDilationGeneratorThird (θ+clockPrimitiveProfile η t)*(clockVelocityProfile η t)^2 =
      -(2*Real.pi)^2*((clockVelocityProfile η t)^2*
        (circleDilationGeneratorFirst (θ+clockPrimitiveProfile η t)-
          circleDilationGeneratorFirst θ-(-circleDilationGeneratorFirst θ)))
    unfold circleDilationGeneratorThird circleDilationGeneratorFirst
    ring
  rw [hPoint]
  have hLin (p : Profile) (c : ℝ) : unitPrimitive (c • p) 1 = c*unitPrimitive p 1 :=
    congrArg (fun f : Profile => f 1) (unitPrimitiveCLM.map_smul c p)
  rw [hLin]
  ring

end KPZJT.Geometry
