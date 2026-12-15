import KPZJT.Proofs.GeometryCircleMeshBalance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace KPZJT.Geometry

def dilationField (p : ℝ × Profile) : ℝ × Profile :=
  (circleDilationGenerator p.1, dilationTangent p.1 p.2)

theorem continuous_dilationField : Continuous dilationField := by
  let c : ℝ →L[ℝ] Profile := ContinuousLinearMap.const ℝ unitInterval
  let g : C(ℝ, ℝ) := ⟨circleDilationGeneratorFirst, continuous_circleDilationGeneratorFirst⟩
  have hc : Continuous (fun p : ℝ × Profile => c p.1 + clockPrimitiveProfile p.2) :=
    (c.continuous.comp continuous_fst).add (contDiff_clockPrimitiveProfile.continuous.comp continuous_snd)
  exact ((continuous_iff_continuousAt.mpr (fun x => (circleDilationGenerator_hasDerivAt x).continuousAt)).comp
    continuous_fst).prodMk ((g.continuous_postcomp.comp hc).sub
      (c.continuous.comp (continuous_circleDilationGeneratorFirst.comp continuous_fst)))

theorem norm_dilationField_le (p : ℝ × Profile) : ‖dilationField p‖ ≤ 2 := by
  rw [norm_prod_le_iff]
  refine ⟨?_, norm_dilationTangent_le _ _⟩
  change ‖circleDilationGenerator p.1‖ ≤ _
  rw [circleDilationGenerator, norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
  exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)).trans
    ((div_le_iff₀ (by positivity : 0 < 2*Real.pi)).2 (by linarith [Real.two_le_pi]))

def circleChartBase (sig : ℝ) : Measure (ℝ × Profile) :=
  (volume.restrict (Ioc 0 1)).prod (bridgeLaw 1 sig 0)

def circleChartEnhanced (sig : ℝ) : Measure (ℝ × Profile) :=
  (circleChartBase sig).withDensity (fun p =>
    ENNReal.ofReal (Real.exp (thermalCoefficient sig * clockProfileEnergy p.2)))

instance circleChartBase_probability (sig : ℝ) : IsProbabilityMeasure (circleChartBase sig) := by
  letI := bridgeLaw_one_prob sig
  letI : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ioc 0 1)) := by
    constructor
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    norm_num
  unfold circleChartBase
  infer_instance

theorem continuous_dilationEnergyPairing_joint :
    Continuous (fun p : ℝ × Profile => dilationEnergyPairing p.1 p.2) := by
  simp_rw [dilationEnergyPairing_eq_derivative]
  exact continuous_const.mul ((contDiff_clockProfileEnergy.continuous_fderiv (by norm_num)).comp
    continuous_snd |>.clm_apply (continuous_dilationField.comp continuous_id |>.snd))

set_option maxHeartbeats 1600000 in
/-- The unweighted bridge and uniform-angle measure has divergence given by the
derivative of the negative Schwarzian enhancement. -/
theorem integral_dilationField_chart {sig : ℝ} (hSig : 0 < sig)
    {F : ℝ × Profile → ℝ} (hF : ContDiff ℝ 1 F)
    {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ p, ‖F p‖ ≤ C)
    (hDeriv : ∀ p q, ‖fderiv ℝ F p q‖ ≤ C*‖q‖) :
    (∫ p, fderiv ℝ F p (dilationField p) ∂circleChartBase sig) =
      ∫ p, F p * (thermalCoefficient sig * fderiv ℝ clockProfileEnergy p.2 (dilationField p).2)
        ∂circleChartBase sig := by
  letI := bridgeLaw_one_prob sig
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  letI : IsProbabilityMeasure μ := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; norm_num⟩
  let ν := bridgeLaw 1 sig 0
  let A (p : ℝ × Profile) := circleDilationGenerator p.1 * fderiv ℝ F p ((1 : ℝ),0)
  let B (p : ℝ × Profile) := fderiv ℝ F p (0,(dilationField p).2)
  let C₁ (p : ℝ × Profile) := circleDilationGeneratorFirst p.1 * F p
  let W (p : ℝ × Profile) := F p * (-(dilationEnergyPairing p.1 p.2)/sig)
  have hA : Continuous A := by
    have hGen : Continuous circleDilationGenerator :=
      continuous_iff_continuousAt.mpr (fun x => (circleDilationGenerator_hasDerivAt x).continuousAt)
    exact (hGen.comp continuous_fst).mul
      ((hF.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have hB : Continuous B := (hF.continuous_fderiv (by norm_num)).clm_apply
    (continuous_const.prodMk continuous_dilationField.snd)
  have hC₁ : Continuous C₁ := (continuous_circleDilationGeneratorFirst.comp continuous_fst).mul hF.continuous
  have hNormA (p : ℝ × Profile) : ‖A p‖ ≤ 2*C := by
    rw [show A p = _ from rfl, norm_mul]
    have hG := (norm_prod_le_iff.mp (norm_dilationField_le p)).1
    have hd := hDeriv p ((1 : ℝ),0)
    rw [Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one, mul_one] at hd
    exact mul_le_mul hG hd (norm_nonneg _) (by norm_num)
  have hNormB (p : ℝ × Profile) : ‖B p‖ ≤ C*2 := by
    have h := hDeriv p (0,(dilationField p).2)
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (norm_dilationTangent_le _ _) hC)
  have hAI : Integrable A (μ.prod ν) := Integrable.of_bound hA.aestronglyMeasurable _ (ae_of_all _ hNormA)
  have hBI : Integrable B (μ.prod ν) := Integrable.of_bound hB.aestronglyMeasurable _ (ae_of_all _ hNormB)
  have hCI : Integrable C₁ (μ.prod ν) := Integrable.of_bound hC₁.aestronglyMeasurable C
    (ae_of_all _ fun p => by
      dsimp only [C₁]
      rw [norm_mul]
      have h := Real.abs_cos_le_one (2*Real.pi*p.1)
      exact (mul_le_mul h (hBound p) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hWI : Integrable W (μ.prod ν) := by
    refine (((bridgeLaw_integrable_exp_norm 1 sig 0 4).const_mul (C*(2*Real.pi)^2/sig)).comp_snd μ).mono'
      (hF.continuous.mul (continuous_dilationEnergyPairing_joint.neg.div_const sig)).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    dsimp only [W]
    rw [norm_mul,norm_div,norm_neg,Real.norm_of_nonneg hSig.le]
    exact (mul_le_mul (hBound p) (div_le_div_of_nonneg_right (norm_dilationEnergyPairing_le _ _) hSig.le)
      (by positivity) hC).trans_eq (by ring)
  have hAng : (∫ p, A p ∂μ.prod ν) = -∫ p, C₁ p ∂μ.prod ν := by
    rw [integral_prod_symm _ hAI, integral_prod_symm _ hCI, ← integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ fun η => by
      let f (x : ℝ) := F (x, η)
      let D (x : ℝ) := fderiv ℝ F (x,η) ((1 : ℝ),0)
      have hPair : ContDiff ℝ 1 (fun x : ℝ => (x,η)) := contDiff_id.prodMk contDiff_const
      have hf : Continuous f := (hF.comp hPair).continuous
      have hD : Continuous D := ((hF.continuous_fderiv (by norm_num)).comp hPair.continuous).clm_apply continuous_const
      have hFD (x : ℝ) : HasDerivAt f (D x) x := by
        have h := ((hF.differentiable one_ne_zero (x,η)).hasFDerivAt.comp x
          ((hasDerivAt_id x).prodMk (hasDerivAt_const x η)).hasFDerivAt).hasDerivAt
        simpa [f,D,Function.comp_def] using h
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (continuous_iff_continuousAt.mpr (fun x => (circleDilationGenerator_hasDerivAt x).continuousAt)).continuousOn
        hf.continuousOn (fun x _ => circleDilationGenerator_hasDerivAt x) (fun x _ => hFD x)
        (continuous_circleDilationGeneratorFirst.intervalIntegrable 0 1) (hD.intervalIntegrable 0 1)
      have h0 : circleDilationGenerator 0 = 0 := by simp [circleDilationGenerator]
      have h1 : circleDilationGenerator 1 = circleDilationGenerator 0 := by
        simpa only [zero_add] using circleDilationGenerator_periodic 0
      rw [h1, h0] at h
      simp only [zero_mul,sub_self,zero_sub] at h
      rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one] at h
      exact h
  have hBridge : (∫ p, B p ∂μ.prod ν) = ∫ p, (W+C₁) p ∂μ.prod ν := by
    rw [integral_prod _ hBI,integral_prod _ (hWI.add hCI)]
    apply integral_congr_ae
    exact ae_of_all _ fun θ => by
      let f (η : Profile) := F (θ, η)
      have hPair : ContDiff ℝ 1 (fun η : Profile => (θ,η)) := contDiff_const.prodMk contDiff_id
      have hf : ContDiff ℝ 1 f := hF.comp hPair
      have hd (η h : Profile) : fderiv ℝ f η h = fderiv ℝ F (θ,η) (0,h) := by
        have hCom := ((hF.differentiable one_ne_zero (θ,η)).hasFDerivAt.comp η
          ((hasFDerivAt_const θ η).prodMk (hasFDerivAt_id η)))
        change HasFDerivAt f _ η at hCom
        rw [hCom.fderiv]
        rfl
      have hI := integral_dilationTangent_bridge hSig θ hf hC (show (0 : ℝ) ≤ 0 by rfl)
        (fun η => hBound (θ,η)) (fun η h => by
          rw [hd,zero_mul,Real.exp_zero,mul_one]
          simpa [Prod.norm_def] using hDeriv (θ,η) (0,h))
      simp_rw [hd] at hI
      refine hI.trans (integral_congr_ae (ae_of_all _ fun η => ?_))
      dsimp only [f, W,C₁,Pi.add_apply]
      ring
  have hAB (p : ℝ × Profile) : fderiv ℝ F p (dilationField p) = (A+B) p := by
    have hs : dilationField p = circleDilationGenerator p.1 • ((1 : ℝ),(0 : Profile)) +
        (0,(dilationField p).2) := by apply Prod.ext <;> simp [dilationField]
    change fderiv ℝ F p (dilationField p) = A p + B p
    rw [hs,map_add,map_smul]
    unfold A B
    rfl
  have hW (p : ℝ × Profile) : W p =
      F p * (thermalCoefficient sig * fderiv ℝ clockProfileEnergy p.2 (dilationField p).2) := by
    unfold W thermalCoefficient
    rw [dilationEnergyPairing_eq_derivative]
    change _ = F p * (2*Real.pi^2/sig * fderiv ℝ clockProfileEnergy p.2 (dilationTangent p.1 p.2))
    ring
  simp_rw [hAB, ← hW]
  change (∫ p, A p + B p ∂μ.prod ν) = ∫ p, W p ∂μ.prod ν
  rw [integral_add hAI hBI,hAng,hBridge]
  change -_ + (∫ p, W p + C₁ p ∂μ.prod ν) = _
  rw [integral_add hWI hCI]
  ring

end KPZJT.Geometry
