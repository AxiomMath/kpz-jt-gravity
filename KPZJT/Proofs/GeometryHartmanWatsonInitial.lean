import KPZJT.Proofs.GeometryHartmanWatsonPositive
import KPZJT.Proofs.GeometryOscillatorScaling
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Topology.ContinuousMap.Bounded.Normed

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace KPZJT.Geometry

private theorem integrable_hartmanWatson_div {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r => hartmanWatson r t / r) (Ioi (0 : ℝ)) := by
  refine (integrable_hartmanWatson_rpow ht (-1)).congr (ae_of_all _ fun r => ?_)
  change r^(-1 : ℝ) * hartmanWatson r t = hartmanWatson r t / r
  rw [Real.rpow_neg_one, div_eq_mul_inv, mul_comm]

private theorem continuousOn_hartmanWatsonLaplace {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun s => ∫ r in Ioi (0 : ℝ), Real.exp (-s*r) * hartmanWatson r t / r) (Ici 0) := by
  have hM := measurable_hartmanWatson t
  refine continuousOn_of_dominated (bound := fun r => ‖hartmanWatson r t/r‖) ?_ ?_
    (integrable_hartmanWatson_div ht).norm ?_
  · exact fun s _ => (show Measurable (fun r => Real.exp (-s*r) * hartmanWatson r t / r) by fun_prop)
      |>.aestronglyMeasurable
  · intro s hs
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    rw [mul_div_assoc, norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (mem_Ioi.mp hr).le))
  · exact ae_of_all _ fun r => by fun_prop

/-- The radius Laplace transform also holds at the boundary value one. -/
theorem hartmanWatson_laplace_of_one_le {t s : ℝ} (ht : 0 < t) (hs : 1 ≤ s) :
    (∫ r in Ioi (0 : ℝ), Real.exp (-s*r) * hartmanWatson r t / r) =
      Real.exp (-(Real.arcosh s)^2/(2*t)) / Real.sqrt (2*Real.pi*t) := by
  rcases eq_or_lt_of_le hs with h | h
  · subst s
    let L : ℝ → ℝ := fun s => ∫ r in Ioi (0 : ℝ), Real.exp (-s*r) * hartmanWatson r t / r
    let R : ℝ → ℝ := fun s => Real.exp (-(Real.arcosh s)^2/(2*t)) / Real.sqrt (2*Real.pi*t)
    have hL : ContinuousAt L 1 := (continuousOn_hartmanWatsonLaplace ht).continuousAt
      (Ici_mem_nhds one_pos)
    have hR : ContinuousOn R (Ici 1) := by
      have hA := Real.continuousOn_arcosh
      unfold R
      exact (Real.continuous_exp.comp_continuousOn ((hA.pow 2).neg.div_const _)).div_const _
    have hL' : Tendsto L (𝓝[>] 1) (𝓝 (L 1)) := hL.tendsto.mono_left nhdsWithin_le_nhds
    have hR' : Tendsto R (𝓝[>] 1) (𝓝 (R 1)) :=
      (hR.continuousWithinAt (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self
    have he : L =ᶠ[𝓝[>] 1] R := by
      filter_upwards [(self_mem_nhdsWithin : Ioi (1 : ℝ) ∈ 𝓝[>] 1)] with s hs'
      exact hartmanWatson_laplace ht hs'
    exact tendsto_nhds_unique (hL'.congr' he) hR'
  · exact hartmanWatson_laplace ht h

private def radiusEndpointWeight (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 < p.1 then Real.exp (-Real.cosh p.2*p.1) * hartmanWatson p.1 t / p.1 else 0

private def radiusEndpointMeasure (t : ℝ) : Measure (ℝ × ℝ) :=
  (volume.prod volume).withDensity (fun p => ENNReal.ofReal (radiusEndpointWeight t p))

private theorem measurable_radiusEndpointWeight (t : ℝ) : Measurable (radiusEndpointWeight t) := by
  have hH := (measurable_hartmanWatson t).comp (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ))
  unfold radiusEndpointWeight
  exact (Measurable.div (Measurable.mul (by fun_prop) hH) measurable_fst).ite
    (measurableSet_lt measurable_const measurable_fst) measurable_const

private theorem radiusEndpointWeight_nonneg {t : ℝ} (ht : 0 < t) (p : ℝ × ℝ) :
    0 ≤ radiusEndpointWeight t p := by
  unfold radiusEndpointWeight
  split_ifs with h
  · exact div_nonneg (mul_nonneg (Real.exp_pos _).le (hartmanWatson_nonneg h ht)) h.le
  · exact le_rfl

private theorem radiusEndpointWeight_fst_integrable {t : ℝ} (ht : 0 < t) (b : ℝ) :
    Integrable (fun r => radiusEndpointWeight t (r,b)) := by
  have hM : Measurable (fun r => radiusEndpointWeight t (r,b)) :=
    (measurable_radiusEndpointWeight t).comp (measurable_id.prodMk measurable_const)
  have hI : IntegrableOn (fun r => radiusEndpointWeight t (r,b)) (Ioi (0 : ℝ)) := by
    refine (integrable_hartmanWatson_div ht).norm.mono' hM.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    unfold radiusEndpointWeight
    simp only [ite_eq_left (mem_Ioi.mp hr), mul_div_assoc, norm_mul, Real.norm_eq_abs (Real.exp _),
      abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.cosh_pos _).le) (mem_Ioi.mp hr).le))
  have hEq : (fun r => radiusEndpointWeight t (r,b)) =
      (Ioi (0 : ℝ)).indicator (fun r => radiusEndpointWeight t (r,b)) := by
    funext r
    by_cases hr : 0 < r
    · rw [indicator_of_mem hr]
    · rw [indicator_of_notMem hr, radiusEndpointWeight, ite_eq_right hr]
  nth_rw 1 [hEq]
  exact hI.integrable_indicator measurableSet_Ioi

private theorem radiusEndpointWeight_endpoint {t : ℝ} (ht : 0 < t) (b : ℝ) :
    (∫ r, radiusEndpointWeight t (r,b)) =
      Real.exp (-b^2/(2*t)) / Real.sqrt (2*Real.pi*t) := by
  have hEq : (fun r => radiusEndpointWeight t (r,b)) =
      (Ioi (0 : ℝ)).indicator (fun r => Real.exp (-Real.cosh b*r) * hartmanWatson r t / r) := by
    funext r
    by_cases hr : 0 < r
    · rw [indicator_of_mem hr, radiusEndpointWeight, ite_eq_left hr]
    · rw [indicator_of_notMem hr, radiusEndpointWeight, ite_eq_right hr]
  rw [hEq,integral_indicator measurableSet_Ioi,
    hartmanWatson_laplace_of_one_le ht (Real.one_le_cosh _), ← Real.cosh_abs b,
    Real.arcosh_cosh (abs_nonneg b), sq_abs]

private theorem radiusEndpointMeasure_map_snd {t : ℝ} (ht : 0 < t) :
    (radiusEndpointMeasure t).map Prod.snd = gaussianReal 0 t.toNNReal := by
  have hM := (measurable_radiusEndpointWeight t).ennreal_ofReal
  have hV : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  ext S hS
  rw [radiusEndpointMeasure, Measure.map_apply measurable_snd hS,
    withDensity_apply _ (measurable_snd hS), gaussianReal_apply _ hV S]
  rw [show Prod.snd ⁻¹' S = univ ×ˢ S by ext p; simp, ← Measure.prod_restrict,
    lintegral_prod_symm _ hM.aemeasurable, Measure.restrict_univ]
  apply lintegral_congr_ae
  exact ae_of_all _ fun b => by
    change (∫⁻ r, ENNReal.ofReal (radiusEndpointWeight t (r,b))) = gaussianPDF 0 t.toNNReal b
    rw [← ofReal_integral_eq_lintegral_ofReal (radiusEndpointWeight_fst_integrable ht b)
      (ae_of_all _ fun r => radiusEndpointWeight_nonneg ht (r,b)), radiusEndpointWeight_endpoint ht b,
      gaussianPDF, gaussianPDFReal, Real.coe_toNNReal _ ht.le]
    congr 1
    simp [div_eq_mul_inv, mul_comm]

private theorem radiusEndpointMeasure_isProbabilityMeasure {t : ℝ} (ht : 0 < t) :
    IsProbabilityMeasure (radiusEndpointMeasure t) := by
  apply (Measure.isProbabilityMeasure_map_iff (f := Prod.snd) measurable_snd.aemeasurable).mp
  rw [radiusEndpointMeasure_map_snd ht]
  infer_instance

private def extraRadiusWeight (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-p.1) * radiusEndpointWeight t p

private theorem extraRadiusWeight_fst_integrable {t : ℝ} (ht : 0 < t) (b : ℝ) :
    Integrable (fun r => extraRadiusWeight t (r,b)) := by
  have hC : Measurable (fun r => radiusEndpointWeight t (r,b)) :=
    (measurable_radiusEndpointWeight t).comp (measurable_id.prodMk measurable_const)
  have hM : Measurable (fun r => extraRadiusWeight t (r,b)) := by unfold extraRadiusWeight; fun_prop
  refine (radiusEndpointWeight_fst_integrable ht b).norm.mono' hM.aestronglyMeasurable ?_
  exact ae_of_all _ fun r => by
    by_cases hr : 0 < r
    · rw [extraRadiusWeight, norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr.le))
    · simp [extraRadiusWeight, radiusEndpointWeight, hr]

private theorem extraRadiusWeight_endpoint {t : ℝ} (ht : 0 < t) (b : ℝ) :
    (∫ r, extraRadiusWeight t (r,b)) =
      Real.exp (-(Real.arcosh (Real.cosh b+1))^2/(2*t)) / Real.sqrt (2*Real.pi*t) := by
  let f : ℝ → ℝ := fun r => Real.exp (-(Real.cosh b+1)*r) * hartmanWatson r t / r
  have hEq : (fun r => extraRadiusWeight t (r,b)) = (Ioi (0 : ℝ)).indicator f := by
    funext r
    by_cases hr : 0 < r
    · rw [indicator_of_mem hr, extraRadiusWeight, radiusEndpointWeight, ite_eq_left hr]
      dsimp only [f]
      calc
        _ = (Real.exp (-r) * Real.exp (-Real.cosh b*r))*hartmanWatson r t/r := by ring
        _ = _ := by rw [← Real.exp_add, show -r + -Real.cosh b*r = -(Real.cosh b+1)*r by ring]
    · rw [extraRadiusWeight, radiusEndpointWeight, ite_eq_right hr, mul_zero, indicator_of_notMem hr]
  rw [hEq, integral_indicator measurableSet_Ioi]
  exact hartmanWatson_laplace ht (by linarith [Real.one_le_cosh b])

private theorem extraRadiusWeight_endpoint_le {t : ℝ} (ht : 0 < t) (b : ℝ) :
    (∫ r, extraRadiusWeight t (r,b)) ≤
      Real.exp (-(Real.arcosh 2)^2/(4*t)) * (Real.exp (-b^2/(4*t)) / Real.sqrt (2*Real.pi*t)) := by
  have hC := Real.one_le_cosh b
  have hNonneg : 0 ≤ Real.arcosh (Real.cosh b + 1) := Real.arcosh_nonneg (by linarith)
  have h₂ : Real.arcosh 2 ≤ Real.arcosh (Real.cosh b+1) :=
    (Real.arcosh_le_arcosh two_pos (by linarith)).mpr (by linarith)
  have hB : |b| ≤ Real.arcosh (Real.cosh b+1) := by
    rw [← Real.arcosh_cosh (abs_nonneg b), Real.cosh_abs]
    exact (Real.arcosh_le_arcosh (Real.cosh_pos b) (by linarith)).mpr (by linarith)
  have hSq : b^2 + (Real.arcosh 2)^2 ≤ 2 * (Real.arcosh (Real.cosh b+1))^2 := by
    have hB₂ := pow_le_pow_left₀ (abs_nonneg b) hB 2
    have h₂₂ := pow_le_pow_left₀ (Real.arcosh_nonneg (by norm_num : (1 : ℝ) ≤ 2)) h₂ 2
    rw [sq_abs] at hB₂
    linarith
  rw [extraRadiusWeight_endpoint ht, ← mul_div_assoc, ← Real.exp_add]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply Real.exp_le_exp.mpr
  have hT : 0 < 4*t := by positivity
  rw [show -(Real.arcosh (Real.cosh b+1))^2/(2*t) =
    -(2*(Real.arcosh (Real.cosh b+1))^2)/(4*t) by ring, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hT.le

private theorem integral_gaussian_doubleRatio {t : ℝ} (ht : 0 < t) :
    (∫ b : ℝ, Real.exp (-b^2/(4*t)) / Real.sqrt (2*Real.pi*t)) = Real.sqrt 2 := by
  have hE (b : ℝ) : -b^2/(4*t) = -(4*t)⁻¹*b^2 := by ring
  simp_rw [hE]
  rw [integral_div, integral_gaussian]
  have hY : Real.pi/(4*t)⁻¹ = 2 * (2*Real.pi*t) := by rw [div_eq_mul_inv, inv_inv]; ring
  rw [hY, Real.sqrt_mul two_pos.le]
  exact mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (by positivity)).ne'

private theorem radiusEndpointMeasure_radius_le {t : ℝ} (ht : 0 < t) (R : ℝ) :
    radiusEndpointMeasure t {p | p.1 ≤ R} ≤ ENNReal.ofReal
      (Real.exp R * (Real.exp (-(Real.arcosh 2)^2/(4*t)) * Real.sqrt 2)) := by
  let S : Set (ℝ × ℝ) := {p | p.1 ≤ R}
  let ν : Measure (ℝ × ℝ) := volume.prod volume
  have hS : MeasurableSet S := measurableSet_le measurable_fst measurable_const
  have hMeas : Measurable (extraRadiusWeight t) := by
    have hm := measurable_radiusEndpointWeight t
    unfold extraRadiusWeight
    fun_prop
  change (ν.withDensity (fun p => ENNReal.ofReal (radiusEndpointWeight t p))) S ≤ _
  rw [withDensity_apply _ hS]
  calc
    _ ≤ ∫⁻ p in S, ENNReal.ofReal (Real.exp R * extraRadiusWeight t p) ∂ν := by
      apply lintegral_mono_ae
      apply ae_restrict_of_forall_mem hS
      intro p hp
      apply ENNReal.ofReal_le_ofReal
      rw [extraRadiusWeight, ← mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_left (radiusEndpointWeight_nonneg ht p)
        ((Real.one_le_exp_iff).mpr (sub_nonneg.mpr hp))
    _ ≤ ∫⁻ p, ENNReal.ofReal (Real.exp R * extraRadiusWeight t p) ∂ν :=
      setLIntegral_le_lintegral _ _
    _ ≤ _ := by
      simp_rw [ENNReal.ofReal_mul (Real.exp_pos R).le]
      rw [lintegral_const_mul _ hMeas.ennreal_ofReal, lintegral_prod_symm _ hMeas.ennreal_ofReal.aemeasurable]
      gcongr
      let B : ℝ → ℝ := fun b => Real.exp (-(Real.arcosh 2)^2/(4*t)) *
        (Real.exp (-b^2/(4*t)) / Real.sqrt (2*Real.pi*t))
      have hB : Integrable B := by
        have hExp : Integrable (fun b : ℝ => Real.exp (-b^2/(4*t))) := by
          simpa only [div_eq_mul_inv, mul_comm (-(4*t)⁻¹), neg_mul, mul_neg] using
            (integrable_exp_neg_mul_sq (b := (4*t)⁻¹) (by positivity))
        exact (hExp.div_const _).const_mul _
      have hBnn : 0 ≤ᵐ[volume] B := ae_of_all _ fun _ => by dsimp only [B]; positivity
      have hBint : (∫ b, B b) = Real.exp (-(Real.arcosh 2)^2/(4*t)) * Real.sqrt 2 := by
        unfold B
        rw [integral_const_mul,integral_gaussian_doubleRatio ht]
      rw [← hBint, ofReal_integral_eq_lintegral_ofReal hB hBnn]
      apply lintegral_mono
      intro b
      change (∫⁻ r, ENNReal.ofReal (extraRadiusWeight t (r,b))) ≤ ENNReal.ofReal (B b)
      rw [← ofReal_integral_eq_lintegral_ofReal (extraRadiusWeight_fst_integrable ht b)
        (ae_of_all _ fun r => mul_nonneg (Real.exp_pos _).le (radiusEndpointWeight_nonneg ht (r,b)))]
      exact ENNReal.ofReal_le_ofReal (extraRadiusWeight_endpoint_le ht b)

private def areaFromRadius (ω b r : ℝ) : ℝ := Real.arsinh (ω*Real.exp b/r)/ω

private def radiusFromArea (ω b a : ℝ) : ℝ := ω*Real.exp b/Real.sinh (ω*a)

private def radiusFromAreaDeriv (ω b a : ℝ) : ℝ :=
  -ω * (Real.cosh (ω*a) / Real.sinh (ω*a)) * radiusFromArea ω b a

private def oscillatorRadiusDamping (ω : ℝ) (p : ℝ × ℝ) : ℝ :=
  let c := Real.sqrt (1+(ω*Real.exp p.2/p.1)^2)
  Real.exp (-p.1*Real.cosh p.2*(c-1))/c

private theorem radiusFromArea_pos {ω a : ℝ} (hω : 0 < ω) (ha : 0 < a) (b : ℝ) :
    0 < radiusFromArea ω b a := div_pos (mul_pos hω (Real.exp_pos _))
  (Real.sinh_pos_iff.mpr (mul_pos hω ha))

private theorem areaFromRadius_pos {ω r : ℝ} (hω : 0 < ω) (hr : 0 < r) (b : ℝ) :
    0 < areaFromRadius ω b r := div_pos (Real.arsinh_pos_iff.mpr
  (div_pos (mul_pos hω (Real.exp_pos _)) hr)) hω

private theorem areaFromRadius_radiusFromArea {ω a : ℝ} (hω : 0 < ω) (ha : 0 < a) (b : ℝ) :
    areaFromRadius ω b (radiusFromArea ω b a) = a := by
  have hs := Real.sinh_pos_iff.mpr (mul_pos hω ha)
  rw [areaFromRadius, radiusFromArea, div_div_eq_mul_div,
    mul_div_cancel_left₀ _ (mul_pos hω (Real.exp_pos b)).ne', Real.arsinh_sinh,
    mul_div_cancel_left₀ _ hω.ne']

private theorem radiusFromArea_areaFromRadius {ω r : ℝ} (hω : 0 < ω) (b : ℝ) :
    radiusFromArea ω b (areaFromRadius ω b r) = r := by
  rw [radiusFromArea,areaFromRadius,mul_div_cancel₀ _ hω.ne',Real.sinh_arsinh,
    div_div_eq_mul_div,mul_div_cancel_left₀ _ (mul_pos hω (Real.exp_pos b)).ne']

private theorem radiusFromArea_image_Ioi {ω : ℝ} (hω : 0 < ω) (b : ℝ) :
    radiusFromArea ω b '' Ioi 0 = Ioi 0 := by
  ext r
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact radiusFromArea_pos hω ha b
  · intro hr
    exact ⟨areaFromRadius ω b r, areaFromRadius_pos hω hr b, radiusFromArea_areaFromRadius hω b⟩

private theorem radiusFromArea_antitone {ω : ℝ} (hω : 0 < ω) (b : ℝ) :
    AntitoneOn (radiusFromArea ω b) (Ioi 0) := by
  intro a ha a' ha' h
  unfold radiusFromArea
  exact div_le_div_of_nonneg_left (mul_pos hω (Real.exp_pos _)).le
    (Real.sinh_pos_iff.mpr (mul_pos hω ha))
    (Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left h hω.le))

private theorem radiusFromArea_hasDerivAt {ω a : ℝ} (hω : 0 < ω) (ha : 0 < a) (b : ℝ) :
    HasDerivAt (radiusFromArea ω b) (radiusFromAreaDeriv ω b a) a := by
  have hS := (Real.hasDerivAt_sinh (ω*a)).comp a ((hasDerivAt_id a).const_mul ω)
  refine ((hasDerivAt_const a (ω*Real.exp b)).div hS
    (Real.sinh_pos_iff.mpr (mul_pos hω ha)).ne').congr_deriv ?_
  simp only [Function.comp_apply,mul_one,zero_mul,zero_sub,radiusFromAreaDeriv,radiusFromArea]
  ring

private theorem oscillatorRadiusDamping_nonneg {ω r b : ℝ} :
    0 ≤ oscillatorRadiusDamping ω (r,b) := by
  unfold oscillatorRadiusDamping
  positivity

private theorem oscillatorRadiusDamping_le_one {ω r b : ℝ} (hr : 0 ≤ r) :
    oscillatorRadiusDamping ω (r,b) ≤ 1 := by
  unfold oscillatorRadiusDamping
  have hS : 1 ≤ Real.sqrt (1+(ω*Real.exp b/r)^2) := by
    have hSquare : (1 : ℝ) ≤ 1 + (ω * Real.exp b / r)^2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hSquare
  apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hS)).mpr
  rw [one_mul]
  exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (Real.cosh_pos _).le) (sub_nonneg.mpr hS))).trans hS

set_option maxHeartbeats 450000 in
private theorem oscillatorDensity_changeOfVariables {t ω a : ℝ} (hω : 0 < ω) (ha : 0 < a) (b : ℝ) :
    -radiusFromAreaDeriv ω b a * (oscillatorRadiusDamping ω (radiusFromArea ω b a,b) *
      radiusEndpointWeight t (radiusFromArea ω b a,b)) = standardOscillatorDensity t ω (a,b) := by
  let r := radiusFromArea ω b a
  let s := Real.sinh (ω*a)
  let c := Real.cosh (ω*a)
  have hr : 0 < r := radiusFromArea_pos hω ha b
  have hs : 0 < s := Real.sinh_pos_iff.mpr (mul_pos hω ha)
  have hc : 0 < c := Real.cosh_pos _
  have hS : ω*Real.exp b/r = s := by
    dsimp only [r,radiusFromArea,s]
    field_simp [hω.ne',hs.ne',(Real.exp_pos b).ne']
  have hC : Real.sqrt (1+s^2) = c := by
    rw [← Real.cosh_sq', Real.sqrt_sq hc.le]
  have hB : Real.exp b * Real.cosh b = (1+Real.exp (2*b))/2 := by
    rw [Real.cosh_eq, ← mul_div_assoc, mul_add, two_mul, ← Real.exp_add, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, add_comm (Real.exp (b+b))]
  have hE : -r*Real.cosh b*(c-1) + -Real.cosh b*r =
      -ω/2*(c/s)*(1+Real.exp (2*b)) := by
    have hR : r*Real.cosh b = ω*(1+Real.exp (2*b))/(2*s) := by
      dsimp only [r,radiusFromArea,s]
      rw [div_mul_eq_mul_div, mul_assoc, hB]
      ring
    calc
      _ = -(r*Real.cosh b)*c := by ring
      _ = _ := by rw [hR]; ring
  change -(-ω * (c/s) * r) * (oscillatorRadiusDamping ω (r,b) * radiusEndpointWeight t (r,b)) = _
  simp only [oscillatorRadiusDamping,radiusEndpointWeight,ite_eq_left hr,standardOscillatorDensity,
    ite_eq_left ha, hS, hC]
  rw [show -(-ω*(c/s)*r) * ((Real.exp (-r*Real.cosh b*(c-1))/c) *
    (Real.exp (-Real.cosh b*r)*hartmanWatson r t/r)) =
      (ω/s)*(Real.exp (-r*Real.cosh b*(c-1))*Real.exp (-Real.cosh b*r))*hartmanWatson r t by
    field_simp [hc.ne',hr.ne',hs.ne']]
  rw [← Real.exp_add,hE]
  rfl

set_option maxHeartbeats 1000000 in
/-- The probability law on the Hartman–Watson radius and endpoint gives the oscillator
candidate density after a smooth change of the radius into the area and a bounded tilt. -/
private theorem oscillatorMeasure_eq_radiusMap {t ω : ℝ} (ht : 0 < t) (hω : 0 < ω) :
    ((volume.prod volume).withDensity (fun p => ENNReal.ofReal (standardOscillatorDensity t ω p))) =
      ((radiusEndpointMeasure t).withDensity (fun p => ENNReal.ofReal (oscillatorRadiusDamping ω p))).map
        (fun p => (areaFromRadius ω p.2 p.1,p.2)) := by
  let ν : Measure (ℝ × ℝ) := volume.prod volume
  let F : (ℝ × ℝ) → (ℝ × ℝ) := fun p => (areaFromRadius ω p.2 p.1,p.2)
  let K : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (standardOscillatorDensity t ω p)
  let D : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (oscillatorRadiusDamping ω p)
  let W : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (radiusEndpointWeight t p)
  have hF : Measurable F := by have hA := Real.continuous_arsinh.measurable; unfold F areaFromRadius; fun_prop
  have hK : Measurable K := by
    have hH := (measurable_hartmanWatson t).comp (show Measurable (fun p : ℝ × ℝ =>
      ω*Real.exp p.2/Real.sinh (ω*p.1)) by fun_prop)
    unfold K standardOscillatorDensity
    apply Measurable.ennreal_ofReal
    exact (Measurable.mul (by fun_prop) hH).ite (measurableSet_lt measurable_const measurable_fst)
      measurable_const
  have hD : Measurable D := by unfold D oscillatorRadiusDamping; fun_prop
  have hW : Measurable W := (measurable_radiusEndpointWeight t).ennreal_ofReal
  apply Measure.ext_of_lintegral
  intro f hf
  change (∫⁻ p, f p ∂ν.withDensity K) = ∫⁻ p, f p ∂((ν.withDensity W).withDensity D).map F
  rw [lintegral_map hf hF]
  change (∫⁻ p, f p ∂ν.withDensity K) = ∫⁻ p, (f ∘ F) p ∂(ν.withDensity W).withDensity D
  rw [lintegral_withDensity_eq_lintegral_mul _ hK hf,
    lintegral_withDensity_eq_lintegral_mul _ hD (hf.comp hF),
    lintegral_withDensity_eq_lintegral_mul _ hW (hD.mul (hf.comp hF)),
    lintegral_prod_symm _ (hK.mul hf).aemeasurable,
    lintegral_prod_symm _ (hW.mul (hD.mul (hf.comp hF))).aemeasurable]
  apply lintegral_congr_ae
  exact ae_of_all _ fun b => by
    let U := Ioi (0 : ℝ)
    let g := radiusFromArea ω b
    let u : ℝ → ℝ≥0∞ := fun r => W (r,b)*(D (r,b)*f (F (r,b)))
    change (∫⁻ a, K (a,b)*f (a,b)) = ∫⁻ r, u r
    have hL : (fun a => K (a,b)*f (a,b)) = U.indicator (fun a => K (a,b)*f (a,b)) := by
      funext a
      by_cases ha : 0 < a
      · rw [indicator_of_mem ha]
      · rw [indicator_of_notMem ha]
        simp [K,standardOscillatorDensity,ha]
    have hR : u = U.indicator u := by
      funext r
      by_cases hr : 0 < r
      · rw [indicator_of_mem hr]
      · rw [indicator_of_notMem hr]
        simp [u,W,radiusEndpointWeight,hr]
    rw [hL,lintegral_indicator measurableSet_Ioi, hR, lintegral_indicator measurableSet_Ioi]
    conv_rhs => rw [← radiusFromArea_image_Ioi hω b]
    rw [lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn measurableSet_Ioi
      (fun a ha => (radiusFromArea_hasDerivAt hω ha b).hasDerivWithinAt)
      (radiusFromArea_antitone hω b) u]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro a ha
    have hG : F (g a,b) = (a,b) := Prod.ext (areaFromRadius_radiusFromArea hω ha b) rfl
    have hg : 0 ≤ -radiusFromAreaDeriv ω b a := by
      unfold radiusFromAreaDeriv
      have hS := Real.sinh_pos_iff.mpr (mul_pos hω ha)
      rw [neg_mul, neg_mul, neg_neg]
      exact mul_nonneg (mul_nonneg hω.le (div_nonneg (Real.cosh_pos _).le hS.le))
        (radiusFromArea_pos hω ha b).le
    change K (a,b)*f (a,b) = ENNReal.ofReal (-radiusFromAreaDeriv ω b a)*u (g a)
    unfold u W D K
    rw [hG, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul hg,
      ← ENNReal.ofReal_mul (mul_nonneg hg (radiusEndpointWeight_nonneg ht _))]
    congr 1
    congr 1
    symm
    rw [mul_assoc, mul_comm (radiusEndpointWeight t (g a,b))]
    exact oscillatorDensity_changeOfVariables hω ha b

private theorem radiusEndpointMeasure_ae_pos (t : ℝ) :
    ∀ᵐ p ∂radiusEndpointMeasure t, 0 < p.1 := by
  rw [ae_iff]
  have hS : MeasurableSet {p : ℝ × ℝ | ¬ 0 < p.1} := by
    change MeasurableSet {p : ℝ × ℝ | (0 : ℝ) < p.1}ᶜ
    exact (measurableSet_lt measurable_const measurable_fst).compl
  rw [radiusEndpointMeasure, withDensity_apply _ hS]
  calc
    _ = ∫⁻ _ in {p : ℝ × ℝ | ¬ 0 < p.1}, (0 : ℝ≥0∞) := by
      apply setLIntegral_congr_fun hS
      intro p hp
      simp [radiusEndpointWeight, show ¬ 0 < p.1 from hp]
    _ = 0 := lintegral_zero

/-- The oscillator candidate's endpoint marginal is bounded by the unweighted Gaussian law. -/
theorem standardOscillatorDensity_endpoint_le {t ω : ℝ} (ht : 0 < t) (hω : 0 < ω) :
    ((volume.prod volume).withDensity (fun p => ENNReal.ofReal (standardOscillatorDensity t ω p))).map
      Prod.snd ≤ gaussianReal 0 t.toNNReal := by
  let F : ℝ × ℝ → ℝ × ℝ := fun p => (areaFromRadius ω p.2 p.1,p.2)
  have hF : Measurable F := by
    have hA := Real.continuous_arsinh.measurable
    unfold F areaFromRadius
    fun_prop
  rw [oscillatorMeasure_eq_radiusMap ht hω]
  change (((radiusEndpointMeasure t).withDensity _).map F).map Prod.snd ≤ _
  rw [Measure.map_map measurable_snd hF]
  change ((radiusEndpointMeasure t).withDensity _).map Prod.snd ≤ _
  rw [← radiusEndpointMeasure_map_snd ht]
  apply Measure.map_mono _ measurable_snd
  have hLe : (radiusEndpointMeasure t).withDensity
      (fun p => ENNReal.ofReal (oscillatorRadiusDamping ω p)) ≤
      (radiusEndpointMeasure t).withDensity 1 := by
    apply withDensity_mono
    filter_upwards [radiusEndpointMeasure_ae_pos t] with p hp
    rcases p with ⟨r,b⟩
    simpa using ENNReal.ofReal_le_ofReal (oscillatorRadiusDamping_le_one (ω := ω) (b := b) hp.le)
  simpa only [withDensity_one] using hLe

private theorem radiusEndpointMeasure_tendsto_small_radius (R : ℝ) :
    Tendsto (fun t => (radiusEndpointMeasure t).real {p | p.1 ≤ R}) (𝓝[>] 0) (𝓝 0) := by
  have hC : 0 < (Real.arcosh 2)^2 / 4 := by
    have hA := Real.arcosh_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  have hExp : Tendsto (fun t : ℝ => Real.exp (-(Real.arcosh 2)^2/(4*t))) (𝓝[>] 0) (𝓝 0) := by
    convert Real.tendsto_exp_atBot.comp
      ((tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop_of_neg (neg_lt_zero.mpr hC)) using 1
    ext t
    simp only [Function.comp_apply]
    ring
  have hBound := (hExp.mul_const (Real.sqrt 2)).const_mul (Real.exp R)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ (by simpa using hBound)
  filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)] with t ht
  have hLe := ENNReal.toReal_mono ENNReal.ofReal_ne_top (radiusEndpointMeasure_radius_le ht R)
  simpa [Measure.real, ENNReal.toReal_ofReal (by positivity :
    0 ≤ Real.exp R * (Real.exp (-(Real.arcosh 2)^2/(4*t)) * Real.sqrt 2))] using hLe

private theorem radiusEndpointMeasure_tendsto_large_endpoint {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t => (radiusEndpointMeasure t).real {p | δ ≤ |p.2|}) (𝓝[>] 0) (𝓝 0) := by
  have hBound : Tendsto (fun t : ℝ => t / δ^2) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using h.div_const (δ^2)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hBound
  filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)] with t ht
  let S : Set ℝ := {b | δ ≤ |b|}
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  have hCheb := meas_ge_le_variance_div_sq (memLp_id_gaussianReal (μ := 0) (v := t.toNNReal) 2) hδ
  simp only [id_eq, integral_id_gaussianReal, sub_zero, variance_id_gaussianReal,
    Real.coe_toNNReal _ ht.le] at hCheb
  change (radiusEndpointMeasure t).real (Prod.snd ⁻¹' S) ≤ t / δ^2
  rw [Measure.real, ← Measure.map_apply measurable_snd hS, radiusEndpointMeasure_map_snd ht]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hCheb).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg ht.le (sq_nonneg _)))

private theorem oscillatorRadiusDamping_eq_inverse {ω r b : ℝ} (hr : 0 < r) :
    oscillatorRadiusDamping ω (r,b) =
      Real.exp (-Real.cosh b * (ω * Real.exp b)^2 * r⁻¹ /
        (Real.sqrt (1 + (ω * Real.exp b * r⁻¹)^2) + 1)) /
        Real.sqrt (1 + (ω * Real.exp b * r⁻¹)^2) := by
  let c := Real.sqrt (1 + (ω * Real.exp b * r⁻¹)^2)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hSquare : c^2 = 1 + (ω * Real.exp b * r⁻¹)^2 := Real.sq_sqrt (by positivity)
  have hR : r * (c - 1) = (ω * Real.exp b)^2 * r⁻¹ / (c + 1) := by
    apply (eq_div_iff (by positivity : c + 1 ≠ 0)).mpr
    calc
      r * (c - 1) * (c + 1) = r * (c^2 - 1) := by ring
      _ = (ω * Real.exp b)^2 * r⁻¹ := by rw [hSquare, add_sub_cancel_left]; field_simp
  change Real.exp (-r * Real.cosh b * (c-1))/c =
    Real.exp (-Real.cosh b * (ω * Real.exp b)^2 * r⁻¹/(c+1))/c
  rw [show -r * Real.cosh b * (c-1) = -Real.cosh b * (r*(c-1)) by ring, hR, mul_div_assoc]
  ring_nf

/-- The candidate oscillator measures have the point mass at zero as their weak initial value. -/
theorem standardOscillatorDensity_tendsto_initial {ω : ℝ} (hω : 0 < ω)
    (f : BoundedContinuousFunction (ℝ × ℝ) ℝ) :
    Tendsto (fun t => ∫ p, f p ∂(volume.prod volume).withDensity
      (fun p => ENNReal.ofReal (standardOscillatorDensity t ω p))) (𝓝[>] 0) (𝓝 (f (0,0))) := by
  let F : (ℝ × ℝ) → (ℝ × ℝ) := fun p => (areaFromRadius ω p.2 p.1,p.2)
  let D := oscillatorRadiusDamping ω
  let c : (ℝ × ℝ) → ℝ := fun p => Real.sqrt (1 + (ω * Real.exp p.2 * p.1)^2)
  let J : (ℝ × ℝ) → ℝ := fun p =>
    (Real.exp (-Real.cosh p.2 * (ω * Real.exp p.2)^2 * p.1 / (c p + 1)) / c p) *
      f (Real.arsinh (ω * Real.exp p.2 * p.1) / ω, p.2)
  have hF : Measurable F := by
    have hA := Real.continuous_arsinh.measurable
    unfold F areaFromRadius
    fun_prop
  have hD : Measurable D := by unfold D oscillatorRadiusDamping; fun_prop
  have hJ : ContinuousAt J (0,0) := by
    have hA := Real.continuous_arsinh
    have hC : ContinuousAt c (0,0) := by unfold c; fun_prop
    have hc : c (0,0) = 1 := by simp [c]
    have hc₁ : c (0,0) + 1 ≠ 0 := by norm_num [hc]
    have hc₂ : c (0,0) ≠ 0 := by simp [hc]
    have hF := f.continuous
    unfold J
    fun_prop
  have hJ₀ : J (0,0) = f (0,0) := by simp [J,c]
  have hJF (p : ℝ × ℝ) (hp : 0 < p.1) : J (p.1⁻¹,p.2) = D p * f (F p) := by
    rcases p with ⟨r,b⟩
    simp only [J, c, D, F, areaFromRadius, div_eq_mul_inv] at *
    have he := oscillatorRadiusDamping_eq_inverse (ω := ω) (b := b) hp
    rw [div_eq_mul_inv, div_eq_mul_inv] at he
    rw [he]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hLocal⟩ := Metric.continuousAt_iff.mp hJ (ε/2) (half_pos hε)
  let R := max 1 (δ⁻¹)
  let B : Set (ℝ × ℝ) := {p | p.1 ≤ R} ∪ {p | δ ≤ |p.2|}
  have hB : MeasurableSet B :=
    (measurableSet_le measurable_fst measurable_const).union
      (measurableSet_le measurable_const (continuous_abs.measurable.comp measurable_snd))
  have hMass : Tendsto (fun t => (radiusEndpointMeasure t).real B) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun t => measureReal_union_le _ _) ?_
    simpa using (radiusEndpointMeasure_tendsto_small_radius R).add
      (radiusEndpointMeasure_tendsto_large_endpoint hδ)
  have hSmall := (tendsto_order.1 (show Tendsto (fun t => (2*‖f‖) *
      (radiusEndpointMeasure t).real B) (𝓝[>] 0) (𝓝 0) by simpa using hMass.const_mul (2*‖f‖))).2
    _ (half_pos hε)
  filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0), hSmall] with t ht hSmall
  let μ := radiusEndpointMeasure t
  have : IsProbabilityMeasure μ := radiusEndpointMeasure_isProbabilityMeasure ht
  let Q : (ℝ × ℝ) → ℝ := fun p => D p * f (F p)
  have hSupport : ∀ᵐ p ∂μ, 0 < p.1 := radiusEndpointMeasure_ae_pos t
  have hQ : ∀ᵐ p ∂μ, ‖Q p‖ ≤ ‖f‖ := by
    filter_upwards [hSupport] with p hp
    rcases p with ⟨r,b⟩
    change ‖D (r,b) * f (F (r,b))‖ ≤ ‖f‖
    rw [norm_mul, Real.norm_eq_abs (D _), abs_of_nonneg oscillatorRadiusDamping_nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) (oscillatorRadiusDamping_le_one hp.le)).trans
      (f.norm_coe_le_norm _)
  have hInt : Integrable Q μ := Integrable.of_bound
    (hD.mul (f.continuous.measurable.comp hF)).aestronglyMeasurable _ hQ
  have hIntDiff : Integrable (fun p => Q p - f (0,0)) μ := hInt.sub (integrable_const _)
  have hEval : (∫ p, f p ∂(volume.prod volume).withDensity
      (fun p => ENNReal.ofReal (standardOscillatorDensity t ω p))) = ∫ p, Q p ∂μ := by
    rw [oscillatorMeasure_eq_radiusMap ht hω, integral_map hF.aemeasurable f.continuous.measurable.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hD.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact ae_of_all _ fun ⟨r,b⟩ => by
      simp only [ENNReal.toReal_ofReal oscillatorRadiusDamping_nonneg, smul_eq_mul, Q, F, D]
  have hGood : ∀ᵐ p ∂μ.restrict Bᶜ, ‖Q p - f (0,0)‖ ≤ ε/2 := by
    filter_upwards [ae_restrict_mem (μ := μ) hB.compl] with p hp
    have hR : R < p.1 := lt_of_not_ge fun h => hp (Or.inl h)
    have hb : |p.2| < δ := lt_of_not_ge fun h => hp (Or.inr h)
    have hr : 0 < p.1 := (zero_lt_one.trans_le (le_max_left _ _)).trans hR
    have hDist : dist (p.1⁻¹,p.2) (0,0) < δ := by
      change dist (p.1⁻¹,p.2) 0 < δ
      rw [dist_zero_right]
      change max ‖p.1⁻¹‖ ‖p.2‖ < δ
      rw [max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le)]
      exact ⟨(inv_lt_comm₀ hr hδ).mpr ((le_max_right _ _).trans_lt hR), hb⟩
    have h := (hLocal hDist).le
    rw [hJF _ hr, hJ₀, dist_eq_norm] at h
    exact h
  have hBad : ∀ᵐ p ∂μ.restrict B, ‖Q p - f (0,0)‖ ≤ 2*‖f‖ := by
    filter_upwards [ae_restrict_of_ae hQ (s := B)] with p hp
    exact (norm_sub_le _ _).trans (by linarith [f.norm_coe_le_norm (0,0)])
  rw [hEval, dist_eq_norm, ← show (∫ _ : ℝ × ℝ, f (0,0) ∂μ) = f (0,0) by simp,
    ← integral_sub hInt (integrable_const _), ← integral_add_compl hB hIntDiff]
  calc
    _ ≤ ‖∫ p in B, (Q p - f (0,0)) ∂μ‖ + ‖∫ p in Bᶜ, (Q p - f (0,0)) ∂μ‖ := norm_add_le _ _
    _ ≤ (2*‖f‖) * μ.real B + (ε/2) * μ.real Bᶜ := add_le_add
      (norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top _ _) hBad)
      (norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top _ _) hGood)
    _ < ε := by
      have h := mul_le_of_le_one_right (half_pos hε).le (measureReal_le_one (μ := μ) (s := Bᶜ))
      linarith [show (2*‖f‖) * μ.real B < ε/2 from hSmall]

/-- The oscillator density has zero trace at the boundary of the positive area half-line. -/
theorem standardOscillatorDensity_tendsto_area_zero {ω t : ℝ} (hω : 0 < ω) (ht : 0 < t)
    (b : ℝ) : Tendsto (fun a => standardOscillatorDensity t ω (a,b)) (𝓝[>] 0) (𝓝 0) := by
  let r := radiusFromArea ω b
  have hS : Tendsto (fun a : ℝ => Real.sinh (ω*a)) (𝓝[>] 0) (𝓝[>] 0) := by
    have hC : ContinuousAt (fun a : ℝ => Real.sinh (ω*a)) 0 := by fun_prop
    refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
    · simpa using hC.tendsto.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)] with a ha
      exact Real.sinh_pos_iff.mpr (mul_pos hω ha)
  have hR : Tendsto r (𝓝[>] 0) atTop := by
    change Tendsto (fun a => ω * Real.exp b / Real.sinh (ω*a)) (𝓝[>] 0) atTop
    simpa only [div_eq_mul_inv, Function.comp_apply] using
      (tendsto_inv_nhdsGT_zero.comp hS).const_mul_atTop (mul_pos hω (Real.exp_pos b))
  obtain ⟨C,hC,hBound⟩ := hartmanWatson_large_bound ht
  have hDecay : Tendsto (fun a => (C * Real.exp (-b)) * (r a ^ 2 * Real.exp (-r a)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hR).const_mul
      (C * Real.exp (-b))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hDecay
  filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)] with a ha
  have ha' : 0 < a := ha
  have hs : 0 < Real.sinh (ω*a) := Real.sinh_pos_iff.mpr (mul_pos hω ha')
  have hRpos : 0 < r a := radiusFromArea_pos hω ha' b
  have hE : Real.exp (-ω / 2 * (Real.cosh (ω * a) / Real.sinh (ω * a)) *
      (1 + Real.exp (2*b))) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hω.le) (by norm_num))
      (div_nonneg (Real.cosh_pos _).le hs.le)) (by positivity)
  rw [Real.norm_eq_abs, standardOscillatorDensity, ite_eq_left ha', abs_mul, abs_mul,
    abs_of_nonneg (div_nonneg hω.le hs.le), abs_of_nonneg (Real.exp_pos _).le]
  change _ * _ * |hartmanWatson (r a) t| ≤ _
  calc
    _ ≤ (ω / Real.sinh (ω*a)) * 1 * (C * r a * Real.exp (-r a)) := by gcongr; exact hBound _ hRpos.le
    _ = _ := by
      have hEq : ω / Real.sinh (ω*a) = Real.exp (-b) * r a := by
        dsimp only [r, radiusFromArea]
        have hExp : Real.exp (-b) * Real.exp b = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        calc
          _ = (Real.exp (-b) * Real.exp b) * (ω / Real.sinh (ω*a)) := by rw [hExp, one_mul]
          _ = _ := by ring
      rw [hEq]
      ring

/-- The area Laplace tilt and oscillator killing both have full mass at initial time. -/
theorem standardOscillatorPath_tendsto_laplaceMass (ω : ℝ) {lam : ℝ} (hLam : 0 ≤ lam) :
    Tendsto (fun t => ∫ η, Real.exp (-lam * pathArea t ((2 : ℝ) • η) -
        ω^2/2 * quadraticArea t ((2 : ℝ) • η)) ∂wienerLaw t 1) (𝓝[>] 0) (𝓝 1) := by
  let P := wienerLaw 1 1
  have : IsProbabilityMeasure P := by unfold P wienerLaw; infer_instance
  let S : ℝ → Profile → Profile := fun t η => Real.sqrt t • η
  let G : ℝ → Profile → ℝ := fun t η => Real.exp (-lam * pathArea t ((2 : ℝ) • η) -
    ω^2/2 * quadraticArea t ((2 : ℝ) • η))
  have hP (t : ℝ) (ht : 0 < t) : P.map (S t) = wienerLaw t 1 := by
    dsimp only [P, S, wienerLaw]
    rw [wienerMeasure_map_smul, Real.sq_sqrt ht.le]
    simp
  have hG (t : ℝ) : Measurable (G t) := by
    have hA := continuous_pathArea t
    have hQ := continuous_quadraticArea t
    unfold G
    fun_prop
  have hS (t : ℝ) : Measurable (S t) := measurable_const_smul _
  have hArea (t : ℝ) (η : Profile) : pathArea t η = t * pathArea 1 η := by
    simp only [pathArea, one_mul]
  have hQuad (t : ℝ) (η : Profile) : quadraticArea t η = t * quadraticArea 1 η := by
    simp only [quadraticArea, quadraticAreaAt, one_mul]
  have hLim : Tendsto (fun t => ∫ η, G t (S t η) ∂P) (𝓝[>] 0) (𝓝 (∫ _ : Profile, (1 : ℝ) ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    · exact Eventually.of_forall fun t => ((hG t).comp (hS t)).aestronglyMeasurable
    · filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)] with t ht
      exact ae_of_all _ fun η => by
        unfold G
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_one_iff.mpr
        have ht' : 0 ≤ t := ht.le
        have hA : 0 ≤ pathArea t ((2 : ℝ) • S t η) :=
          mul_nonneg ht' (integral_nonneg fun _ => (Real.exp_pos _).le)
        have hQ : 0 ≤ quadraticArea t ((2 : ℝ) • S t η) := by
          unfold quadraticArea quadraticAreaAt
          exact mul_nonneg ht' (intervalIntegral.integral_nonneg (by simp) fun _ _ => (Real.exp_pos _).le)
        exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hLam) hA).trans
          (mul_nonneg (by positivity) hQ))
    · exact integrable_const _
    · exact ae_of_all _ fun η => by
        have hA := continuous_pathArea 1
        have hQ := continuous_quadraticArea 1
        have hC : Continuous (fun t => G t (S t η)) := by
          have he : (fun t => G t (S t η)) = fun t =>
              Real.exp (-lam * (t * pathArea 1 ((2 : ℝ) • S t η)) -
                ω^2/2 * (t * quadraticArea 1 ((2 : ℝ) • S t η))) := by
            funext t
            unfold G
            rw [hArea t, hQuad t]
          rw [he]
          unfold S
          fun_prop
        have h0 : G 0 (S 0 η) = 1 := by simp [G, hArea 0, hQuad 0]
        simpa only [h0] using hC.continuousAt.tendsto.mono_left
          (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hEq : (fun t => ∫ η, G t (S t η) ∂P) =ᶠ[𝓝[>] 0]
      (fun t => ∫ η, G t η ∂wienerLaw t 1) := by
    filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)] with t ht
    rw [← hP t ht, integral_map (hS t).aemeasurable (hG t).aestronglyMeasurable]
  have hOne : (∫ _ : Profile, (1 : ℝ) ∂P) = 1 := by simp
  simpa only [hOne, G] using hLim.congr' hEq

end KPZJT.Geometry
