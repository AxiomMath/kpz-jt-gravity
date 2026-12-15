import KPZJT.Proofs.GeometryHartmanWatsonContour
import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder
import TauCeti.Analysis.CompletelyMonotone.Composition
import TauCeti.Analysis.CompletelyMonotone.Power
import Mathlib.Analysis.SpecialFunctions.Arsinh

noncomputable section

open Set Filter MeasureTheory TauCeti
open scoped Topology ENNReal NNReal ContDiff

namespace KPZJT.Geometry

private def arcoshSquare (s : ℝ) := Real.arcosh (s+2)^2

private def arcoshDerivativeKernel (s : ℝ) (u : unitInterval) : ℝ :=
  (s+3)^(-(1/2 : ℝ)) * (2+(s+1)*(u : ℝ)^2)^(-(1/2 : ℝ))

private theorem arcosh_asinh {x : ℝ} (hx : 0 ≤ x) :
    Real.arcosh (1+x) = 2 * Real.arsinh (Real.sqrt (x/2)) := by
  have hY : 0 ≤ Real.arsinh (Real.sqrt (x/2)) := Real.arsinh_nonneg_iff.mpr (Real.sqrt_nonneg _)
  have hS := Real.sinh_arsinh (Real.sqrt (x/2))
  have hC : Real.cosh (2 * Real.arsinh (Real.sqrt (x/2))) = 1+x := by
    rw [two_mul, Real.cosh_add, ← pow_two, ← pow_two, Real.cosh_sq', hS,
      Real.sq_sqrt (div_nonneg hx two_pos.le)]
    ring
  rw [← hC, Real.arcosh_cosh (mul_nonneg two_pos.le hY)]

private theorem integral_arcoshDerivativeFactor {x : ℝ} (hx : 0 < x) :
    (∫ u : unitInterval, (2+x*(u : ℝ)^2)^(-(1/2 : ℝ))) =
      Real.arsinh (Real.sqrt (x/2)) / Real.sqrt x := by
  let k := Real.sqrt (x/2)
  have hk : 0 < k := Real.sqrt_pos.mpr (div_pos hx two_pos)
  have hK : k^2 = x/2 := Real.sq_sqrt (div_nonneg hx.le two_pos.le)
  let f : ℝ → ℝ := fun u => (2+x*u^2)^(-(1/2 : ℝ))
  let F : ℝ → ℝ := fun u => Real.arsinh (k*u) / Real.sqrt x
  have hf (u : ℝ) : f u = (Real.sqrt (2+x*u^2))⁻¹ := by
    unfold f
    rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
  have hDif (u : ℝ) : HasDerivAt F (f u) u := by
    have h0 := ((Real.hasDerivAt_arsinh (k*u)).comp u ((hasDerivAt_id u).const_mul k)).div_const
      (Real.sqrt x)
    refine h0.congr_deriv ?_
    rw [mul_one]
    change (Real.sqrt (1+(k*u)^2))⁻¹*k/Real.sqrt x = f u
    rw [hf, mul_pow, hK, show 2+x*u^2 = 2*(1+(x/2)*u^2) by ring,
      Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
    change _ * Real.sqrt (x/2) / Real.sqrt x = _
    rw [Real.sqrt_div hx.le]
    field_simp [show Real.sqrt x ≠ 0 from (Real.sqrt_pos.mpr hx).ne',
      show Real.sqrt (1 + (x/2)*u^2) ≠ 0 from (Real.sqrt_pos.mpr (by positivity)).ne']
  have hC : Continuous f := by
    rw [funext hf]
    have hS : Continuous (fun u : ℝ => Real.sqrt (2+x*u^2)) := by fun_prop
    exact hS.inv₀ (fun u => (Real.sqrt_pos.mpr (show 0 < 2 + x*u^2 by positivity)).ne')
  change (∫ u : Icc (0 : ℝ) 1, f u.val) = _
  rw [integral_subtype measurableSet_Icc f, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  change (∫ u in (0 : ℝ)..1, f u) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hDif u) (hC.intervalIntegrable _ _)]
  simp [F,k,Real.arsinh_zero]

private theorem arcoshSquare_deriv_eq (s : ℝ) (hs : 0 ≤ s) :
    deriv arcoshSquare s = 4 * ∫ u, arcoshDerivativeKernel s u := by
  let x := s+1
  have hx : 0 < x := by dsimp [x]; linarith
  have ha : 1 < s+2 := by linarith
  have hd := (((Real.hasDerivAt_arcosh ha).comp s ((hasDerivAt_id s).add_const 2)).pow 2).deriv
  change deriv arcoshSquare s = (2 : ℝ) * Real.arcosh (s+2)^(2-1) *
    ((Real.sqrt ((s+2)^2-1))⁻¹ * 1) at hd
  rw [hd, show s+2 = 1+x by dsimp only [x]; ring, arcosh_asinh hx.le]
  simp only [pow_one, Nat.cast_ofNat, mul_one]
  rw [show (1+x)^2-1 = x*(x+2) by ring, Real.sqrt_mul hx.le]
  change _ = 4 * ∫ u : unitInterval,
    (s+3)^(-(1/2 : ℝ)) * (2+x*(u : ℝ)^2)^(-(1/2 : ℝ))
  rw [integral_const_mul, integral_arcoshDerivativeFactor hx,
    show s+3 = x+2 by dsimp only [x]; ring,
    Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  ring

private theorem arcoshDerivativeKernel_slice_smooth (s : ℝ) (hs : 0 ≤ s) :
    Continuous (arcoshDerivativeKernel s) := by
  unfold arcoshDerivativeKernel
  have h (u : unitInterval) : 0 ≤ 2+(s+1)*(u : ℝ)^2 := by positivity
  simp only [Real.rpow_neg (h _), ← Real.sqrt_eq_rpow]
  have hS : Continuous (fun u : unitInterval => Real.sqrt (2+(s+1)*(u : ℝ)^2)) := by fun_prop
  exact (hS.inv₀ (fun u => (Real.sqrt_pos.mpr (show 0 < 2+(s+1)*(u : ℝ)^2 by
    positivity)).ne')).const_mul _

private theorem arcoshDerivativeKernel_CMonotone (u : unitInterval) :
    IsContinuousCompletelyMonotoneOnIoi (fun s => arcoshDerivativeKernel s u) := by
  have hBase := isCompletelyMonotoneOnIoi_rpow_neg (s := (1/2 : ℝ)) (by norm_num)
  have h₁ := hBase.comp_isBernsteinFunction
    (isBernsteinFunction_affine (c := 3) (d := 1) (by norm_num) (by norm_num))
    (fun s hs => by change 0 < (3 : ℝ) + 1*s; positivity)
  have h₂ := hBase.comp_isBernsteinFunction
    (isBernsteinFunction_affine (c := 2+(u : ℝ)^2) (d := (u : ℝ)^2) (by positivity)
      (sq_nonneg _)) (fun s hs => by change 0 < 2+(u : ℝ)^2+(u : ℝ)^2*s; positivity)
  refine isContinuousCompletelyMonotoneOnIoi_iff.mpr ⟨?_,?_⟩
  · intro s hs
    exact (show ContinuousAt (fun t => arcoshDerivativeKernel t u) s by
      unfold arcoshDerivativeKernel
      have h : 0 ≤ s := hs
      fun_prop (disch := positivity)).continuousWithinAt
  · refine (h₁.mul h₂).congr (fun s hs => ?_)
    unfold arcoshDerivativeKernel
    simp only [Function.comp_apply, one_mul, Pi.mul_apply]
    rw [show 3+s = s+3 by ring, show 2+(u : ℝ)^2 + (u : ℝ)^2*s = 2+(s+1)*(u : ℝ)^2 by ring]

private theorem arcoshDerivativeKernel_diff_continuous (l : List ℝ)
    (hl : ∀ h ∈ l, 0 ≤ h) (s : ℝ) (hs : 0 ≤ s) :
    Continuous (fun u => fwdDiffList l (fun q => arcoshDerivativeKernel q u) s) := by
  induction l generalizing s with
  | nil => exact arcoshDerivativeKernel_slice_smooth s hs
  | cons h l ih =>
      have hH : 0 ≤ h := hl h (by simp)
      have hL : ∀ k ∈ l, 0 ≤ k := fun k hk => hl k (List.mem_cons_of_mem h hk)
      simp only [fwdDiffList_cons, fwdDiff]
      exact (ih hL (s+h) (add_nonneg hs hH)).sub (ih hL s hs)

private theorem fwdDiffList_arcoshDerivativeKernel_integral (l : List ℝ)
    (hl : ∀ h ∈ l, 0 ≤ h) (s : ℝ) (hs : 0 ≤ s) :
    fwdDiffList l (fun s => ∫ u, arcoshDerivativeKernel s u) s =
      ∫ u, fwdDiffList l (fun s => arcoshDerivativeKernel s u) s := by
  induction l generalizing s with
  | nil => rfl
  | cons h l ih =>
      have hH : 0 ≤ h := hl h (by simp)
      have hL : ∀ k ∈ l, 0 ≤ k := fun k hk => hl k (List.mem_cons_of_mem h hk)
      have hI (q : ℝ) (hq : 0 ≤ q) : Integrable (fun u =>
          fwdDiffList l (fun s => arcoshDerivativeKernel s u) q) :=
        (arcoshDerivativeKernel_diff_continuous l hL q hq).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      simp only [fwdDiffList_cons, fwdDiff]
      rw [ih hL (s+h) (add_nonneg hs hH), ih hL s hs, ← integral_sub (hI (s+h) (add_nonneg hs hH)) (hI s hs)]

private theorem arcoshSquare_derivative_finiteDifference :
    IsDifferenceCompletelyMonotone (deriv arcoshSquare) := by
  have h : IsDifferenceCompletelyMonotone (fun s => ∫ u, arcoshDerivativeKernel s u) := by
    rw [isDifferenceCompletelyMonotone_iff]
    intro l hl s hs
    rw [fwdDiffList_arcoshDerivativeKernel_integral l hl s hs, ← integral_const_mul]
    exact integral_nonneg fun u =>
      (isDifferenceCompletelyMonotone_iff.mp (arcoshDerivativeKernel_CMonotone u).isDifferenceCompletelyMonotone)
        l hl s hs
  exact (h.const_mul (by norm_num : (0 : ℝ) ≤ 4)).congr arcoshSquare_deriv_eq

private theorem arcoshSquare_isBernstein : IsBernsteinFunction arcoshSquare := by
  have hC : ContDiffOn ℝ ∞ arcoshSquare (Ioi (-1 : ℝ)) := by
    unfold arcoshSquare
    refine (Real.contDiffOn_arcosh.comp (by fun_prop : ContDiffOn ℝ ∞ (fun s : ℝ => s+2)
      (Ioi (-1))) ?_).pow 2
    intro s hs
    change 1 < s+2
    linarith [mem_Ioi.mp hs]
  have hS : Ici (0 : ℝ) ⊆ Ioi (-1 : ℝ) := fun s hs => by
    change (-1 : ℝ) < s
    linarith [mem_Ici.mp hs]
  refine isBernsteinFunction_iff.mpr ⟨hC.continuousOn.mono hS,
    hC.mono (Ioi_subset_Ioi (by norm_num)), fun s _ => sq_nonneg _, ?_⟩
  exact (arcoshSquare_derivative_finiteDifference.isCompletelyMonotone
    ((hC.deriv_of_isOpen isOpen_Ioi (by simp)).mono hS)).isCompletelyMonotoneOnIoi

private def shiftedHartmanWatsonLaplace (t s : ℝ) : ℝ :=
  Real.exp (-arcoshSquare s/(2*t)) / Real.sqrt (2*Real.pi*t)

private theorem shiftedHartmanWatsonLaplace_completelyMonotone {t : ℝ} (ht : 0 < t) :
    IsContinuousCompletelyMonotoneOnIoi (shiftedHartmanWatsonLaplace t) := by
  have h := arcoshSquare_isBernstein.isContinuousCompletelyMonotoneOnIoi_exp_neg_mul
    (inv_nonneg.mpr (mul_nonneg two_pos.le ht.le))
  refine (h.smul (c := (Real.sqrt (2*Real.pi*t))⁻¹) (inv_nonneg.mpr (Real.sqrt_nonneg _))).congr ?_
  intro s hs
  dsimp only [shiftedHartmanWatsonLaplace, Pi.smul_apply, smul_eq_mul]
  rw [show -(2*t)⁻¹ * arcoshSquare s = -arcoshSquare s/(2*t) by ring]
  ring

private def positiveRayMeasure : Measure ℝ := volume.restrict (Ioi 0)

private def positivePartMeasure (f : ℝ → ℝ) : Measure ℝ :=
  positiveRayMeasure.withDensity (fun r => ENNReal.ofReal (f r))

private def positivePartLaplaceMeasure (f : ℝ → ℝ) : Measure ℝ≥0 :=
  (positivePartMeasure f).map Real.toNNReal

private theorem positivePartMeasure_isFinite {f : ℝ → ℝ} (hf : Integrable f positiveRayMeasure) :
    IsFiniteMeasure (positivePartMeasure f) := by
  have hPos : Integrable (fun r => max (f r) 0) positiveRayMeasure := hf.sup
    (integrable_zero ℝ ℝ positiveRayMeasure)
  have hN : 0 ≤ᵐ[positiveRayMeasure] (fun r => max (f r) 0) := ae_of_all _ fun _ => le_max_right _ _
  refine ⟨?_⟩
  rw [positivePartMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hEq (r : ℝ) : ENNReal.ofReal (f r) = ENNReal.ofReal (max (f r) 0) := by
    rcases le_or_gt (f r) 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_eq_zero.mpr h, ENNReal.ofReal_zero]
    · rw [max_eq_left h.le]
  simp_rw [hEq]
  exact (hasFiniteIntegral_iff_ofReal hN).mp hPos.2

private theorem positivePartLaplaceMeasure_laplace {f : ℝ → ℝ} (hf : Measurable f) (s : ℝ) :
    laplaceTransform (positivePartLaplaceMeasure f) s =
      ∫ r, max (f r) 0 * Real.exp (-s*r) ∂positiveRayMeasure := by
  rw [laplaceTransform_apply, positivePartLaplaceMeasure,
    integral_map measurable_real_toNNReal.aemeasurable (by fun_prop)]
  have hD : (fun r => ENNReal.ofReal (f r)) = (fun r => ((f r).toNNReal : ℝ≥0∞)) := by
    funext r
    rfl
  rw [positivePartMeasure, hD,
    integral_withDensity_eq_integral_smul hf.real_toNNReal]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
  simp only [Real.coe_toNNReal', NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (mem_Ioi.mp hr).le,
    neg_mul]

private theorem positivePartLaplaceMeasure_laplace_sub {f : ℝ → ℝ} (hf : Measurable f)
    (hI : Integrable f positiveRayMeasure) {s : ℝ} (hs : 0 ≤ s) :
    laplaceTransform (positivePartLaplaceMeasure f) s -
      laplaceTransform (positivePartLaplaceMeasure (fun r => -f r)) s =
      ∫ r, Real.exp (-s*r) * f r ∂positiveRayMeasure := by
  have hT (k : ℝ → ℝ) (hk : Measurable k) (hi : Integrable k positiveRayMeasure) :
      Integrable (fun r => k r * Real.exp (-s*r)) positiveRayMeasure := by
    refine hi.norm.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    rw [norm_mul,Real.norm_eq_abs (Real.exp _), abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (mem_Ioi.mp hr).le))
  have hFneg : Measurable (fun r => -f r) := hf.neg
  have h0 : Integrable (fun _ : ℝ => (0 : ℝ)) positiveRayMeasure :=
    integrable_zero ℝ ℝ positiveRayMeasure
  rw [positivePartLaplaceMeasure_laplace hf, positivePartLaplaceMeasure_laplace hFneg,
    ← integral_sub (hT _ (hf.max measurable_const) (hI.sup h0))
      (hT _ (hFneg.max measurable_const) (hI.neg.sup h0))]
  apply integral_congr_ae
  refine ae_of_all _ fun r => ?_
  change max (f r) 0 * Real.exp (-s*r) - max (-f r) 0 * Real.exp (-s*r) = _
  rcases le_or_gt 0 (f r) with h | h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),zero_mul,sub_zero,mul_comm]
  · rw [max_eq_right h.le,max_eq_left (neg_nonneg.mpr h.le),zero_mul,zero_sub,neg_mul,neg_neg,mul_comm]

set_option maxHeartbeats 650000 in
private theorem nonneg_of_laplace_representation {f : ℝ → ℝ} (hf : Measurable f)
    (hI : Integrable f positiveRayMeasure) (hC : ContinuousOn f (Ioi 0)) {ν : Measure ℝ≥0}
    [IsFiniteMeasure ν] (hLap : ∀ s ≥ 0, (∫ r, Real.exp (-s*r) * f r ∂positiveRayMeasure) =
      laplaceTransform ν s) (r : ℝ) (hr : 0 < r) : 0 ≤ f r := by
  let νP := positivePartLaplaceMeasure f
  let νM := positivePartLaplaceMeasure (fun r => -f r)
  have : IsFiniteMeasure (positivePartMeasure f) := positivePartMeasure_isFinite hI
  have : IsFiniteMeasure (positivePartMeasure (fun r => -f r)) := positivePartMeasure_isFinite hI.neg
  have : IsFiniteMeasure νP := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure νM := Measure.isFiniteMeasure_map _ _
  have hν : νP = ν + νM := by
    refine Measure.ext_of_forall_laplaceTransform_natCast_eq fun n => ?_
    have hs : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have h1 := positivePartLaplaceMeasure_laplace_sub hf hI hs
    rw [hLap _ hs] at h1
    rw [laplaceTransform_add_measure _ _ (integrable_exp_neg_mul _ hs) (integrable_exp_neg_mul _ hs)]
    exact sub_eq_iff_eq_add.mp h1
  let S : Set ℝ≥0 := {q | f (q : ℝ) < 0}
  let N := Real.toNNReal ⁻¹' S
  have hS : MeasurableSet S := measurableSet_lt (hf.comp measurable_coe_nnreal_real) measurable_const
  have hN : MeasurableSet N := measurable_real_toNNReal hS
  have hNS : ∀ᵐ r ∂positiveRayMeasure.restrict N, f r < 0 := by
    rw [ae_restrict_iff' hN]
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx hX
    have h : f (x.toNNReal : ℝ) < 0 := hX
    rwa [Real.coe_toNNReal _ (mem_Ioi.mp hx).le] at h
  have hP : νP S = 0 := by
    change positivePartLaplaceMeasure f S = 0
    rw [positivePartLaplaceMeasure, Measure.map_apply measurable_real_toNNReal hS,
      positivePartMeasure, withDensity_apply _ hN, lintegral_eq_zero_iff hf.ennreal_ofReal]
    exact hNS.mono fun x hx => ENNReal.ofReal_eq_zero.mpr hx.le
  have hM : νM S = 0 := by
    rw [hν,Measure.add_apply, add_eq_zero] at hP
    exact hP.2
  change positivePartLaplaceMeasure (fun r => -f r) S = 0 at hM
  rw [positivePartLaplaceMeasure, Measure.map_apply measurable_real_toNNReal hS,
    positivePartMeasure, withDensity_apply _ hN] at hM
  have hfNeg : Measurable (fun r => ENNReal.ofReal (-f r)) := hf.neg.ennreal_ofReal
  rw [lintegral_eq_zero_iff hfNeg] at hM
  have hNull : positiveRayMeasure N = 0 := by
    have hFalse : ∀ᵐ _ ∂(positiveRayMeasure.restrict N), False := by
      filter_upwards [hNS,hM] with x hx hz
      exact (not_lt_of_ge (neg_nonpos.mp (ENNReal.ofReal_eq_zero.mp hz))) hx
    have he : (positiveRayMeasure.restrict N) univ = 0 := by simpa [ae_iff] using hFalse
    simpa only [Measure.restrict_apply_univ] using he
  by_contra! hNeg
  have hC' : ContinuousAt f r := hC.continuousAt (Ioi_mem_nhds hr)
  have hOpen : N ∩ Ioi 0 ∈ 𝓝 r := by
    filter_upwards [hC'.tendsto.eventually_lt_const hNeg, Ioi_mem_nhds hr] with x hx hp
    refine ⟨?_, hp⟩
    change f (x.toNNReal : ℝ) < 0
    rwa [Real.coe_toNNReal _ (mem_Ioi.mp hp).le]
  have hPos := (volume : Measure ℝ).measure_pos_of_mem_nhds hOpen
  rw [positiveRayMeasure, Measure.restrict_apply hN] at hNull
  exact hPos.ne' hNull

/-- The oscillatory formula for the Hartman–Watson kernel is nonnegative. -/
theorem hartmanWatson_nonneg {r t : ℝ} (hr : 0 < r) (ht : 0 < t) : 0 ≤ hartmanWatson r t := by
  let f : ℝ → ℝ := fun x => Real.exp (-2*x) * (hartmanWatson x t / x)
  have hM : Measurable f := by
    have hH := measurable_hartmanWatson t
    dsimp only [f]
    fun_prop
  have hI : Integrable f positiveRayMeasure := by
    have hRaw := (integrable_hartmanWatson_rpow ht (-1)).norm
    refine hRaw.mono' hM.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    dsimp only [f]
    rw [Real.rpow_neg_one, div_eq_mul_inv, mul_comm x⁻¹, norm_mul,
      Real.norm_eq_abs (Real.exp _), abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (mem_Ioi.mp hx).le))
  have hC : ContinuousOn f (Ioi 0) := (by fun_prop : Continuous (fun x : ℝ => Real.exp (-2*x))).continuousOn.mul
    (((continuousOn_hartmanWatson ht).mono Ioi_subset_Ici_self).div continuous_id.continuousOn
      (fun x hx => (mem_Ioi.mp hx).ne'))
  obtain ⟨ν,hν⟩ := exists_representsLaplace_of_isContinuousCompletelyMonotoneOnIoi
    (shiftedHartmanWatsonLaplace_completelyMonotone ht)
  have : IsFiniteMeasure ν := hν.isFiniteMeasure
  have hEq (s : ℝ) (hs : 0 ≤ s) : (∫ x, Real.exp (-s*x) * f x ∂positiveRayMeasure) =
      laplaceTransform ν s := by
    rw [← hν.eq_laplaceTransform hs]
    change (∫ x in Ioi (0 : ℝ), Real.exp (-s*x) * f x) = _
    have hPoint (x : ℝ) : Real.exp (-s*x) * f x = Real.exp (-(s+2)*x) * hartmanWatson x t / x := by
      dsimp only [f]
      calc
        _ = (Real.exp (-s*x)*Real.exp (-2*x))*hartmanWatson x t/x := by ring
        _ = _ := by rw [← Real.exp_add, show -s*x + -2*x = -(s+2)*x by ring]
    simp_rw [hPoint]
    exact hartmanWatson_laplace ht (show 1 < s+2 by linarith)
  have h := nonneg_of_laplace_representation hM hI hC hEq r hr
  have hQ : 0 ≤ hartmanWatson r t/r := nonneg_of_mul_nonneg_right h (Real.exp_pos _)
  simpa only [zero_mul] using (le_div_iff₀ hr).mp hQ

/-- The nonnegative Hartman–Watson kernel has positive mass at every positive time. -/
theorem hartmanWatson_pos_somewhere {t : ℝ} (ht : 0 < t) : ∃ r > 0, 0 < hartmanWatson r t := by
  by_contra! h
  have hInt : (∫ r in Ioi (0 : ℝ), Real.exp (-2*r) * hartmanWatson r t / r) ≤ 0 :=
    setIntegral_nonpos measurableSet_Ioi fun r hr => div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (h _ hr)) (mem_Ioi.mp hr).le
  rw [hartmanWatson_laplace ht (by norm_num : (1 : ℝ) < 2)] at hInt
  exact (div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))).not_ge hInt

end KPZJT.Geometry
