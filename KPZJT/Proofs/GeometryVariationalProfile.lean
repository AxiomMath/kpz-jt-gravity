import KPZJT.Claims.Geometry
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace KPZJT.Geometry

def variationalK : ℝ := Real.pi / Real.sinh Real.pi

private def lowerRoot : ℝ := variationalK * Real.exp (-Real.pi)

private def upperRoot : ℝ := variationalK * Real.exp Real.pi

theorem variationalK_pos : 0 < variationalK := by
  exact div_pos Real.pi_pos (Real.sinh_pos_iff.mpr Real.pi_pos)

private theorem lowerRoot_pos : 0 < lowerRoot :=
  mul_pos variationalK_pos (Real.exp_pos _)

private theorem upperRoot_pos : 0 < upperRoot :=
  mul_pos variationalK_pos (Real.exp_pos _)

private theorem roots_sum : lowerRoot + upperRoot = lengthVariationalConstant := by
  unfold lowerRoot upperRoot lengthVariationalConstant variationalK
  rw [Real.cosh_eq]
  ring

private theorem roots_diff : upperRoot - lowerRoot = 2 * Real.pi := by
  have hSinh : Real.sinh Real.pi ≠ 0 := (Real.sinh_pos_iff.mpr Real.pi_pos).ne'
  change variationalK * Real.exp Real.pi - variationalK * Real.exp (-Real.pi) = _
  rw [← mul_sub, show Real.exp Real.pi - Real.exp (-Real.pi) = 2 * Real.sinh Real.pi by
    rw [Real.sinh_eq]; ring]
  unfold variationalK
  field_simp

private theorem roots_product : lowerRoot * upperRoot = variationalK^2 := by
  change variationalK * Real.exp (-Real.pi) * (variationalK * Real.exp Real.pi) = _
  rw [show variationalK * Real.exp (-Real.pi) * (variationalK * Real.exp Real.pi) =
    variationalK^2 * (Real.exp (-Real.pi) * Real.exp Real.pi) by ring,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

theorem lengthVariationalConstant_pos : 0 < lengthVariationalConstant :=
  roots_sum ▸ add_pos lowerRoot_pos upperRoot_pos

theorem lengthVariationalConstant_sq :
    lengthVariationalConstant^2 = 4*variationalK^2 + 4*Real.pi^2 := by
  rw [← roots_sum, ← roots_product]
  have h := congrArg (fun r : ℝ => r^2) roots_diff
  change (upperRoot - lowerRoot)^2 = (2*Real.pi)^2 at h
  nlinarith

def variationalPolynomial (t : ℝ) : ℝ :=
  1 + lengthVariationalConstant*t + variationalK^2*t^2

def variationalProfile (t : ℝ) : ℝ := Real.log (variationalPolynomial t)⁻¹

theorem variationalPolynomial_pos {t : ℝ} (ht : 0 ≤ t) : 0 < variationalPolynomial t := by
  have := lengthVariationalConstant_pos
  unfold variationalPolynomial
  positivity

theorem variationalPolynomial_one_le {t : ℝ} (ht : 0 ≤ t) : 1 ≤ variationalPolynomial t := by
  have h := mul_nonneg lengthVariationalConstant_pos.le ht
  unfold variationalPolynomial
  nlinarith [mul_nonneg (sq_nonneg variationalK) (sq_nonneg t)]

private theorem variationalPolynomial_factor (t : ℝ) :
    variationalPolynomial t = (1 + lowerRoot*t) * (1 + upperRoot*t) := by
  rw [variationalPolynomial, ← roots_sum, ← roots_product]
  ring

@[simp] theorem variationalProfile_zero : variationalProfile 0 = 0 := by
  simp [variationalProfile, variationalPolynomial]

theorem halfLineMinimizer_apply_real (t : Ici (0 : ℝ)) :
    halfLineMinimizer t = variationalProfile t.val := rfl

theorem variationalProfile_exp {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (variationalProfile t) = (variationalPolynomial t)⁻¹ :=
  Real.exp_log (inv_pos.mpr (variationalPolynomial_pos ht))

theorem variationalProfile_exp_two {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (2*variationalProfile t) = ((variationalPolynomial t)⁻¹)^2 := by
  rw [two_mul, Real.exp_add, variationalProfile_exp ht, pow_two]

def variationalSlope (t : ℝ) : ℝ :=
  lengthVariationalConstant + 2*variationalK^2*t

theorem variationalSlope_pos {t : ℝ} (ht : 0 ≤ t) : 0 < variationalSlope t := by
  unfold variationalSlope
  have := lengthVariationalConstant_pos
  positivity

theorem variationalSlope_sq (t : ℝ) :
    variationalSlope t ^ 2 = 4*variationalK^2*variationalPolynomial t + 4*Real.pi^2 := by
  unfold variationalSlope variationalPolynomial
  nlinarith [lengthVariationalConstant_sq]

private theorem variationalPolynomial_hasDerivAt (t : ℝ) :
    HasDerivAt variationalPolynomial (variationalSlope t) t := by
  unfold variationalPolynomial variationalSlope
  convert ((hasDerivAt_id t).const_mul lengthVariationalConstant).const_add 1 |>.add
    ((hasDerivAt_pow 2 t).const_mul (variationalK^2)) using 1
  · rfl
  · simp only [mul_one, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring

theorem variationalProfile_hasDerivAt {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt variationalProfile (-variationalSlope t / variationalPolynomial t) t := by
  have he : variationalProfile = -(fun y => Real.log (variationalPolynomial y)) := by
    funext y
    exact Real.log_inv _
  rw [he, neg_div]
  exact ((variationalPolynomial_hasDerivAt t).log (variationalPolynomial_pos ht).ne').neg

theorem variationalProfile_contDiffOn (n : ℕ∞) :
    ContDiffOn ℝ n variationalProfile (Ici 0) := by
  have hPoly : ContDiff ℝ n variationalPolynomial := by
    unfold variationalPolynomial
    fun_prop
  have he : variationalProfile = -(fun y => Real.log (variationalPolynomial y)) := by
    funext y
    exact Real.log_inv _
  rw [he]
  exact (hPoly.contDiffOn.log (fun _ ht => (variationalPolynomial_pos ht).ne')).neg

theorem measurable_variationalProfile : Measurable variationalProfile := by
  have hp : Continuous variationalPolynomial := by
    unfold variationalPolynomial
    fun_prop
  exact Real.measurable_log.comp hp.measurable.inv

private def candidatePrimitive (t : ℝ) : ℝ :=
  Real.log ((1 + upperRoot*t) / (1 + lowerRoot*t)) / (2*Real.pi)

private theorem candidatePrimitive_hasDerivAt {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt candidatePrimitive ((variationalPolynomial t)⁻¹) t := by
  have ha : 0 < 1+lowerRoot*t := by have := lowerRoot_pos; positivity
  have hb : 0 < 1+upperRoot*t := by have := upperRoot_pos; positivity
  have hd₁ := ((hasDerivAt_id t).const_mul upperRoot).const_add 1
  have hd₂ := ((hasDerivAt_id t).const_mul lowerRoot).const_add 1
  have h := ((hd₁.div hd₂ ha.ne').log (div_ne_zero hb.ne' ha.ne')).div_const (2*Real.pi)
  convert h using 1
  · rfl
  · simp only [id_eq, mul_one, Pi.div_apply]
    rw [variationalPolynomial_factor]
    have he : upperRoot * (1 + lowerRoot*t) - (1 + upperRoot*t)*lowerRoot = 2*Real.pi := by
      rw [← roots_diff]
      ring
    rw [he]
    field_simp [ha.ne', hb.ne', Real.pi_ne_zero]

private theorem candidatePrimitive_tendsto : Tendsto candidatePrimitive atTop (𝓝 1) := by
  have hRatio : Tendsto (fun t => (1 + upperRoot*t) / (1 + lowerRoot*t))
      atTop (𝓝 (upperRoot / lowerRoot)) := by
    have hInv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hLim : Tendsto (fun t : ℝ => (t⁻¹ + upperRoot) / (t⁻¹ + lowerRoot)) atTop
        (𝓝 (upperRoot / lowerRoot)) := by
      have hd : (0 + lowerRoot : ℝ) ≠ 0 := by rw [zero_add]; exact lowerRoot_pos.ne'
      have h := (hInv.add_const upperRoot).div (hInv.add_const lowerRoot) hd
      rw [zero_add, zero_add] at h
      change Tendsto (fun t : ℝ => (t⁻¹ + upperRoot) / (t⁻¹ + lowerRoot)) atTop
        (𝓝 (upperRoot / lowerRoot)) at h
      exact h
    refine hLim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have ha : 0 < 1 + lowerRoot*t := by have := lowerRoot_pos; positivity
    have hi : 0 < t⁻¹ + lowerRoot := by have := lowerRoot_pos; positivity
    field_simp [ht.ne', ha.ne', hi.ne']
  have hRoot : upperRoot / lowerRoot = Real.exp (2*Real.pi) := by
    change (variationalK * Real.exp Real.pi) / (variationalK * Real.exp (-Real.pi)) = _
    rw [mul_div_mul_left _ _ variationalK_pos.ne', ← Real.exp_sub]
    congr 1
    ring
  have hLog : Tendsto (fun t => Real.log ((1 + upperRoot*t) / (1 + lowerRoot*t))) atTop
      (𝓝 (2*Real.pi)) := by
    rw [hRoot] at hRatio
    have h := (Real.continuousAt_log (Real.exp_ne_zero _)).tendsto.comp hRatio
    rw [Real.log_exp] at h
    exact h
  have h := hLog.div_const (2*Real.pi)
  rw [div_self (mul_ne_zero two_ne_zero Real.pi_ne_zero)] at h
  exact h

theorem variationalProfile_area_integrable :
    IntegrableOn (fun t => Real.exp (variationalProfile t)) (Ici 0) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt candidatePrimitive (Real.exp (variationalProfile t)) t :=
    fun t ht => variationalProfile_exp ht ▸ candidatePrimitive_hasDerivAt ht
  exact integrableOn_Ioi_deriv_of_nonneg' hd
    (fun _ _ => (Real.exp_pos _).le) candidatePrimitive_tendsto

theorem variationalProfile_area : (∫ t in Ici (0 : ℝ), Real.exp (variationalProfile t)) = 1 := by
  rw [integral_Ici_eq_integral_Ioi]
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt candidatePrimitive (Real.exp (variationalProfile t)) t :=
    fun t ht => variationalProfile_exp ht ▸ candidatePrimitive_hasDerivAt ht
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (variationalProfile_area_integrable.mono_set Ioi_subset_Ici_self) candidatePrimitive_tendsto]
  simp [candidatePrimitive]

theorem variationalProfile_deriv_sq {t : ℝ} (ht : 0 ≤ t) :
    (deriv variationalProfile t)^2 =
      4*variationalK^2 * Real.exp (variationalProfile t) +
      4*Real.pi^2 * Real.exp (2*variationalProfile t) := by
  rw [(variationalProfile_hasDerivAt ht).deriv, variationalProfile_exp ht,
    variationalProfile_exp_two ht, div_pow, neg_sq, variationalSlope_sq]
  field_simp [ne_of_gt (variationalPolynomial_pos ht)]

theorem variationalProfile_exp_two_integrable :
    IntegrableOn (fun t => Real.exp (2*variationalProfile t)) (Ici 0) := by
  have hm : Measurable (fun t => Real.exp (2*variationalProfile t)) :=
    Real.measurable_exp.comp (measurable_variationalProfile.const_mul 2)
  apply variationalProfile_area_integrable.mono' hm.aestronglyMeasurable
  refine ae_restrict_of_forall_mem measurableSet_Ici fun t ht => ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, variationalProfile_exp_two ht,
    variationalProfile_exp ht]
  have hi₀ := inv_nonneg.mpr (variationalPolynomial_pos ht).le
  have hi₁ : (variationalPolynomial t)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (variationalPolynomial_one_le ht)
  nlinarith [mul_nonneg hi₀ (sub_nonneg.mpr hi₁)]

theorem variationalProfile_deriv_sq_integrable :
    IntegrableOn (fun t => (deriv variationalProfile t)^2) (Ici 0) := by
  refine ((variationalProfile_area_integrable.const_mul (4*variationalK^2)).add
    (variationalProfile_exp_two_integrable.const_mul (4*Real.pi^2))).congr ?_
  refine ae_restrict_of_forall_mem measurableSet_Ici fun t ht => ?_
  exact (variationalProfile_deriv_sq ht).symm

private def energyPrimitive (t : ℝ) : ℝ :=
  -variationalSlope t / variationalPolynomial t

private theorem energyPrimitive_hasDerivAt {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt energyPrimitive
      ((deriv variationalProfile t)^2 / 2 + 2*Real.pi^2 * Real.exp (2*variationalProfile t)) t := by
  have hSlope : HasDerivAt variationalSlope (2*variationalK^2) t := by
    unfold variationalSlope
    convert ((hasDerivAt_id t).const_mul (2*variationalK^2)).const_add lengthVariationalConstant using 1
    · rfl
    · simp only [mul_one]
  have h := hSlope.neg.div (variationalPolynomial_hasDerivAt t)
    (variationalPolynomial_pos ht).ne'
  convert h using 1
  · rfl
  · rw [variationalProfile_deriv_sq ht, variationalProfile_exp ht, variationalProfile_exp_two ht]
    simp only [Pi.neg_apply]
    have he : -(2*variationalK^2) * variationalPolynomial t -
        (-variationalSlope t) * variationalSlope t =
        2*variationalK^2 * variationalPolynomial t + 4*Real.pi^2 := by
      calc
        _ = -(2*variationalK^2) * variationalPolynomial t + variationalSlope t ^ 2 := by ring
        _ = _ := by rw [variationalSlope_sq]; ring
    rw [he]
    field_simp [ne_of_gt (variationalPolynomial_pos ht)]
    ring

private theorem energyPrimitive_tendsto : Tendsto energyPrimitive atTop (𝓝 0) := by
  have hi : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hNum : Tendsto (fun t : ℝ =>
      -(lengthVariationalConstant * (t⁻¹)^2 + 2*variationalK^2*t⁻¹)) atTop (𝓝 0) := by
    have h := (((hi.pow 2).const_mul lengthVariationalConstant).add
      (hi.const_mul (2*variationalK^2))).neg
    simpa only [zero_pow two_ne_zero, mul_zero, add_zero, neg_zero] using h
  have hDen : Tendsto (fun t : ℝ => (t⁻¹)^2 + lengthVariationalConstant*t⁻¹ +
      variationalK^2) atTop (𝓝 (variationalK^2)) := by
    have h := ((hi.pow 2).add (hi.const_mul lengthVariationalConstant)).add_const (variationalK^2)
    simpa only [zero_pow two_ne_zero, mul_zero, add_zero, zero_add] using h
  have h := hNum.div hDen (pow_ne_zero _ variationalK_pos.ne')
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hP := variationalPolynomial_pos ht.le
  change -(lengthVariationalConstant * (t⁻¹)^2 + 2*variationalK^2*t⁻¹) /
    ((t⁻¹)^2 + lengthVariationalConstant*t⁻¹ + variationalK^2) =
      -variationalSlope t / variationalPolynomial t
  have hDen : 0 < (t⁻¹)^2 + lengthVariationalConstant*t⁻¹ + variationalK^2 := by
    have := lengthVariationalConstant_pos
    positivity
  unfold variationalSlope variationalPolynomial
  unfold variationalPolynomial at hP
  field_simp [ht.ne', hP.ne', hDen.ne']

theorem variationalProfile_energy :
    (∫ t in Ici (0 : ℝ),
      (deriv variationalProfile t)^2 / 2 + 2*Real.pi^2 * Real.exp (2*variationalProfile t)) =
        lengthVariationalConstant := by
  rw [integral_Ici_eq_integral_Ioi]
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun t (ht : t ∈ Ici (0 : ℝ)) => energyPrimitive_hasDerivAt ht)
    (fun t (_ : t ∈ Ioi (0 : ℝ)) => by positivity) energyPrimitive_tendsto
  rw [h]
  simp [energyPrimitive, variationalSlope, variationalPolynomial]

private abbrev minimizerExtension (t : ℝ) : ℝ :=
  halfLineMinimizer ⟨max 0 t, le_max_left 0 t⟩

private theorem minimizerExtension_eq {t : ℝ} (ht : 0 ≤ t) :
    minimizerExtension t = variationalProfile t := by
  simp only [halfLineMinimizer_apply_real, max_eq_right ht]

private theorem minimizerExtension_deriv_eq {t : ℝ} (ht : 0 < t) :
    deriv minimizerExtension t = deriv variationalProfile t := by
  apply Filter.EventuallyEq.deriv_eq
  exact (eventually_gt_nhds ht).mono fun _ h => minimizerExtension_eq h.le

theorem halfLineMinimizer_competitor : HalfLineAreaCompetitor halfLineMinimizer := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change minimizerExtension 0 = 0
    rw [minimizerExtension_eq le_rfl, variationalProfile_zero]
  · intro T hT
    have hSub : uIcc 0 T ⊆ Ici (0 : ℝ) := by
      rw [uIcc_of_le hT]
      exact Icc_subset_Ici_self
    apply ((variationalProfile_contDiffOn 1).mono hSub).absolutelyContinuousOnInterval.congr
    exact fun t ht => (minimizerExtension_eq (hSub ht)).symm
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]
    apply (variationalProfile_deriv_sq_integrable.mono_set Ioi_subset_Ici_self).congr
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
      change deriv variationalProfile t ^ 2 = deriv minimizerExtension t ^ 2
      rw [minimizerExtension_deriv_eq ht]
  · apply variationalProfile_area_integrable.congr
    exact ae_restrict_of_forall_mem measurableSet_Ici fun t ht => by
      change Real.exp (variationalProfile t) = Real.exp (minimizerExtension t)
      rw [minimizerExtension_eq ht]
  · apply variationalProfile_exp_two_integrable.congr
    exact ae_restrict_of_forall_mem measurableSet_Ici fun t ht => by
      change Real.exp (2*variationalProfile t) = Real.exp (2*minimizerExtension t)
      rw [minimizerExtension_eq ht]
  · rw [← variationalProfile_area]
    apply setIntegral_congr_fun measurableSet_Ici
    intro t ht
    change Real.exp (minimizerExtension t) = Real.exp (variationalProfile t)
    rw [minimizerExtension_eq ht]

theorem halfLineMinimizer_energy :
    halfLineEnergy halfLineMinimizer = lengthVariationalConstant := by
  unfold halfLineEnergy
  rw [← variationalProfile_energy, integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change deriv minimizerExtension t ^ 2 / 2 +
    2*Real.pi^2 * Real.exp (2*minimizerExtension t) =
    deriv variationalProfile t ^ 2 / 2 + 2*Real.pi^2 * Real.exp (2*variationalProfile t)
  rw [minimizerExtension_deriv_eq ht, minimizerExtension_eq ht.le]

theorem variationalProfile_exp_tendsto_zero :
    Tendsto (fun t => Real.exp (variationalProfile t)) atTop (𝓝 0) := by
  have hMul : Tendsto (fun t : ℝ => lengthVariationalConstant*t) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos lengthVariationalConstant_pos).mpr tendsto_id
  have hP : Tendsto variationalPolynomial atTop atTop := by
    refine tendsto_atTop_mono' _ (Eventually.of_forall fun t => ?_) hMul
    unfold variationalPolynomial
    nlinarith [mul_nonneg (sq_nonneg variationalK) (sq_nonneg t)]
  refine (tendsto_inv_atTop_zero.comp hP).congr' ?_
  exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht => (variationalProfile_exp ht).symm

theorem variationalProfile_area_tendsto :
    Tendsto (fun T => ∫ t in (0 : ℝ)..T, Real.exp (variationalProfile t)) atTop (𝓝 1) := by
  have h := intervalIntegral_tendsto_integral_Ioi 0
    (variationalProfile_area_integrable.mono_set Ioi_subset_Ici_self)
    (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
  rw [← integral_Ici_eq_integral_Ioi, variationalProfile_area] at h
  exact h

theorem variationalProfile_partial_area_continuousOn :
    ContinuousOn (fun T => ∫ t in (0 : ℝ)..T, Real.exp (variationalProfile t)) (Ici 0) := by
  have hc : ContinuousOn candidatePrimitive (Ici 0) :=
    fun t ht => (candidatePrimitive_hasDerivAt ht).continuousAt.continuousWithinAt
  apply hc.congr
  intro T hT
  have hd : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt candidatePrimitive (Real.exp (variationalProfile t)) t := by
    intro t ht
    rw [uIcc_of_le hT] at ht
    rw [variationalProfile_exp ht.1]
    exact candidatePrimitive_hasDerivAt ht.1
  have hi : IntervalIntegrable (fun t => Real.exp (variationalProfile t)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
      (variationalProfile_area_integrable.mono_set (Ioc_subset_Icc_self.trans Icc_subset_Ici_self))
  change (∫ t in (0 : ℝ)..T, Real.exp (variationalProfile t)) = candidatePrimitive T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [candidatePrimitive]

end KPZJT.Geometry
