import KPZJT.Proofs.GeometryHartmanWatson
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.Calculus.DSlope

noncomputable section

open Set Filter MeasureTheory Complex
open scoped Topology Interval

namespace KPZJT.Geometry

private theorem eq_of_cexp_eq_of_mem_strip {a : ℝ} {z : ℂ} (hz : |z.im| ≤ Real.pi)
    (h : Complex.exp z = Complex.exp (a : ℂ)) : z = (a : ℂ) := by
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have him : z.im = (k : ℝ) * (2 * Real.pi) := by
    rw [hk]
    push_cast
    simp [Complex.mul_im, Complex.mul_re]
  rw [him, abs_mul, abs_of_nonneg (show 0 ≤ 2 * Real.pi by positivity)] at hz
  have hK : |(k : ℝ)| < 1 := by
    by_contra! hh
    nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ 2 * Real.pi by positivity), Real.pi_pos]
  have hKi : |k| < 1 := by exact_mod_cast hK
  obtain ⟨hKL,hKR⟩ := abs_lt.mp hKi
  have he : k = 0 := by omega
  simpa [he] using hk

private theorem cosh_eq_of_strip {a : ℝ} {z : ℂ} (hz : |z.im| ≤ Real.pi)
    (h : Complex.cosh z = Complex.cosh (a : ℂ)) : z = (a : ℂ) ∨ z = -(a : ℂ) := by
  have hsum : Complex.exp z + Complex.exp (-z) =
      Complex.exp (a : ℂ) + Complex.exp (-(a : ℂ)) := by
    simpa only [Complex.cosh, div_left_inj₀ (by norm_num : (2 : ℂ) ≠ 0)] using h
  have h₀ (x : ℂ) : Complex.exp x * Complex.exp (-x) = 1 := by rw [← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero]
  have hp : (Complex.exp z - Complex.exp (a : ℂ)) *
      (Complex.exp z - Complex.exp (-(a : ℂ))) = 0 := by
    calc
      _ = Complex.exp z * (Complex.exp z + Complex.exp (-z) -
          (Complex.exp (a : ℂ) + Complex.exp (-(a : ℂ)))) := by
        linear_combination h₀ (a : ℂ) - h₀ z
      _ = 0 := by rw [hsum, sub_self, mul_zero]
  rcases mul_eq_zero.mp hp with h₁ | h₂
  · exact Or.inl (eq_of_cexp_eq_of_mem_strip hz (sub_eq_zero.mp h₁))
  · right
    rw [← Complex.ofReal_neg]
    exact eq_of_cexp_eq_of_mem_strip hz (by simpa only [Complex.ofReal_neg] using sub_eq_zero.mp h₂)

private def coshDivDiff (a : ℂ) : ℂ → ℂ := dslope (dslope Complex.cosh a) (-a)

private theorem coshDivDiff_eq {a z : ℂ} (ha : a ≠ 0) (hp : z ≠ a) (hm : z ≠ -a) :
    coshDivDiff a z = (Complex.cosh z - Complex.cosh a) / ((z-a)*(z+a)) := by
  have hab : -a ≠ a := by
    intro he
    have hz : (-2 : ℂ) * a = 0 := by linear_combination he
    exact ha ((mul_eq_zero.mp hz).resolve_left (by norm_num))
  rw [coshDivDiff, dslope_of_ne _ hm, slope_def_field, dslope_of_ne _ hp,
    dslope_of_ne _ hab, slope_def_field, slope_def_field, Complex.cosh_neg, sub_self, zero_div,
    sub_zero, div_div, sub_neg_eq_add]

private theorem coshDivDiff_at_pos {a : ℂ} (ha : a ≠ 0) :
    coshDivDiff a a = Complex.sinh a / (2*a) := by
  have h₁ : a ≠ -a := by
    intro he
    have hz : (2 : ℂ) * a = 0 := by linear_combination he
    exact ha ((mul_eq_zero.mp hz).resolve_left (by norm_num))
  rw [coshDivDiff, dslope_of_ne _ h₁, slope_def_field, dslope_same,
    dslope_of_ne _ (Ne.symm h₁), slope_def_field, Complex.cosh_neg, sub_self, zero_div, sub_zero,
    (Complex.hasDerivAt_cosh a).deriv]
  congr 1
  ring

private theorem coshDivDiff_at_neg {a : ℂ} (ha : a ≠ 0) :
    coshDivDiff a (-a) = Complex.sinh a / (2*a) := by
  have h₁ : -a ≠ a := by
    intro he
    have hz : (-2 : ℂ) * a = 0 := by linear_combination he
    exact ha ((mul_eq_zero.mp hz).resolve_left (by norm_num))
  have hn : -a - a ≠ 0 := sub_ne_zero.mpr h₁
  have hd := ((Complex.hasDerivAt_cosh (-a)).sub_const (Complex.cosh a)).div
    ((hasDerivAt_id (-a)).sub_const a) hn
  have heq : (fun z => (Complex.cosh z - Complex.cosh a) / (id z - a)) =ᶠ[𝓝 (-a)]
      dslope Complex.cosh a := by
    filter_upwards [eventually_ne_nhds h₁] with z hz
    rw [dslope_of_ne _ hz, slope_def_field]
    rfl
  rw [coshDivDiff, dslope_same, (hd.congr_of_eventuallyEq heq.symm).deriv, id_eq,
    Complex.cosh_neg, sub_self, zero_mul, sub_zero,
    Complex.sinh_neg]
  rw [show -a - a = -(2*a) by ring]
  field_simp [ha]

private theorem coshDivDiff_ne_zero {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : |z.im| ≤ Real.pi) :
    coshDivDiff (a : ℂ) z ≠ 0 := by
  have hA : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hS : Complex.sinh (a : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sinh]
    exact Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr ha).ne'
  by_cases hp : z = (a : ℂ)
  · rw [hp, coshDivDiff_at_pos hA]
    exact div_ne_zero hS (mul_ne_zero (by norm_num) hA)
  by_cases hm : z = -(a : ℂ)
  · rw [hm, coshDivDiff_at_neg hA]
    exact div_ne_zero hS (mul_ne_zero (by norm_num) hA)
  · rw [coshDivDiff_eq hA hp hm]
    refine div_ne_zero (sub_ne_zero.mpr (fun h => ?_)) (mul_ne_zero
      (sub_ne_zero.mpr hp) (fun h => hm (eq_neg_of_add_eq_zero_left h)))
    exact (cosh_eq_of_strip hz h).elim hp hm

private def stripGaussian (t : ℝ) (z : ℂ) : ℂ := Complex.exp (-z^2/(2 * (t : ℂ)))

private def stripIntegrand (t a : ℝ) (z : ℂ) : ℂ :=
  stripGaussian t z * Complex.sinh z / (Complex.cosh z - Complex.cosh (a : ℂ))

private def stripResidue (t a : ℝ) : ℂ := stripGaussian t (a : ℂ)

private def stripNumerator (t a : ℝ) (z : ℂ) : ℂ :=
  stripGaussian t z * Complex.sinh z / coshDivDiff (a : ℂ) z - 2 * stripResidue t a * z

private def stripRegularPart (t a : ℝ) : ℂ → ℂ := dslope (dslope (stripNumerator t a) (a : ℂ)) (-(a : ℂ))

private theorem stripRegularPart_analytic {t a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : |z.im| ≤ Real.pi) : AnalyticAt ℂ (stripRegularPart t a) z := by
  have hD : AnalyticAt ℂ (coshDivDiff (a : ℂ)) z := by
    unfold coshDivDiff Complex.cosh
    fun_prop
  have hN : AnalyticAt ℂ (fun z => stripGaussian t z * Complex.sinh z) z := by
    unfold stripGaussian Complex.sinh
    fun_prop
  exact ((hN.div hD (coshDivDiff_ne_zero ha hz)).sub
    ((analyticAt_const.mul analyticAt_id) : AnalyticAt ℂ (fun z => 2 * stripResidue t a * z) z)).dslope
      (a : ℂ) |>.dslope (-(a : ℂ))

private theorem stripNumerator_poles {t a : ℝ} (ha : 0 < a) :
    stripNumerator t a (a : ℂ) = 0 ∧ stripNumerator t a (-(a : ℂ)) = 0 := by
  have hA : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hS : Complex.sinh (a : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sinh]
    exact Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr ha).ne'
  constructor
  · rw [stripNumerator, coshDivDiff_at_pos hA, stripResidue]
    field_simp [hA,hS]
    ring
  · rw [stripNumerator, coshDivDiff_at_neg hA, Complex.sinh_neg, stripResidue]
    simp only [stripGaussian, neg_sq]
    field_simp [hA,hS]
    ring

private theorem stripRegularPart_eq {t a : ℝ} (ha : 0 < a) {z : ℂ}
    (hp : z ≠ (a : ℂ)) (hm : z ≠ -(a : ℂ)) (hz : |z.im| ≤ Real.pi) :
    stripRegularPart t a z = stripIntegrand t a z - stripResidue t a *
      ((z - (a : ℂ))⁻¹ + (z + (a : ℂ))⁻¹) := by
  have hA : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have h₁ : -(a : ℂ) ≠ (a : ℂ) := by
    intro h
    have hz : (-2 : ℂ) * (a : ℂ) = 0 := by linear_combination h
    exact hA ((mul_eq_zero.mp hz).resolve_left (by norm_num))
  have hC : Complex.cosh z - Complex.cosh (a : ℂ) ≠ 0 := sub_ne_zero.mpr fun h =>
    (cosh_eq_of_strip hz h).elim hp hm
  obtain ⟨hP,hM⟩ := stripNumerator_poles (t := t) ha
  rw [stripRegularPart, dslope_of_ne _ hm, slope_def_field, dslope_of_ne _ hp, dslope_of_ne _ h₁,
    slope_def_field, slope_def_field, hP, hM, sub_self, zero_div, sub_zero, sub_zero,
    div_div, sub_neg_eq_add, stripNumerator, coshDivDiff_eq hA hp hm, stripIntegrand]
  have hZ : z + (a : ℂ) ≠ 0 := fun h => hm (eq_neg_of_add_eq_zero_left h)
  field_simp [sub_ne_zero.mpr hp, hZ, hC]
  ring

private theorem stripGaussian_coordinates {t x y : ℝ} (ht : 0 < t) :
    (-((x : ℂ) + (y : ℂ)*Complex.I)^2/(2*(t : ℂ))).re = (y^2-x^2)/(2*t) ∧
    (-((x : ℂ) + (y : ℂ)*Complex.I)^2/(2*(t : ℂ))).im = -x*y/t := by
  have hDen : (2 : ℂ) * (t : ℂ) = ((2*t : ℝ) : ℂ) := by push_cast; rfl
  rw [hDen, div_ofReal_re, div_ofReal_im]
  simp only [neg_re, neg_im, pow_two, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im,
    I_re, I_im]
  constructor
  · congr 1
    ring
  · field_simp [ht.ne']
    ring

private theorem stripGaussian_norm {t x y : ℝ} (ht : 0 < t) :
    ‖stripGaussian t ((x : ℂ) + (y : ℂ)*Complex.I)‖ = Real.exp ((y^2-x^2)/(2*t)) := by
  rw [stripGaussian, Complex.norm_exp, (stripGaussian_coordinates ht).1]

private theorem stripResidue_eq (t a : ℝ) :
    stripResidue t a = (Real.exp (-a^2/(2*t)) : ℂ) := by
  rw [stripResidue, stripGaussian, Complex.ofReal_exp]
  push_cast
  rfl

private def stripKernel (t a x : ℝ) : ℝ :=
  Real.exp (-x^2/(2*t)) * Real.sinh x * Real.sin (Real.pi*x/t) /
    (Real.cosh a + Real.cosh x)

private theorem stripIntegrand_im_top {t a x : ℝ} (ht : 0 < t) :
    (stripIntegrand t a ((x : ℂ) + (Real.pi : ℂ)*Complex.I)).im =
      -Real.exp (Real.pi^2/(2*t)) * stripKernel t a x := by
  rw [stripIntegrand, Complex.sinh_add_pi_mul_I, Complex.cosh_add_pi_mul_I, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh, ← Complex.ofReal_cosh, ← Complex.ofReal_neg, ← Complex.ofReal_neg,
    ← Complex.ofReal_sub, Complex.div_ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_add, stripGaussian, Complex.exp_im, (stripGaussian_coordinates ht).1,
    (stripGaussian_coordinates ht).2, stripKernel]
  rw [show -x*Real.pi/t = -(Real.pi*x/t) by ring, Real.sin_neg, sub_eq_add_neg, add_div,
    Real.exp_add, show -Real.cosh x - Real.cosh a = -(Real.cosh a + Real.cosh x) by ring,
    div_neg]
  ring

private theorem stripIntegrand_im_bottom {t a x : ℝ} (ht : 0 < t) :
    (stripIntegrand t a ((x : ℂ) + ((-Real.pi : ℝ) : ℂ)*Complex.I)).im =
      Real.exp (Real.pi^2/(2*t)) * stripKernel t a x := by
  rw [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg, stripIntegrand, Complex.sinh_sub_pi_mul_I,
    Complex.cosh_sub_pi_mul_I, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_cosh,
    ← Complex.ofReal_neg, ← Complex.ofReal_neg, ← Complex.ofReal_sub, Complex.div_ofReal_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  rw [sub_eq_add_neg, ← neg_mul, ← Complex.ofReal_neg, stripGaussian, Complex.exp_im,
    (stripGaussian_coordinates ht).1, (stripGaussian_coordinates ht).2, stripKernel,
    neg_sq, show -x*(-Real.pi)/t = Real.pi*x/t by ring, sub_eq_add_neg, add_div, Real.exp_add,
    show -Real.cosh x - Real.cosh a = -(Real.cosh a + Real.cosh x) by ring, div_neg]
  ring

private def stripCauchy (a x : ℝ) : ℝ := Real.pi / ((x-a)^2+Real.pi^2)

private theorem stripCauchy_integrable (a : ℝ) : Integrable (stripCauchy a) := by
  have h := ((integrable_inv_one_add_sq.comp_div Real.pi_ne_zero).comp_add_right (-a)).const_mul Real.pi⁻¹
  refine h.congr (ae_of_all _ fun x => ?_)
  dsimp only [stripCauchy]
  field_simp [Real.pi_ne_zero]
  ring

private theorem stripCauchy_integral (a : ℝ) : (∫ x, stripCauchy a x) = Real.pi := by
  have h (x : ℝ) : stripCauchy a x = Real.pi⁻¹ * (1 + ((x + -a) / Real.pi)^2)⁻¹ := by
    unfold stripCauchy
    field_simp [Real.pi_ne_zero]
    ring
  simp_rw [h]
  rw [integral_const_mul,
    integral_add_right_eq_self (fun x : ℝ => (1 + (x / Real.pi)^2)⁻¹) (-a),
    Measure.integral_comp_div (fun x : ℝ => (1 + x^2)⁻¹) Real.pi,
    integral_univ_inv_one_add_sq, abs_of_pos Real.pi_pos, smul_eq_mul]
  field_simp [Real.pi_ne_zero]

private theorem stripCauchy_im (a x y : ℝ) :
    ((((x : ℂ) + (y : ℂ)*Complex.I) - (a : ℂ))⁻¹).im = -y / ((x-a)^2 + y^2) := by
  rw [Complex.inv_im, Complex.normSq_apply]
  simp only [sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
    I_re, I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add, pow_two]

private theorem stripKernel_integrable {t a : ℝ} (ht : 0 < t) : Integrable (stripKernel t a) := by
  have hE : Integrable (fun x : ℝ => Real.exp (-(2*t)⁻¹ * x^2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  have hMeas : Measurable (stripKernel t a) := by unfold stripKernel; fun_prop
  refine hE.mono' hMeas.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have hv : |Real.sinh x| ≤ Real.cosh x := by
    apply abs_le.mpr
    constructor
    · rw [Real.sinh_eq, Real.cosh_eq]
      linarith [Real.exp_pos x]
    · rw [Real.sinh_eq, Real.cosh_eq]
      linarith [Real.exp_pos (-x)]
  have hC : 0 < Real.cosh a + Real.cosh x := add_pos (Real.cosh_pos _) (Real.cosh_pos _)
  rw [stripKernel, Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
    abs_of_nonneg hC.le, abs_of_nonneg (Real.exp_pos _).le, div_le_iff₀ hC]
  rw [show -x^2/(2*t) = -(2*t)⁻¹*x^2 by ring]
  calc
    _ ≤ Real.exp (-(2*t)⁻¹*x^2) * |Real.sinh x| :=
      mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (Real.abs_sin_le_one _)
    _ ≤ Real.exp (-(2*t)⁻¹*x^2) * Real.cosh x := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.cosh_pos _).le)
      (Real.exp_pos _).le

private theorem norm_cosh_lower (z : ℂ) :
    (Real.exp |z.re| - Real.exp (-|z.re|))/2 ≤ ‖Complex.cosh z‖ := by
  have hh := abs_norm_sub_norm_le (Complex.exp z) (-Complex.exp (-z))
  rw [norm_neg, Complex.norm_exp, Complex.norm_exp, neg_re, sub_neg_eq_add] at hh
  rw [Complex.cosh, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rcases le_or_gt 0 z.re with hr | hr
  · rw [abs_of_nonneg hr, ← abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]
    exact hh
  · rw [abs_of_neg hr, neg_neg]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))] at hh
    exact hh

private theorem norm_sinh_upper (z : ℂ) :
    ‖Complex.sinh z‖ ≤ (Real.exp |z.re| + Real.exp (-|z.re|))/2 := by
  have hh := norm_sub_le (Complex.exp z) (Complex.exp (-z))
  rw [Complex.norm_exp, Complex.norm_exp, neg_re] at hh
  rw [Complex.sinh, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rcases le_or_gt 0 z.re with hr | hr
  · simpa only [abs_of_nonneg hr] using hh
  · simpa only [abs_of_neg hr, neg_neg, add_comm] using hh

private theorem norm_strip_ratio_le {a : ℝ} {z : ℂ}
    (h : 4*(Real.cosh a+1) ≤ Real.exp |z.re|) :
    ‖Complex.sinh z / (Complex.cosh z - Complex.cosh (a : ℂ))‖ ≤ 4 := by
  have hD : (Real.exp |z.re| - 1)/2 - Real.cosh a ≤ ‖Complex.cosh z - Complex.cosh (a : ℂ)‖ := by
    have hL := norm_cosh_lower z
    have he : Real.exp (-|z.re|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
    have hR := norm_sub_norm_le (Complex.cosh z) (Complex.cosh (a : ℂ))
    rw [← Complex.ofReal_cosh, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.cosh_pos a)] at hR
    rw [← Complex.ofReal_cosh]
    linarith
  have hDpos : 0 < ‖Complex.cosh z - Complex.cosh (a : ℂ)‖ := by
    linarith [Real.cosh_pos a]
  rw [norm_div, div_le_iff₀ hDpos]
  have he : Real.exp (-|z.re|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  linarith [norm_sinh_upper z, Real.cosh_pos a]

private def stripVerticalBound (t a X : ℝ) : ℝ :=
  4 * Real.exp ((Real.pi^2-X^2)/(2*t)) + ‖stripResidue t a‖ * (2/(X-a))

private theorem stripVerticalBound_tendsto {t a : ℝ} (ht : 0 < t) :
    Tendsto (stripVerticalBound t a) atTop (𝓝 0) := by
  have hSq : Tendsto (fun X : ℝ => X^2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hG : Tendsto (fun X : ℝ => (Real.pi^2-X^2)/(2*t)) atTop atBot := by
    have hNeg : Tendsto (fun X : ℝ => -(X^2)) atTop atBot := tendsto_neg_atTop_atBot.comp hSq
    have hh := (tendsto_atBot_add_const_left _ (Real.pi^2) hNeg).atBot_mul_const
      (inv_pos.mpr (mul_pos two_pos ht))
    simpa only [div_eq_mul_inv, sub_eq_add_neg] using hh
  have hV : Tendsto (fun X : ℝ => 2/(X-a)) atTop (𝓝 0) := by
    have hh := (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (-a) tendsto_id)).const_mul 2
    simpa only [div_eq_mul_inv, sub_eq_add_neg, Function.comp_apply, id_eq, mul_zero] using hh
  change Tendsto (fun X : ℝ => 4 * Real.exp ((Real.pi^2-X^2)/(2*t)) +
    ‖stripResidue t a‖ * (2/(X-a))) atTop (𝓝 0)
  simpa only [Function.comp_apply, mul_zero, add_zero] using
    ((Real.tendsto_exp_atBot.comp hG).const_mul 4).add (hV.const_mul ‖stripResidue t a‖)

private theorem norm_stripRegularPart_le {t a x y : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hx : a < |x|) (hy : |y| ≤ Real.pi) (hX : 4*(Real.cosh a+1) ≤ Real.exp |x|) :
    ‖stripRegularPart t a ((x : ℂ) + (y : ℂ)*Complex.I)‖ ≤ stripVerticalBound t a |x| := by
  let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hzRe : z.re = x := by simp [z, Complex.mul_re]
  have hzIm : z.im = y := by simp [z, Complex.mul_im]
  have hp : z ≠ (a : ℂ) := by
    intro h
    have h' := congrArg Complex.re h
    rw [hzRe, ofReal_re] at h'
    rw [h', abs_of_pos ha] at hx
    exact lt_irrefl _ hx
  have hm : z ≠ -(a : ℂ) := by
    intro h
    have h' := congrArg Complex.re h
    rw [hzRe, neg_re, ofReal_re] at h'
    rw [h', abs_neg, abs_of_pos ha] at hx
    exact lt_irrefl _ hx
  have hP : |x| - a ≤ ‖z - (a : ℂ)‖ := by
    have hN := norm_sub_norm_le x a
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha] at hN
    have hRe := abs_re_le_norm (z - (a : ℂ))
    rw [Complex.sub_re, hzRe, ofReal_re] at hRe
    exact hN.trans hRe
  have hM : |x| - a ≤ ‖z + (a : ℂ)‖ := by
    have hN := norm_sub_norm_le x (-a)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_pos ha, sub_neg_eq_add] at hN
    have hRe := abs_re_le_norm (z + (a : ℂ))
    rw [Complex.add_re, hzRe, ofReal_re] at hRe
    exact hN.trans hRe
  have hX' : 4*(Real.cosh a+1) ≤ Real.exp |z.re| := by simpa only [hzRe] using hX
  have hG : ‖stripGaussian t z‖ ≤ Real.exp ((Real.pi^2-|x|^2)/(2*t)) := by
    rw [stripGaussian_norm ht, sq_abs]
    apply Real.exp_le_exp.mpr
    have hs : y^2 ≤ Real.pi^2 := by
      rw [← sq_abs y]
      exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    exact div_le_div_of_nonneg_right (sub_le_sub_right hs _) (mul_nonneg two_pos.le ht.le)
  have hRatio := norm_strip_ratio_le hX'
  have hB : ‖stripIntegrand t a z‖ ≤ 4 * Real.exp ((Real.pi^2-|x|^2)/(2*t)) := by
    rw [stripIntegrand, mul_div_assoc, norm_mul, mul_comm 4]
    exact mul_le_mul hG hRatio (norm_nonneg _) (Real.exp_pos _).le
  have hzP : 0 < |x| - a := sub_pos.mpr hx
  have hInvP : ‖(z - (a : ℂ))⁻¹‖ ≤ (|x|-a)⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ hzP hP
  have hInvM : ‖(z + (a : ℂ))⁻¹‖ ≤ (|x|-a)⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ hzP hM
  change ‖stripRegularPart t a z‖ ≤ _
  rw [stripRegularPart_eq ha hp hm (hzIm.symm ▸ hy)]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  refine add_le_add hB (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (norm_add_le _ _).trans (by linarith [hInvP,hInvM, div_eq_mul_inv (2:ℝ) (|x|-a)])

private theorem stripVertical_integral_tendsto {t a : ℝ} (ht : 0 < t) (ha : 0 < a) (sign : ℝ)
    (hSign : |sign| = 1) :
    Tendsto (fun R : ℝ => ∫ y in -Real.pi..Real.pi,
      stripRegularPart t a ((sign*R : ℝ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
  have hB := (stripVerticalBound_tendsto (a := a) ht).mul_const (2*Real.pi)
  simp only [zero_mul] at hB
  refine squeeze_zero_norm' ?_ hB
  filter_upwards [eventually_gt_atTop a,
    Real.tendsto_exp_atTop.eventually_ge_atTop (4*(Real.cosh a+1))] with R hR hX
  have hRpos : 0 < R := ha.trans hR
  have hXabs : |sign*R| = R := by rw [abs_mul, hSign, abs_of_pos hRpos, one_mul]
  have hδ : |Real.pi - -Real.pi| = 2*Real.pi := by
    rw [sub_neg_eq_add, abs_of_nonneg (by positivity)]
    ring
  rw [← hδ]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  have hy' : |y| ≤ Real.pi := by
    have hh := uIoc_subset_uIcc hy
    rw [uIcc_of_le (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos])] at hh
    exact abs_le.mpr hh
  have h := norm_stripRegularPart_le ht ha (x := sign*R) (y := y)
  simpa only [hXabs] using h (by rwa [hXabs]) hy' (by rwa [hXabs])

private def stripHorizontalDiff (t a x : ℝ) : ℝ :=
  (stripRegularPart t a ((x : ℂ) + ((-Real.pi : ℝ) : ℂ)*Complex.I)).im -
    (stripRegularPart t a ((x : ℂ) + (Real.pi : ℂ)*Complex.I)).im

private theorem stripHorizontalDiff_eq {t a x : ℝ} (ht : 0 < t) (ha : 0 < a) :
    stripHorizontalDiff t a x = 2 * Real.exp (Real.pi^2/(2*t)) * stripKernel t a x -
      2 * Real.exp (-a^2/(2*t)) * (stripCauchy a x + stripCauchy (-a) x) := by
  have hIm (y : ℝ) : ((x : ℂ) + (y : ℂ)*Complex.I).im = y := by simp [Complex.mul_im]
  have hReg (y : ℝ) (hy : |y| ≤ Real.pi) (hYn : y ≠ 0) :
      stripRegularPart t a ((x : ℂ) + (y : ℂ)*Complex.I) =
      stripIntegrand t a ((x : ℂ) + (y : ℂ)*Complex.I) - stripResidue t a *
        ((((x : ℂ) + (y : ℂ)*Complex.I) - (a : ℂ))⁻¹ +
          (((x : ℂ) + (y : ℂ)*Complex.I) + (a : ℂ))⁻¹) := by
    refine stripRegularPart_eq ha (fun h => hYn ?_) (fun h => hYn ?_) (by rwa [hIm])
    · simpa only [hIm, ofReal_im] using congrArg Complex.im h
    · simpa only [hIm, neg_im, ofReal_im, neg_zero] using congrArg Complex.im h
  rw [stripHorizontalDiff, hReg _ (by rw [abs_neg, abs_of_pos Real.pi_pos]) (neg_ne_zero.mpr Real.pi_ne_zero),
    hReg _ (by rw [abs_of_pos Real.pi_pos]) Real.pi_ne_zero]
  simp only [sub_im, stripIntegrand_im_bottom ht, stripIntegrand_im_top ht, stripResidue_eq,
    mul_im, ofReal_re, ofReal_im, mul_zero, add_zero, zero_mul, zero_add, add_im]
  have hPlus (y : ℝ) : ((((x : ℂ) + (y : ℂ)*Complex.I) + (a : ℂ))⁻¹).im =
      -y / ((x-(-a))^2 + y^2) := by
    simpa only [ofReal_neg, sub_neg_eq_add] using stripCauchy_im (-a) x y
  simp only [hPlus, stripCauchy_im, stripCauchy, neg_neg, neg_sq]
  ring

private theorem stripHorizontal_zero_limit {t a : ℝ} (ht : 0 < t) (ha : 0 < a) :
    (∫ x, stripHorizontalDiff t a x) = 0 := by
  let G := stripRegularPart t a
  have hIm (x y : ℝ) : ((x : ℂ) + (y : ℂ)*Complex.I).im = y := by simp [Complex.mul_im]
  have hRe (x y : ℝ) : ((x : ℂ) + (y : ℂ)*Complex.I).re = x := by simp [Complex.mul_re]
  have hH (y : ℝ) (hy : |y| ≤ Real.pi) : Continuous (fun x : ℝ => G ((x : ℂ) + (y : ℂ)*Complex.I)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (stripRegularPart_analytic (t := t) ha (by rwa [hIm])).continuousAt.comp (by fun_prop)
  have hBottom : Continuous (fun x : ℝ => G ((x : ℂ) + ((-Real.pi : ℝ) : ℂ)*Complex.I)) :=
    hH _ (by rw [abs_neg, abs_of_pos Real.pi_pos])
  have hTop : Continuous (fun x : ℝ => G ((x : ℂ) + (Real.pi : ℂ)*Complex.I)) :=
    hH _ (by rw [abs_of_pos Real.pi_pos])
  have hOrder : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hEq (R : ℝ) : (∫ x in -R..R, stripHorizontalDiff t a x) +
      (∫ y in -Real.pi..Real.pi, G ((R : ℂ) + (y : ℂ)*Complex.I)).re -
      (∫ y in -Real.pi..Real.pi, G (((-R : ℝ) : ℂ) + (y : ℂ)*Complex.I)).re = 0 := by
    let z : ℂ := ((-R : ℝ) : ℂ) + ((-Real.pi : ℝ) : ℂ)*Complex.I
    let w : ℂ := (R : ℂ) + (Real.pi : ℂ)*Complex.I
    have hD : DifferentiableOn ℂ G ([[z.re, w.re]] ×ℂ [[z.im,w.im]]) := by
      intro q hq
      have hQ : q.im ∈ uIcc (-Real.pi) Real.pi := by
        have hQ' := (Complex.mem_reProdIm.mp hq).2
        simpa only [z,w,hIm] using hQ'
      rw [uIcc_of_le hOrder] at hQ
      exact (stripRegularPart_analytic (t := t) ha (abs_le.mpr hQ)).differentiableAt.differentiableWithinAt
    have hEqC := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G z w hD
    have hEqR := congrArg Complex.im hEqC
    simp only [z,w,hIm,hRe, Complex.sub_im, Complex.add_im, smul_eq_mul, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, Complex.zero_im] at hEqR
    change (∫ x in -R..R, (G ((x : ℂ) + ((-Real.pi : ℝ) : ℂ)*Complex.I)).im -
        (G ((x : ℂ) + (Real.pi : ℂ)*Complex.I)).im) + _ - _ = 0
    have hBi : IntervalIntegrable (fun x : ℝ => (G ((x : ℂ) +
        ((-Real.pi : ℝ) : ℂ)*Complex.I)).im) volume (-R) R :=
      (Complex.continuous_im.comp hBottom).intervalIntegrable _ _
    have hTi : IntervalIntegrable (fun x : ℝ => (G ((x : ℂ) +
        (Real.pi : ℂ)*Complex.I)).im) volume (-R) R :=
      (Complex.continuous_im.comp hTop).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hBi hTi]
    have hImB : (∫ x in -R..R, (G ((x : ℂ) + ((-Real.pi : ℝ) : ℂ)*Complex.I)).im) =
        (∫ x in -R..R, G ((x : ℂ) + ((-Real.pi : ℝ) : ℂ)*Complex.I)).im :=
      Complex.imCLM.intervalIntegral_comp_comm (hBottom.intervalIntegrable (-R) R)
    have hImT : (∫ x in -R..R, (G ((x : ℂ) + (Real.pi : ℂ)*Complex.I)).im) =
        (∫ x in -R..R, G ((x : ℂ) + (Real.pi : ℂ)*Complex.I)).im :=
      Complex.imCLM.intervalIntegral_comp_comm (hTop.intervalIntegrable (-R) R)
    rw [hImB,hImT]
    exact hEqR
  have hF : Integrable (stripHorizontalDiff t a) := by
    refine (((stripKernel_integrable (a := a) ht).const_mul (2*Real.exp (Real.pi^2/(2*t)))).sub
      (((stripCauchy_integrable a).add (stripCauchy_integrable (-a))).const_mul
        (2*Real.exp (-a^2/(2*t))))).congr ?_
    exact ae_of_all _ fun x => (stripHorizontalDiff_eq ht ha).symm
  have hA := intervalIntegral_tendsto_integral hF tendsto_neg_atTop_atBot tendsto_id
  have hVPos : Tendsto (fun R : ℝ => (∫ y in -Real.pi..Real.pi,
      G ((R : ℂ) + (y : ℂ)*Complex.I)).re) atTop (𝓝 0) := by
    simpa only [G, Function.comp_def, one_mul, Complex.zero_re] using
      (Complex.continuous_re.tendsto 0).comp (stripVertical_integral_tendsto ht ha 1 (abs_one))
  have hVNeg : Tendsto (fun R : ℝ => (∫ y in -Real.pi..Real.pi,
      G (((-R : ℝ) : ℂ) + (y : ℂ)*Complex.I)).re) atTop (𝓝 0) := by
    simpa only [G, Function.comp_def, neg_one_mul, Complex.zero_re] using
      (Complex.continuous_re.tendsto 0).comp (stripVertical_integral_tendsto ht ha (-1) (by simp))
  have h := (hA.add hVPos).sub hVNeg
  simp only [add_zero,sub_zero] at h
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr (fun R => (hEq R).symm))

private theorem stripKernel_halfLine {t a : ℝ} (ht : 0 < t) (ha : 0 < a) :
    (∫ x in Ioi (0 : ℝ), stripKernel t a x) =
      Real.pi * Real.exp (-a^2/(2*t) - Real.pi^2/(2*t)) := by
  have hFull := stripHorizontal_zero_limit ht ha
  simp only [stripHorizontalDiff_eq ht ha] at hFull
  have hK := stripKernel_integrable (a := a) ht
  have hC : Integrable (fun x => stripCauchy a x + stripCauchy (-a) x) :=
    (stripCauchy_integrable a).add (stripCauchy_integrable (-a))
  rw [integral_sub (hK.const_mul _) (hC.const_mul _), integral_const_mul, integral_const_mul,
    integral_add (stripCauchy_integrable a) (stripCauchy_integrable (-a)),
    stripCauchy_integral, stripCauchy_integral] at hFull
  have hEven (x : ℝ) : stripKernel t a (-x) = stripKernel t a x := by
    simp only [stripKernel, neg_sq, Real.sinh_neg, neg_mul, mul_neg, neg_div, Real.sin_neg,
      neg_neg, Real.cosh_neg]
  have hSplit := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hK
  rw [compl_Iic] at hSplit
  have hRef : (∫ x in Iic (0 : ℝ), stripKernel t a x) = (∫ x in Ioi (0 : ℝ), stripKernel t a x) := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic.symm, ← integral_indicator measurableSet_Iio,
      ← integral_indicator measurableSet_Ioi, ← integral_neg_eq_self]
    congr 1
    funext x
    by_cases hx : 0 < x
    · rw [indicator_of_mem (mem_Iio.mpr (neg_lt_zero.mpr hx)), indicator_of_mem hx, hEven]
    · rw [indicator_of_notMem (fun hy => hx (neg_lt_zero.mp hy)), indicator_of_notMem hx]
  rw [← hSplit, hRef] at hFull
  rw [Real.exp_sub]
  apply (mul_left_cancel₀ (Real.exp_pos (Real.pi^2/(2*t))).ne')
  field_simp [(Real.exp_pos (Real.pi^2/(2*t))).ne']
  simp only [neg_div] at hFull ⊢
  linear_combination hFull / 4

/-- The Laplace transform in the first argument of the Hartman–Watson function divided by
its argument. -/
theorem hartmanWatson_laplace {t s : ℝ} (ht : 0 < t) (hs : 1 < s) :
    (∫ r in Ioi (0 : ℝ), Real.exp (-s*r) * hartmanWatson r t / r) =
      Real.exp (-(Real.arcosh s)^2/(2*t)) / Real.sqrt (2*Real.pi*t) := by
  have ha := Real.arcosh_pos hs
  have hS := Real.cosh_arcosh hs.le
  rw [integral_hartmanWatson_div_laplace_eq (by linarith) ht]
  have hEq := stripKernel_halfLine ht ha
  simp only [stripKernel, hS] at hEq
  rw [hEq, Real.exp_sub]
  have hD : Real.sqrt (2*Real.pi^3*t) = Real.pi * Real.sqrt (2*Real.pi*t) := by
    rw [show 2*Real.pi^3*t = Real.pi^2 * (2*Real.pi*t) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le]
  rw [hD]
  field_simp [Real.pi_ne_zero, (Real.exp_pos (Real.pi^2/(2*t))).ne']

end KPZJT.Geometry
