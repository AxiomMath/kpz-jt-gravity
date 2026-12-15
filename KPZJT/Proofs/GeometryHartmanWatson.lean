import KPZJT.Claims.Geometry
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section

open Complex MeasureTheory Filter Set
open scoped Topology Real

namespace KPZJT.Geometry

private def gaussianSine (t z : ℝ) : ℝ :=
  Real.exp (-z^2 / (2*t))*Real.sin (Real.pi*z/t)

set_option maxHeartbeats 900000 in
private theorem gaussianSine_exp_moment {t : ℝ} (ht : 0 < t) (m : ℤ) :
    Integrable (fun z : ℝ => gaussianSine t z * Real.exp ((m : ℝ)*z)) ∧
      (∫ z : ℝ, gaussianSine t z * Real.exp ((m : ℝ)*z)) = 0 := by
  let a : ℝ := (2*t)⁻¹
  let u : ℝ := Real.pi/t
  let b : ℂ := -(a : ℂ)
  let c : ℂ := ((m : ℝ) : ℂ) + (u : ℂ)*Complex.I
  let h := fun z : ℝ => Complex.exp (b * (z : ℂ)^2 + c * (z : ℂ) + 0)
  have ha : 0 < a := by dsimp only [a]; positivity
  have hb : b.re < 0 := by dsimp only [b]; simpa only [Complex.neg_re,Complex.ofReal_re] using neg_neg_of_pos ha
  have hi : Integrable h := integrable_cexp_quadratic' hb c 0
  have hRe (z : ℝ) : (b * (z : ℂ)^2 + c * (z : ℂ) + 0).re =
      -z^2/(2*t)+(m : ℝ)*z := by
    simp only [b,c, ← Complex.ofReal_pow,Complex.add_re,Complex.zero_re,neg_mul,
      ← Complex.ofReal_mul,Complex.neg_re,Complex.ofReal_re,Complex.mul_re,
      Complex.mul_im,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    dsimp only [a]
    ring
  have hIm (z : ℝ) : (b * (z : ℂ)^2 + c * (z : ℂ) + 0).im = Real.pi*z/t := by
    simp only [b,c, ← Complex.ofReal_pow,Complex.add_im,Complex.zero_im,neg_mul,
      ← Complex.ofReal_mul,Complex.neg_im,Complex.ofReal_im,Complex.mul_re,
      Complex.mul_im,Complex.ofReal_re,Complex.I_re,Complex.I_im]
    dsimp only [u]
    ring
  have hPoint (z : ℝ) : (h z).im = gaussianSine t z*Real.exp ((m : ℝ)*z) := by
    dsimp only [h,gaussianSine]
    rw [Complex.exp_im,hRe,hIm,Real.exp_add]
    ring
  have hFormula := integral_cexp_quadratic hb c 0
  have hSqrt : ((Real.pi : ℂ)/ -b)^(1/2 : ℂ) =
      (( (Real.pi/a)^(1/2 : ℝ) : ℝ) : ℂ) := by
    dsimp only [b]
    rw [neg_neg,← Complex.ofReal_div]
    simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
      (Complex.ofReal_cpow (div_nonneg Real.pi_pos.le ha.le) (1/2 : ℝ)).symm
  have hPhase : (0 - c^2/(4*b)).im = (m : ℝ)*Real.pi := by
    have hDen : (4 : ℂ)*b = ((-4*a : ℝ) : ℂ) := by
      dsimp only [b]
      push_cast
      ring
    rw [hDen,div_eq_mul_inv,← Complex.ofReal_inv,Complex.sub_im,Complex.zero_im,
      Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,pow_two,Complex.mul_im]
    simp only [c,Complex.add_re,Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,one_mul,mul_one,
      zero_add,add_zero,sub_zero,zero_sub]
    dsimp only [u,a]
    field_simp [ht.ne']
    ring
  have hZero : (∫ z, h z).im = 0 := by
    change (∫ z : ℝ, Complex.exp (b * (z : ℂ)^2 + c * (z : ℂ) + 0)).im = _
    rw [hFormula,hSqrt,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero,
      Complex.exp_im,hPhase,Real.sin_int_mul_pi,mul_zero,mul_zero]
  refine ⟨?_,?_⟩
  · exact (Complex.imCLM.integrable_comp hi).congr (ae_of_all _ hPoint)
  · have hv := Complex.imCLM.integral_comp_comm hi
    change (∫ z : ℝ, (h z).im) = (∫ z, h z).im at hv
    simp_rw [hPoint] at hv
    exact hv.trans hZero

private theorem gaussianSine_exp_cosh_moments {t : ℝ} (ht : 0 < t) (n : ℕ) (m : ℤ) :
    Integrable (fun z : ℝ => gaussianSine t z * Real.exp ((m : ℝ)*z) * Real.cosh z^n) ∧
      (∫ z : ℝ, gaussianSine t z * Real.exp ((m : ℝ)*z) * Real.cosh z^n) = 0 := by
  induction n generalizing m with
  | zero => simpa only [pow_zero,mul_one] using gaussianSine_exp_moment ht m
  | succ n ih =>
    let f := fun z : ℝ => gaussianSine t z * Real.exp (((m+1 : ℤ) : ℝ)*z) * Real.cosh z^n
    let g := fun z : ℝ => gaussianSine t z * Real.exp (((m-1 : ℤ) : ℝ)*z) * Real.cosh z^n
    have h (z : ℝ) :
        gaussianSine t z * Real.exp ((m : ℝ)*z)*Real.cosh z^(n+1) = (f z+g z)/2 := by
      simp only [f,g,Int.cast_add,Int.cast_sub,Int.cast_one,add_mul,sub_mul,one_mul,
        Real.exp_add,Real.exp_sub,Real.exp_neg,div_eq_mul_inv,pow_succ]
      rw [Real.cosh_eq]
      rw [Real.exp_neg,div_eq_mul_inv]
      ring
    constructor
    · exact (((ih (m+1)).1.add (ih (m-1)).1).div_const 2).congr (ae_of_all _ fun z => (h z).symm)
    · simp_rw [h]
      change (∫ z : ℝ, (f+g) z/2) = _
      rw [integral_div]
      change ((∫ z : ℝ, f z+g z)/2) = _
      have hfi : Integrable f := (ih (m+1)).1
      have hgi : Integrable g := (ih (m-1)).1
      have hf₀ : (∫ z, f z) = 0 := (ih (m+1)).2
      have hg₀ : (∫ z, g z) = 0 := (ih (m-1)).2
      rw [integral_add hfi hgi,hf₀,hg₀,add_zero,zero_div]

private theorem gaussianSine_cosh_sinh_moments_full {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Integrable (fun z : ℝ => gaussianSine t z * Real.sinh z * Real.cosh z^n) ∧
      (∫ z : ℝ, gaussianSine t z * Real.sinh z * Real.cosh z^n) = 0 := by
  let f := fun z : ℝ => gaussianSine t z * Real.exp ((↑(1 : ℤ) : ℝ)*z)*Real.cosh z^n
  let g := fun z : ℝ => gaussianSine t z * Real.exp ((↑(-1 : ℤ) : ℝ)*z)*Real.cosh z^n
  have h (z : ℝ) : gaussianSine t z*Real.sinh z*Real.cosh z^n = (f z-g z)/2 := by
    simp only [f,g,Real.sinh_eq,Int.cast_neg,Int.cast_one,one_mul,neg_mul]
    ring
  have hf := gaussianSine_exp_cosh_moments ht n 1
  have hg := gaussianSine_exp_cosh_moments ht n (-1)
  constructor
  · exact ((hf.1.sub hg.1).div_const 2).congr (ae_of_all _ fun z => (h z).symm)
  · simp_rw [h]
    change (∫ z : ℝ, (f-g) z/2) = _
    rw [integral_div]
    change ((∫ z : ℝ, f z-g z)/2) = _
    have hfi : Integrable f := hf.1
    have hgi : Integrable g := hg.1
    have hf₀ : (∫ z, f z) = 0 := hf.2
    have hg₀ : (∫ z, g z) = 0 := hg.2
    rw [integral_sub hfi hgi,hf₀,hg₀,sub_self,zero_div]

theorem gaussianSine_cosh_sinh_moments {t : ℝ} (ht : 0 < t) (n : ℕ) :
    IntegrableOn (fun z : ℝ => gaussianSine t z*Real.sinh z*Real.cosh z^n) (Ioi 0) ∧
      (∫ z in Ioi (0 : ℝ), gaussianSine t z*Real.sinh z*Real.cosh z^n) = 0 := by
  let f := fun z : ℝ => gaussianSine t z*Real.sinh z*Real.cosh z^n
  have he (z : ℝ) : f (-z) = f z := by
    simp only [f,gaussianSine,neg_sq,mul_neg,neg_div,Real.sin_neg,Real.sinh_neg,Real.cosh_neg,
      mul_neg,neg_mul,neg_neg]
  have h := gaussianSine_cosh_sinh_moments_full ht n
  refine ⟨h.1.integrableOn,?_⟩
  have hSplit := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic h.1
  rw [compl_Iic] at hSplit
  have hRefl : ∫ z in Iic (0 : ℝ), f z = ∫ z in Ioi (0 : ℝ), f z := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic.symm, ← integral_indicator measurableSet_Iio,
      ← integral_indicator measurableSet_Ioi, ← integral_neg_eq_self]
    congr 1
    ext z
    by_cases hz : 0 < z
    · rw [indicator_of_mem (mem_Iio.mpr (neg_lt_zero.mpr hz)), indicator_of_mem hz, he]
    · rw [indicator_of_notMem (fun hz' => hz (neg_lt_zero.mp hz')), indicator_of_notMem hz]
  change (∫ z in Iic (0 : ℝ), f z)+(∫ z in Ioi (0 : ℝ), f z) = ∫ z, f z at hSplit
  have h₀ : (∫ z, f z) = 0 := h.2
  rw [hRefl,h₀] at hSplit
  change (∫ z in Ioi (0 : ℝ), f z) = 0
  linarith

theorem exp_neg_taylor_bound (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    |Real.exp (-x) - ∑ j ∈ Finset.range (n+1), (-x)^j / (j.factorial : ℝ)| ≤
      x^(n+1) / ((n+1).factorial : ℝ) := by
  rcases eq_or_lt_of_le hx with rfl|hx'
  · have hSum : (∑ j ∈ Finset.range (n+1), (-(0:ℝ))^j / (j.factorial : ℝ)) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj
        simp [zero_pow hj]
      · simp
    rw [hSum]
    simp
  · have hn : (0 : ℝ) ≠ -x := by linarith
    obtain ⟨y,hy,hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hn
      Real.contDiff_exp.contDiffOn
    have hP : taylorWithinEval Real.exp n (uIcc 0 (-x)) 0 (-x) =
        ∑ j ∈ Finset.range (n+1), (-x)^j / (j.factorial : ℝ) := by
      rw [taylor_within_apply]
      apply Finset.sum_congr rfl
      intro j hj
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hn)
        Real.contDiff_exp.contDiffAt left_mem_uIcc,iteratedDeriv_eq_iterate,Real.iter_deriv_exp,
        Real.exp_zero,smul_eq_mul,sub_zero,mul_one,div_eq_mul_inv,mul_comm]
    rw [hP,iteratedDeriv_eq_iterate,Real.iter_deriv_exp,sub_zero] at hrem
    rw [hrem,abs_div,abs_mul,abs_of_nonneg (Real.exp_pos _).le,abs_pow,abs_neg,abs_of_nonneg hx,
      abs_of_nonneg (Nat.cast_nonneg _)]
    have hy' : y < 0 := by
      have h : -x ≤ (0 : ℝ) := by linarith
      rw [uIoo_of_ge h] at hy
      exact hy.2
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (pow_nonneg hx _) (Real.exp_le_one_iff.mpr hy'.le)) (Nat.cast_nonneg _)

private def hwOscillatoryFactor (t z : ℝ) : ℝ := gaussianSine t z * Real.sinh z

private def hwIntegral (t r : ℝ) : ℝ :=
  ∫ z in Ioi (0 : ℝ), Real.exp (-r*Real.cosh z) * hwOscillatoryFactor t z

private def hwScale (t : ℝ) : ℝ := Real.exp (Real.pi^2/(2*t)) / Real.sqrt (2*Real.pi^3*t)

private theorem hwScale_pos {t : ℝ} (ht : 0 < t) : 0 < hwScale t := by
  unfold hwScale
  exact div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))

private theorem hartmanWatson_eq (t r : ℝ) : hartmanWatson r t = r * hwScale t * hwIntegral t r := by
  unfold hartmanWatson hwScale hwIntegral
  rw [mul_div_assoc]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z hz
  change Real.exp (-z^2/(2*t)-r*Real.cosh z)*Real.sinh z*Real.sin (Real.pi*z/t) =
    Real.exp (-r*Real.cosh z)*hwOscillatoryFactor t z
  unfold hwOscillatoryFactor gaussianSine
  rw [sub_eq_add_neg,Real.exp_add]
  ring

private theorem integrable_hwKernel {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) :
    IntegrableOn (fun z => Real.exp (-r*Real.cosh z)*hwOscillatoryFactor t z) (Ioi 0) := by
  have h : IntegrableOn (hwOscillatoryFactor t) (Ioi 0) := by
    change IntegrableOn (fun z => gaussianSine t z * Real.sinh z) (Ioi 0)
    simpa only [pow_zero,mul_one] using (gaussianSine_cosh_sinh_moments ht 0).1
  refine h.norm.mono' (by unfold hwOscillatoryFactor gaussianSine; fun_prop) (ae_of_all _ fun z => ?_)
  change ‖Real.exp (-r*Real.cosh z)*hwOscillatoryFactor t z‖ ≤ ‖hwOscillatoryFactor t z‖
  rw [norm_mul,Real.norm_eq_abs (Real.exp _),abs_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [Real.cosh_pos z]))

theorem measurable_hartmanWatson (t : ℝ) : Measurable (fun r => hartmanWatson r t) := by
  have hH : Measurable (fun p : ℝ × ℝ => Real.exp (-p.1*Real.cosh p.2) * hwOscillatoryFactor t p.2) := by
    unfold hwOscillatoryFactor gaussianSine
    fun_prop
  have hI : Measurable (hwIntegral t) := hH.stronglyMeasurable.integral_prod_right'.measurable
  simp only [hartmanWatson_eq]
  exact (measurable_id.mul_const _).mul hI

theorem continuousOn_hartmanWatson {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun r => hartmanWatson r t) (Ici 0) := by
  have hOsc : IntegrableOn (hwOscillatoryFactor t) (Ioi 0) := by
    change IntegrableOn (fun z => gaussianSine t z * Real.sinh z) (Ioi 0)
    simpa only [pow_zero, mul_one] using
      (gaussianSine_cosh_sinh_moments ht 0).1
  have hInt : ContinuousOn (hwIntegral t) (Ici 0) := by
    apply continuousOn_of_dominated (bound := fun z => ‖hwOscillatoryFactor t z‖)
    · exact fun r hr => (integrable_hwKernel ht hr).aestronglyMeasurable
    · intro r hr
      exact ae_of_all _ fun z => by
        rw [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr)
            (Real.cosh_pos z).le))
    · exact hOsc.norm
    · exact ae_of_all _ fun z => by fun_prop
  simp only [hartmanWatson_eq]
  exact (continuous_id.mul continuous_const).continuousOn.mul hInt

theorem continuousAt_hartmanWatson_pair {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ContinuousAt (fun p : ℝ × ℝ => hartmanWatson p.1 p.2) (r, t) := by
  let T := t + 1
  let U := Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) T
  let f : (ℝ × ℝ) → ℝ → ℝ := fun p z => Real.exp (-z^2/(2*p.2) - p.1 * Real.cosh z) *
    Real.sinh z * Real.sin (Real.pi * z / p.2)
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have hT : 0 < T := by dsimp [T]; linarith
  have hU : U ∈ 𝓝 (r,t) :=
    (isOpen_Ioi.prod isOpen_Ioo).mem_nhds ⟨hr, ht, by dsimp [T]; linarith⟩
  have hInt : ContinuousAt (fun p => ∫ z, f p z ∂μ) (r,t) := by
    apply continuousAt_of_dominated (bound := fun z => Real.exp T * Real.exp (-(4*T)⁻¹ * z^2))
    · exact Eventually.of_forall fun p => (show Continuous (fun z => f p z) by
        dsimp only [f]
        fun_prop).aestronglyMeasurable
    · filter_upwards [hU] with p hp
      apply ae_restrict_of_forall_mem measurableSet_Ioi
      intro z hz
      have hpr : 0 < p.1 := hp.1
      have hpt : 0 < p.2 := hp.2.1
      have hpT : p.2 < T := hp.2.2
      have hSinh : 0 ≤ Real.sinh z := (Real.sinh_pos_iff.mpr hz).le
      have hSinh' : Real.sinh z ≤ Real.exp z := by
        rw [Real.sinh_eq]
        linarith [Real.exp_pos z, Real.exp_pos (-z)]
      have hB : -z^2/(2*p.2) - p.1 * Real.cosh z + z ≤ T + -(4*T)⁻¹ * z^2 := by
        have hFirst : z^2 / (2*T) ≤ z^2 / (2*p.2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
        have hQ : -z^2/(2*T) + z ≤ T + -(4*T)⁻¹ * z^2 := by
          rw [← sub_nonneg]
          field_simp [hT.ne']
          nlinarith [sq_nonneg (z - 2*T)]
        simp only [neg_div] at hQ ⊢
        linarith [mul_nonneg hpr.le (Real.cosh_pos z).le]
      calc
        ‖f p z‖ = Real.exp (-z^2/(2*p.2) - p.1*Real.cosh z) * Real.sinh z *
            |Real.sin (Real.pi * z / p.2)| := by
          dsimp only [f]
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
            abs_of_nonneg hSinh]
        _ ≤ Real.exp (-z^2/(2*p.2) - p.1*Real.cosh z) * Real.sinh z :=
          mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le hSinh) (Real.abs_sin_le_one _)
        _ ≤ Real.exp (-z^2/(2*p.2) - p.1*Real.cosh z + z) := by
          rw [Real.exp_add]
          gcongr
        _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hB
    · exact ((integrable_exp_neg_mul_sq (b := (4*T)⁻¹) (by positivity)).const_mul _).integrableOn
    · exact ae_of_all _ fun z => by
        dsimp only [f]
        fun_prop (disch := positivity)
  have hScale : ContinuousAt (fun p : ℝ × ℝ => p.1 * Real.exp (Real.pi^2 / (2*p.2)) /
      Real.sqrt (2*Real.pi^3*p.2)) (r,t) := by
    fun_prop (disch := positivity)
  exact hScale.mul hInt

theorem integral_hartmanWatson_div_laplace_eq {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    (∫ r in Ioi (0 : ℝ), Real.exp (-s*r) * hartmanWatson r t / r) =
      (Real.exp (Real.pi^2/(2*t)) / Real.sqrt (2*Real.pi^3*t)) *
        ∫ z in Ioi (0 : ℝ),
          Real.exp (-z^2/(2*t)) * Real.sinh z * Real.sin (Real.pi*z/t) / (s + Real.cosh z) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let f : ℝ × ℝ → ℝ := fun p => Real.exp (-(s+Real.cosh p.2)*p.1) * hwOscillatoryFactor t p.2
  have hOsc : Integrable (hwOscillatoryFactor t) μ := by
    change IntegrableOn (fun z => gaussianSine t z * Real.sinh z) (Ioi 0)
    simpa only [pow_zero, mul_one] using (gaussianSine_cosh_sinh_moments ht 0).1
  have hfMeas : Measurable f := by unfold f hwOscillatoryFactor gaussianSine; fun_prop
  have hf : Integrable f (μ.prod μ) := by
    apply ((integrableOn_exp_neg_Ioi 0).mul_prod hOsc.norm).mono' hfMeas.aestronglyMeasurable
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hfMeas.norm (by
      unfold hwOscillatoryFactor gaussianSine
      fun_prop))).mpr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    exact ae_of_all _ fun z => by
      change ‖Real.exp (-(s+Real.cosh z)*r)*hwOscillatoryFactor t z‖ ≤
        Real.exp (-r)*‖hwOscillatoryFactor t z‖
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      have hr' : 0 < r := hr
      apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      nlinarith [mul_nonneg hr'.le (add_nonneg hs (sub_nonneg.mpr (Real.one_le_cosh z)))]
  have hFirst : (∫ r in Ioi (0 : ℝ), Real.exp (-s*r) * hartmanWatson r t / r) =
      hwScale t * ∫ r, ∫ z, f (r,z) ∂μ ∂μ := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hr' : 0 < r := hr
    change Real.exp (-s*r) * hartmanWatson r t / r = hwScale t * ∫ z, f (r,z) ∂μ
    rw [hartmanWatson_eq]
    have hEq : (∫ z, f (r,z) ∂μ) = Real.exp (-s*r) * hwIntegral t r := by
      rw [hwIntegral, ← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        simp only [f, neg_add, add_mul, Real.exp_add, mul_assoc, neg_mul,
          mul_comm (Real.cosh z) r]
    rw [hEq]
    field_simp [hr'.ne']
  have hSecond (z : ℝ) : (∫ r, f (r,z) ∂μ) = hwOscillatoryFactor t z / (s + Real.cosh z) := by
    have hPos : 0 < s + Real.cosh z := add_pos_of_nonneg_of_pos hs (Real.cosh_pos z)
    simp only [f]
    rw [integral_mul_const]
    change (∫ r in Ioi (0 : ℝ), Real.exp (-(s+Real.cosh z)*r)) * hwOscillatoryFactor t z = _
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hPos) 0]
    simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
    ring
  rw [hFirst, ← integral_prod _ hf, integral_prod_symm _ hf]
  simp_rw [hSecond, hwScale]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z hz
  unfold hwOscillatoryFactor gaussianSine
  ring

private theorem hwIntegral_large_bound {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) :
    |hwIntegral t r| ≤ Real.exp (-r) * (∫ z in Ioi (0 : ℝ), |hwOscillatoryFactor t z|) := by
  have h : IntegrableOn (hwOscillatoryFactor t) (Ioi 0) := by
    change IntegrableOn (fun z => gaussianSine t z * Real.sinh z) (Ioi 0)
    simpa only [pow_zero,mul_one] using (gaussianSine_cosh_sinh_moments ht 0).1
  calc
    _ ≤ ∫ z in Ioi (0 : ℝ), ‖Real.exp (-r*Real.cosh z)*hwOscillatoryFactor t z‖ := by
      rw [← Real.norm_eq_abs (hwIntegral t r)]
      apply norm_integral_le_integral_norm
    _ ≤ ∫ z in Ioi (0 : ℝ), Real.exp (-r)*‖hwOscillatoryFactor t z‖ := by
      apply integral_mono_ae (integrable_hwKernel ht hr).norm (h.norm.const_mul _)
      exact ae_of_all _ fun z => by
        change ‖Real.exp (-r*Real.cosh z)*hwOscillatoryFactor t z‖ ≤
          Real.exp (-r)*‖hwOscillatoryFactor t z‖
        rw [norm_mul,Real.norm_eq_abs (Real.exp _),abs_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (by nlinarith [mul_nonneg hr (sub_nonneg.mpr (Real.one_le_cosh z))])) (norm_nonneg _)
    _ = _ := by simp only [integral_const_mul,Real.norm_eq_abs]

private def hwNormMoment (t : ℝ) (n : ℕ) : ℝ :=
  ∫ z in Ioi (0 : ℝ), ‖hwOscillatoryFactor t z * Real.cosh z^n‖

private theorem hwNormMoment_nonneg (t : ℝ) (n : ℕ) : 0 ≤ hwNormMoment t n :=
  integral_nonneg (fun z => norm_nonneg _)

set_option maxHeartbeats 900000 in
private theorem hwIntegral_small_bound {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) (n : ℕ) :
    |hwIntegral t r| ≤ (r^(n+1)/((n+1).factorial : ℝ))*hwNormMoment t (n+1) := by
  let f := hwOscillatoryFactor t
  let k := fun z : ℝ => Real.exp (-r*Real.cosh z)*f z
  let c := fun j : ℕ => (-r)^j / (j.factorial : ℝ)
  let p := fun z : ℝ => ∑ j ∈ Finset.range (n+1), c j * (f z * Real.cosh z^j)
  have hMoment (j : ℕ) : IntegrableOn (fun z => f z * Real.cosh z^j) (Ioi 0) ∧
      (∫ z in Ioi (0 : ℝ), f z * Real.cosh z^j) = 0 := gaussianSine_cosh_sinh_moments ht j
  have hp : IntegrableOn p (Ioi 0) := integrable_finsetSum _ (fun j _ => (hMoment j).1.const_mul _)
  have hZero : (∫ z in Ioi (0 : ℝ), p z) = 0 := by
    dsimp only [p]
    rw [integral_finsetSum _ (fun j _ => (hMoment j).1.const_mul _)]
    exact Finset.sum_eq_zero (fun j _ => by rw [integral_const_mul,(hMoment j).2,mul_zero])
  have hk : IntegrableOn k (Ioi 0) := integrable_hwKernel ht hr
  have hPoly (z : ℝ) : p z = f z * (∑ j ∈ Finset.range (n+1), (-1*(r*Real.cosh z))^j / (j.factorial : ℝ)) := by
    simp only [p,Finset.mul_sum,c,neg_one_mul,neg_mul,mul_pow]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hBound (z : ℝ) : ‖k z-p z‖ ≤
      (r^(n+1)/((n+1).factorial : ℝ))*‖f z * Real.cosh z^(n+1)‖ := by
    have hC : 0 ≤ Real.cosh z := (Real.cosh_pos z).le
    have h := exp_neg_taylor_bound (r*Real.cosh z) (mul_nonneg hr hC) n
    rw [hPoly,show k z = f z * Real.exp (-(r*Real.cosh z)) by
      dsimp only [k]; rw [neg_mul,mul_comm], ← mul_sub,norm_mul,Real.norm_eq_abs (_ - _),norm_mul,
      Real.norm_eq_abs (Real.cosh z ^ (n+1)),abs_of_nonneg (pow_nonneg hC _)]
    calc
      _ ≤ ‖f z‖ * ((r*Real.cosh z)^(n+1)/((n+1).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (by simpa only [neg_one_mul] using h) (norm_nonneg _)
      _ = _ := by rw [mul_pow]; ring
  have hEq : |hwIntegral t r| = ‖∫ z in Ioi (0 : ℝ), k z-p z‖ := by
    rw [integral_sub hk hp,hZero,sub_zero,Real.norm_eq_abs]
    rfl
  rw [hEq]
  exact (norm_integral_le_integral_norm _).trans <| by
    rw [hwNormMoment,← integral_const_mul]
    exact integral_mono_ae (hk.sub hp).norm ((hMoment (n+1)).1.norm.const_mul _) (ae_of_all _ hBound)

theorem hartmanWatson_small_bound {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≥ 0, |hartmanWatson r t| ≤ C * r^(n+2) := by
  let C := hwScale t * hwNormMoment t (n+1) / ((n+1).factorial : ℝ)
  refine ⟨C,div_nonneg (mul_nonneg (hwScale_pos ht).le (hwNormMoment_nonneg t _)) (Nat.cast_nonneg _),?_⟩
  intro r hr
  rw [hartmanWatson_eq,abs_mul,abs_mul,abs_of_nonneg hr,abs_of_pos (hwScale_pos ht)]
  refine (mul_le_mul_of_nonneg_left (hwIntegral_small_bound ht hr n) (mul_nonneg hr (hwScale_pos ht).le)).trans_eq ?_
  dsimp only [C]
  rw [show n+2 = n+1+1 by omega,pow_succ]
  ring

theorem hartmanWatson_large_bound {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≥ 0, |hartmanWatson r t| ≤ C * r * Real.exp (-r) := by
  let A := ∫ z in Ioi (0 : ℝ), |hwOscillatoryFactor t z|
  refine ⟨hwScale t*A,mul_nonneg (hwScale_pos ht).le (integral_nonneg (fun _ => abs_nonneg _)),?_⟩
  intro r hr
  rw [hartmanWatson_eq,abs_mul,abs_mul,abs_of_nonneg hr,abs_of_pos (hwScale_pos ht)]
  exact (mul_le_mul_of_nonneg_left (hwIntegral_large_bound ht hr) (mul_nonneg hr (hwScale_pos ht).le)).trans_eq (by ring)

theorem integrable_hartmanWatson_rpow {t : ℝ} (ht : 0 < t) (s : ℝ) :
    IntegrableOn (fun r => r^s * hartmanWatson r t) (Ioi (0 : ℝ)) := by
  have hMeas : Measurable (fun r : ℝ => r^s * hartmanWatson r t) :=
    (measurable_id.pow_const s).mul (measurable_hartmanWatson t)
  have hLocal : IntegrableOn (fun r => r^s * hartmanWatson r t) (Ioc (0 : ℝ) 1) := by
    obtain ⟨n,hn⟩ := exists_nat_gt (-s)
    obtain ⟨C,hC,hBound⟩ := hartmanWatson_small_bound ht n
    have hConst : IntegrableOn (fun _ : ℝ => C) (Ioc (0 : ℝ) 1) :=
      continuous_const.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine hConst.mono' hMeas.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ fun r hr => by
      change ‖r^s*hartmanWatson r t‖ ≤ C
      have hr₀ : 0 < r := hr.1
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hr₀.le _),Real.norm_eq_abs]
      calc
        _ ≤ r^s*(C*r^(n+2)) := mul_le_mul_of_nonneg_left (hBound r hr₀.le) (Real.rpow_nonneg hr₀.le _)
        _ = C * r^(s + ((n+2 : ℕ) : ℝ)) := by
          rw [Real.rpow_add hr₀,Real.rpow_natCast]
          ring
        _ ≤ _ := mul_le_of_le_one_right hC (Real.rpow_le_one hr₀.le hr.2 (by push_cast; linarith))
  have hTail : IntegrableOn (fun r => r^s * hartmanWatson r t) (Ioi (1 : ℝ)) := by
    obtain ⟨n,hn⟩ := exists_nat_gt (s+1)
    obtain ⟨C,hC,hBound⟩ := hartmanWatson_large_bound ht
    have hDom : IntegrableOn (fun r : ℝ => C*(r^(n:ℝ)*Real.exp (-r))) (Ioi (1:ℝ)) := by
      have hI := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ)) (b := 1)
        (by linarith [Nat.cast_nonneg (α := ℝ) n]) one_pos one_pos
      simp only [Real.rpow_one,neg_mul,one_mul] at hI
      have hI' : IntegrableOn (fun r : ℝ => C*(r^(n:ℝ)*Real.exp (-r))) (Ioi (0:ℝ)) :=
        hI.const_mul C
      exact hI'.mono_set (Ioi_subset_Ioi zero_le_one)
    refine hDom.mono' hMeas.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun r hr => by
      change ‖r^s*hartmanWatson r t‖ ≤ C*(r^(n:ℝ)*Real.exp (-r))
      have hr₀ : 0 < r := zero_lt_one.trans hr
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hr₀.le _),Real.norm_eq_abs]
      calc
        _ ≤ r^s*(C*r*Real.exp (-r)) := mul_le_mul_of_nonneg_left (hBound r hr₀.le) (Real.rpow_nonneg hr₀.le _)
        _ = C*(r^(s+1)*Real.exp (-r)) := by rw [Real.rpow_add hr₀,Real.rpow_one]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (mem_Ioi.mp hr).le hn.le) (Real.exp_pos _).le) hC
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact hLocal.union hTail

end KPZJT.Geometry
