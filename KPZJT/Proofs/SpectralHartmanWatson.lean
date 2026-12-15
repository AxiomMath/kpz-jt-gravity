module

public import KPZJT.Defs.Geometry
public import KPZJT.Proofs.SpectralMellin
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

public section

open MeasureTheory Set Filter
open scoped Topology

namespace KPZJT.Geometry

private noncomputable def hartmanSpectralWeight (t p : ℝ) : ℝ :=
  Real.exp (-(t/2)*p^2)*Real.sinh (Real.pi*p)

private noncomputable def hartmanSineTransform (t z : ℝ) : ℝ :=
  Real.sqrt (2*Real.pi/t)/2 * Real.exp ((Real.pi^2-z^2)/(2*t)) * Real.sin (Real.pi*z/t)

private theorem integrable_gaussianLinear {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Integrable (fun p : ℝ => Real.exp (-a*p^2+b*p)) := by
  have h : (-(a : ℂ)).re < 0 := by simpa using neg_neg_of_pos ha
  have hC := integrable_cexp_quadratic' h (b : ℂ) 0
  convert hC.re using 1
  funext p
  change Real.exp (-a*p^2+b*p) = (Complex.exp (-(a : ℂ)*(p : ℂ)^2+(b : ℂ)*(p : ℂ)+0)).re
  simp only [add_zero, ← Complex.ofReal_pow,← Complex.ofReal_neg,← Complex.ofReal_mul,
    ← Complex.ofReal_add, ← Complex.ofReal_exp,Complex.ofReal_re]

private theorem hartmanSpectralWeight_majorant {t : ℝ} (ht : 0 < t) :
    ∃ g : ℝ → ℝ, Integrable g ∧ ∀ p, |hartmanSpectralWeight t p| ≤ g p ∧
      |hartmanSpectralWeight t p*p| ≤ g p := by
  let a := t/2
  let b := Real.pi+1
  let g := fun p : ℝ => Real.exp (-a*p^2+b*p)+Real.exp (-a*p^2-b*p)
  have hA : 0 < a := by dsimp only [a]; positivity
  have hG : Integrable g := by
    have h := (integrable_gaussianLinear hA b).add (integrable_gaussianLinear hA (-b))
    convert h using 1
    funext p
    change Real.exp (-a*p^2+b*p)+Real.exp (-a*p^2-b*p) =
      Real.exp (-a*p^2+b*p)+Real.exp (-a*p^2+(-b)*p)
    rw [sub_eq_add_neg, show (-b)*p = -(b*p) by ring]
  refine ⟨g,hG,fun p => ?_⟩
  have hG' : Real.exp (-a*p^2+b*|p|) ≤ g p := by
    by_cases hp : 0 ≤ p
    · rw [abs_of_nonneg hp]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [abs_of_neg (lt_of_not_ge hp),mul_neg,← sub_eq_add_neg]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  have hSinh : |Real.sinh (Real.pi*p)| ≤ Real.exp (Real.pi*|p|) := by
    have h (x : ℝ) : |Real.sinh x| ≤ Real.exp |x| := by
      have h₁ : |Real.sinh x| ≤ Real.cosh x := by
        rw [abs_le]
        exact ⟨by linarith [Real.sinh_lt_cosh (-x),Real.sinh_neg x, Real.cosh_neg x],
          (Real.sinh_lt_cosh x).le⟩
      have hc : Real.cosh x ≤ Real.exp |x| := by
        rw [Real.cosh_eq]
        have h₂ := Real.exp_le_exp.mpr (le_abs_self x)
        have h₃ := Real.exp_le_exp.mpr (neg_le_abs x)
        linarith
      exact h₁.trans hc
    simpa only [abs_mul,abs_of_pos Real.pi_pos] using h (Real.pi*p)
  unfold hartmanSpectralWeight
  simp only [abs_mul,abs_of_pos (Real.exp_pos _)]
  change Real.exp (-a*p^2)*|Real.sinh (Real.pi*p)| ≤ _ ∧
    (Real.exp (-a*p^2)*|Real.sinh (Real.pi*p)|)*|p| ≤ _
  constructor
  · refine (mul_le_mul_of_nonneg_left hSinh (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact (Real.exp_le_exp.mpr (by dsimp only [b]; linarith [abs_nonneg p])).trans hG'
  · have hp : |p| ≤ Real.exp |p| := by linarith [Real.add_one_le_exp |p|]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hSinh (Real.exp_pos _).le) hp
      (abs_nonneg _) (by positivity)).trans ?_
    rw [← Real.exp_add,← Real.exp_add]
    apply le_trans _ hG'
    apply Real.exp_le_exp.mpr
    dsimp only [b]
    rw [add_mul, one_mul, ← add_assoc]

private theorem integrable_hartmanSpectralWeight {t : ℝ} (ht : 0 < t) :
    Integrable (hartmanSpectralWeight t) ∧ Integrable (fun p => hartmanSpectralWeight t p*p) := by
  obtain ⟨g,hg,h⟩ := hartmanSpectralWeight_majorant ht
  have hm : Continuous (hartmanSpectralWeight t) := by unfold hartmanSpectralWeight; fun_prop
  exact ⟨hg.mono' hm.aestronglyMeasurable (ae_of_all _ fun p => (h p).1),
    hg.mono' (hm.mul continuous_id).aestronglyMeasurable (ae_of_all _ fun p => (h p).2)⟩

theorem integrable_hartmanFourierWeight {t : ℝ} (ht : 0 < t) :
    Integrable (fun p : ℝ => Real.exp (-(t/2)*p^2)*Real.sinh (Real.pi*p)*p) :=
  (integrable_hartmanSpectralWeight ht).2

private theorem full_gaussianSine_integral {t : ℝ} (ht : 0 < t) (z : ℝ) :
    (∫ p : ℝ, Real.exp (-(t/2)*p^2+Real.pi*p)*Real.sin (z*p)) =
      Real.sqrt (2*Real.pi/t)*Real.exp ((Real.pi^2-z^2)/(2*t))*Real.sin (Real.pi*z/t) := by
  let a := t/2
  let b : ℂ := -(a : ℂ)
  let c : ℂ := (Real.pi : ℂ)+(z : ℂ)*Complex.I
  let F := fun p : ℝ => Complex.exp (b*(p : ℂ)^2+c*(p : ℂ)+0)
  have ha : 0 < a := by dsimp only [a]; positivity
  have hb : b.re < 0 := by dsimp only [b]; simpa using neg_neg_of_pos ha
  have hI : Integrable F := integrable_cexp_quadratic' hb c 0
  have hF (p : ℝ) : (F p).im = Real.exp (-(t/2)*p^2+Real.pi*p)*Real.sin (z*p) := by
    simp only [F,b,c,Complex.exp_im,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.zero_re,Complex.zero_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,← Complex.ofReal_pow, mul_zero,zero_mul,sub_zero,add_zero,zero_add,
      neg_zero,one_mul,mul_one,a]
  have hDen : (4 : ℂ)*b = ((-2*t : ℝ) : ℂ) := by dsimp only [b,a]; push_cast; ring
  have hComp : 0-c^2/(4*b) =
      (((Real.pi^2-z^2)/(2*t) : ℝ) : ℂ)+((Real.pi*z/t : ℝ) : ℂ)*Complex.I := by
    rw [hDen]
    push_cast
    dsimp only [c]
    field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
    ring_nf
    rw [Complex.I_sq]
    ring
  have hSqrt : ((Real.pi : ℂ)/ -b)^(1/2 : ℂ) = (Real.sqrt (2*Real.pi/t) : ℂ) := by
    dsimp only [b,a]
    rw [neg_neg,← Complex.ofReal_div,show Real.pi/(t/2) = 2*Real.pi/t by ring,Real.sqrt_eq_rpow]
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
      (Complex.ofReal_cpow (by positivity : 0 ≤ 2*Real.pi/t) (1/2 : ℝ)).symm
  have hc := Complex.imCLM.integral_comp_comm hI
  change (∫ p, (F p).im) = (∫ p, F p).im at hc
  simp_rw [hF] at hc
  rw [hc,show (∫ p, F p) = _ from integral_cexp_quadratic hb c 0,hSqrt,hComp]
  simp only [Complex.mul_im,Complex.exp_im,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_add,add_zero,zero_mul,mul_zero,
    one_mul,mul_one,sub_zero]
  ring

private theorem hartmanSineTransform_integral {t : ℝ} (ht : 0 < t) (z : ℝ) :
    (∫ p in Ioi (0 : ℝ), hartmanSpectralWeight t p*Real.sin (z*p)) = hartmanSineTransform t z := by
  let F := fun p : ℝ => hartmanSpectralWeight t p*Real.sin (z*p)
  let G := fun p : ℝ => Real.exp (-(t/2)*p^2+Real.pi*p)*Real.sin (z*p)
  have hiF : Integrable F := (integrable_hartmanSpectralWeight ht).1.mono
    (by unfold F hartmanSpectralWeight; fun_prop)
      (ae_of_all _ fun p => by
        change ‖hartmanSpectralWeight t p*Real.sin (z*p)‖ ≤ _
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _))
  have hiG : Integrable G := (integrable_gaussianLinear (div_pos ht two_pos) Real.pi).mono'
    (by unfold G; fun_prop)
      (ae_of_all _ fun p => by
        change ‖Real.exp (-(t/2)*p^2+Real.pi*p)*Real.sin (z*p)‖ ≤ _
        rw [norm_mul,Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_sin_le_one _))
  have hGneg : Integrable (fun p => G (-p)) := hiG.comp_neg
  have hh (p : ℝ) : F p = (G p+G (-p))/2 := by
    dsimp only [F,G,hartmanSpectralWeight]
    rw [mul_neg (Real.pi), mul_neg z, Real.sin_neg, neg_sq, Real.sinh_eq, Real.exp_add,Real.exp_add,Real.exp_neg]
    ring
  have hEven (p : ℝ) : F (-p) = F p := by
    simp only [F,hartmanSpectralWeight,neg_sq,mul_neg,Real.sinh_neg,Real.sin_neg,mul_neg,neg_mul,neg_neg]
  have hFull : (∫ p, F p) = 2*∫ p in Ioi (0 : ℝ), F p := by
    rw [← integral_add_compl (s := Ioi 0) measurableSet_Ioi hiF,compl_Ioi,← neg_zero,
      ← integral_comp_neg_Ioi]
    simp only [neg_zero,hEven]
    ring
  have hInt : (∫ p, F p) = ∫ p, G p := by
    simp_rw [hh]
    rw [integral_div,integral_add hiG hGneg,integral_neg_eq_self]
    ring
  rw [full_gaussianSine_integral ht] at hInt
  change (∫ p in Ioi (0 : ℝ), F p) = _
  rw [hartmanSineTransform]
  linarith

private theorem hasDerivAt_hartmanSineTransform {t : ℝ} (ht : 0 < t) (z : ℝ) :
    HasDerivAt (hartmanSineTransform t)
      (∫ p in Ioi (0 : ℝ), hartmanSpectralWeight t p*p*Real.cos (z*p)) z := by
  let F := fun z p => hartmanSpectralWeight t p*Real.sin (z*p)
  let D := fun z p => hartmanSpectralWeight t p*p*Real.cos (z*p)
  obtain ⟨g,hg,hG⟩ := hartmanSpectralWeight_majorant ht
  have hFm (z : ℝ) : Continuous (F z) := by unfold F hartmanSpectralWeight; fun_prop
  have hDm (z : ℝ) : Continuous (D z) := by unfold D hartmanSpectralWeight; fun_prop
  have hFb (z : ℝ) (p : ℝ) : ‖F z p‖ ≤ g p := by
    unfold F
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)).trans (hG p).1
  have hDb (z : ℝ) (p : ℝ) : ‖D z p‖ ≤ g p := by
    unfold D
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans (hG p).2
  have hD (p z : ℝ) : HasDerivAt (fun x => F x p) (D z p) z := by
    have h := (((hasDerivAt_id z).mul_const p).sin).const_mul (hartmanSpectralWeight t p)
    convert h using 1 <;> simp [F,D] <;> ring
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure ℝ).restrict (Ioi 0)) (F := F) (F' := D)
    (s := univ) univ_mem (Eventually.of_forall fun w => (hFm w).aestronglyMeasurable)
    ((hg.mono' (hFm z).aestronglyMeasurable (Eventually.of_forall (hFb z))).integrableOn)
    ((hDm z).aestronglyMeasurable) (ae_of_all _ fun p w _ => hDb w p) hg.integrableOn
    (ae_of_all _ fun p w _ => hD p w)
  exact h.2.congr_of_eventuallyEq (Eventually.of_forall fun w => (hartmanSineTransform_integral ht w).symm)

private theorem hartmanSineTransform_gaussian_bound {t : ℝ} (ht : 0 < t) (z : ℝ) :
    |hartmanSineTransform t z| ≤ (Real.sqrt (2*Real.pi/t)/2 * Real.exp (Real.pi^2/(2*t))) *
      Real.exp (-z^2/(2*t)) := by
  have hSplit : (Real.pi^2-z^2)/(2*t) = Real.pi^2/(2*t)+(-z^2/(2*t)) := by ring
  unfold hartmanSineTransform
  rw [hSplit,Real.exp_add]
  simp only [abs_mul,abs_of_nonneg (show 0 ≤ Real.sqrt (2*Real.pi/t)/2 by positivity),
    abs_of_pos (Real.exp_pos _),← mul_assoc]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

private theorem hartmanSineTransform_integrable {t : ℝ} (ht : 0 < t) :
    Integrable (hartmanSineTransform t) := by
  let a := (2*t)⁻¹
  have ha : 0 < a := by dsimp only [a]; positivity
  have hg := integrable_gaussianLinear ha 0
  have hg' : Integrable (fun z : ℝ => Real.exp (-z^2/(2*t))) := by
    convert hg using 1
    funext z
    dsimp only [a]
    congr 1
    ring
  have hc : Continuous (hartmanSineTransform t) := by unfold hartmanSineTransform; fun_prop
  exact (hg'.const_mul (Real.sqrt (2*Real.pi/t)/2 * Real.exp (Real.pi^2/(2*t)))).mono'
    hc.aestronglyMeasurable (ae_of_all _ fun z => hartmanSineTransform_gaussian_bound ht z)

/-- The Fourier representation of the Hartman–Watson function in terms of imaginary-order
modified Bessel functions. -/
theorem hartmanWatson_spectral {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    let W := fun p : ℝ => Real.exp (-(t/2)*p^2)*Real.sinh (Real.pi*p)*p*besselImag (p/2) r
    IntegrableOn W (Ioi 0) ∧ hartmanWatson r t = (∫ p in Ioi (0 : ℝ), W p)/Real.pi^2 := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let W := fun p : ℝ => hartmanSpectralWeight t p*p
  let K := fun z : ℝ => Real.exp (-r*Real.cosh z)
  let F := fun (p z : ℝ) => W p*K z*Real.cos (z*p)
  let S := hartmanSineTransform t
  let D := fun z => ∫ p, W p*Real.cos (z*p) ∂μ
  have hW : Integrable W μ := (integrable_hartmanSpectralWeight ht).2.integrableOn
  have hK : Integrable K μ := by
    change IntegrableOn K (Ioi (0 : ℝ))
    simpa [K] using besselImag_integrableOn 0 r hr
  have hF : Integrable (Function.uncurry F) (μ.prod μ) := by
    refine (hW.mul_prod hK).mono (by unfold F W K hartmanSpectralWeight Function.uncurry; fun_prop)
      (ae_of_all _ fun p => ?_)
    change ‖W p.1*K p.2*Real.cos (p.2*p.1)‖ ≤ ‖W p.1*K p.2‖
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  have hFp (p : ℝ) : (∫ z, F p z ∂μ) = W p*besselImag (p/2) r := by
    change (∫ z, W p*K z*Real.cos (z*p) ∂μ) = _
    rw [show (fun z => W p*K z*Real.cos (z*p)) =
        (fun z => W p*(K z*Real.cos (2*(p/2)*z))) by funext z; rw [show z*p = 2*(p/2)*z by ring,mul_assoc],
      integral_const_mul,besselImag]
  have hFz (z : ℝ) : (∫ p, F p z ∂μ) = K z*D z := by
    change (∫ p, W p*K z*Real.cos (z*p) ∂μ) = _
    rw [show (fun p => W p*K z*Real.cos (z*p)) =
        (fun p => K z*(W p*Real.cos (z*p))) by funext p; ring,integral_const_mul]
  have hInt : Integrable (fun p => W p*besselImag (p/2) r) μ :=
    hF.integral_prod_left.congr (ae_of_all _ hFp)
  have hKD : Integrable (fun z => K z*D z) μ :=
    hF.swap.integral_prod_left.congr (ae_of_all _ hFz)
  have hFK : (∫ p, W p*besselImag (p/2) r ∂μ) = ∫ z, K z*D z ∂μ := by
    simp_rw [← hFp,← hFz]
    exact integral_integral_swap hF
  let H := fun z => K z*(r*Real.sinh z)*S z
  have hH : Integrable H μ := by
    have hCont : Continuous H := by unfold H K S hartmanSineTransform; fun_prop
    have hS : Integrable S μ := (hartmanSineTransform_integrable ht).integrableOn
    refine hS.mono
      hCont.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun z hz => ?_))
    have hz₀ : 0 ≤ z := le_of_lt hz
    have hRN : 0 ≤ r*Real.sinh z := mul_nonneg hr.le (Real.sinh_nonneg_iff.mpr hz₀)
    have h₁ : r*Real.sinh z ≤ Real.exp (r*Real.cosh z) := by
      linarith [mul_le_mul_of_nonneg_left (Real.sinh_lt_cosh z).le hr.le,
        Real.add_one_le_exp (r*Real.cosh z)]
    have hh : K z*(r*Real.sinh z) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (-r*Real.cosh z)).le
      simpa only [K,neg_mul,← Real.exp_add,neg_add_cancel,Real.exp_zero] using h
    unfold H
    rw [norm_mul,Real.norm_of_nonneg (mul_nonneg (by unfold K; positivity) hRN),mul_comm]
    exact mul_le_of_le_one_right (norm_nonneg _) hh
  have hD (z : ℝ) : HasDerivAt S (D z) z := hasDerivAt_hartmanSineTransform ht z
  have hPrim (z : ℝ) : HasDerivAt (fun x => K x*S x) (K z*D z-H z) z := by
    have hKz : HasDerivAt K (K z*(-r*Real.sinh z)) z := ((Real.hasDerivAt_cosh z).const_mul (-r)).exp
    convert hKz.mul (hD z) using 1
    dsimp only [H]
    ring
  have hLim : Tendsto (fun z => K z*S z) atTop (𝓝 0) := by
    let c := Real.sqrt (2*Real.pi/t)/2 * Real.exp (Real.pi^2/(2*t))
    have hg : Tendsto (fun z : ℝ => Real.exp (-z^2/(2*t))) atTop (𝓝 0) := by
      apply Real.tendsto_exp_atBot.comp
      have hP : Tendsto (fun z : ℝ => z^2) atTop atTop := tendsto_pow_atTop (by decide)
      have h := tendsto_neg_atTop_atBot.comp (hP.atTop_mul_const (by positivity : 0 < (2*t)⁻¹))
      convert h using 1
      funext z
      simp only [Function.comp_apply]
      ring
    refine squeeze_zero_norm (fun z => ?_) (by simpa only [mul_zero] using hg.const_mul c)
    rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ K z from Real.exp_nonneg _)]
    have hKz : K z ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (Real.cosh_pos z).le)
    exact (mul_le_of_le_one_left (norm_nonneg _) hKz).trans (hartmanSineTransform_gaussian_bound ht z)
  have h0 : S 0 = 0 := by simp [S,hartmanSineTransform]
  have hEval := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun z _ => hPrim z) (hKD.sub hH) hLim
  rw [h0,mul_zero,sub_zero,integral_sub hKD hH,sub_eq_zero] at hEval
  have hfac : Real.sqrt (2*Real.pi/t)/2/Real.pi^2 = (Real.sqrt (2*Real.pi^3*t))⁻¹ := by
    have hprod : Real.sqrt (2*Real.pi/t)*Real.sqrt (2*Real.pi^3*t) = 2*Real.pi^2 := by
      rw [← Real.sqrt_mul (by positivity),show (2*Real.pi/t)*(2*Real.pi^3*t) = (2*Real.pi^2)^2 by field_simp,
        Real.sqrt_sq (by positivity)]
    field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2*Real.pi^3*t)).ne']
    linarith
  refine ⟨hInt, ?_⟩
  change hartmanWatson r t = (∫ p, W p*besselImag (p/2) r ∂μ)/Real.pi^2
  rw [hFK,hEval,← integral_div,hartmanWatson,← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  have hSplit : (Real.pi^2-z^2)/(2*t) = Real.pi^2/(2*t)+(-z^2/(2*t)) := by ring
  have hF := hfac
  dsimp only [H,K,S,hartmanSineTransform]
  rw [hSplit,Real.exp_add]
  have hRearr : Real.exp (-(z^2)/(2*t)-r*Real.cosh z) =
      Real.exp (-(z^2)/(2*t))*Real.exp (-r*Real.cosh z) := by
    rw [sub_eq_add_neg,Real.exp_add]
    congr 1
    ring
  rw [hRearr]
  simp only [div_eq_mul_inv] at hF ⊢
  linear_combination
    -(r * Real.exp (Real.pi^2 * (2*t)⁻¹) * Real.exp (-(z^2) * (2*t)⁻¹) *
      Real.exp (-r*Real.cosh z) * Real.sinh z * Real.sin (Real.pi*z*t⁻¹)) * hF

end KPZJT.Geometry
