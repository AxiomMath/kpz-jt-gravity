module

public import KPZJT.Claims.SpectralTransfer
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

public section

open MeasureTheory Set
open scoped Matrix ComplexConjugate

namespace KPZJT

theorem besselImag_integrableOn (p r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun t => Real.exp (-r * Real.cosh t) * Real.cos (2 * p * t)) (Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) 0).mono' (by fun_prop) ?_
  apply (ae_restrict_iff' measurableSet_Ioi).2
  filter_upwards with t ht
  have htc : t ≤ Real.cosh t :=
    (Real.self_le_sinh_iff.2 (le_of_lt ht)).trans (Real.sinh_lt_cosh _).le
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left htc (neg_nonpos.mpr hr.le)))

@[expose] noncomputable def gammaLogIntegrand (a : ℂ) (s : ℝ) : ℂ :=
  Complex.exp ((s : ℂ) * a - (Real.exp s : ℂ))

private theorem gammaLogIntegrand_formula (a : ℂ) (s : ℝ) :
    Real.exp s • (↑(Real.exp (-Real.exp s)) * (↑(Real.exp s) : ℂ) ^ (a - 1)) =
      gammaLogIntegrand a s := by
  rw [gammaLogIntegrand, Complex.real_smul,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos s).ne'),
    ← Complex.ofReal_log (Real.exp_pos s).le, Real.log_exp, Complex.ofReal_exp s,
    Complex.ofReal_exp (-Real.exp s), Complex.ofReal_neg, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_exp]
  ring

theorem gammaLogIntegrand_integrable {a : ℂ} (ha : 0 < a.re) :
    Integrable (gammaLogIntegrand a) := by
  have h := (integrable_comp_exp
    (fun x : ℝ => ↑(Real.exp (-x)) * (x : ℂ) ^ (a - 1))).2
      (Complex.GammaIntegral_convergent ha)
  simpa only [gammaLogIntegrand_formula] using h

theorem integral_gammaLogIntegrand {a : ℂ} (ha : 0 < a.re) :
    (∫ s, gammaLogIntegrand a s) = Complex.Gamma a := by
  rw [Complex.Gamma_eq_integral ha, Complex.GammaIntegral]
  simpa only [gammaLogIntegrand_formula] using
    integral_comp_exp (fun x : ℝ => ↑(Real.exp (-x)) * (x : ℂ) ^ (a - 1))

private noncomputable def mellinCoordinates : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ where
  toFun z := (-z.1 / 2 + z.2, -z.1 / 2 - z.2)
  map_add' z w := by ext <;> simp <;> ring
  map_smul' c z := by ext <;> simp <;> ring

private theorem mellinCoordinates_det : LinearMap.det mellinCoordinates = 1 := by
  let b := Module.Basis.finTwoProd ℝ
  have hm : LinearMap.toMatrix b b mellinCoordinates = !![-(1 : ℝ)/2, 1; -1/2, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [b, LinearMap.toMatrix_apply, mellinCoordinates]
  rw [← LinearMap.det_toMatrix b, hm, Matrix.det_fin_two]
  norm_num

private theorem mellinCoordinates_preservesVolume :
    MeasurePreserving mellinCoordinates (volume : Measure (ℝ × ℝ)) volume := by
  let _ : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  refine ⟨mellinCoordinates.continuous_of_finiteDimensional.measurable, ?_⟩
  have hn : LinearMap.det mellinCoordinates ≠ 0 := by simp [mellinCoordinates_det]
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn, mellinCoordinates_det]
  simp

private theorem mellinCoordinates_embedding : MeasurableEmbedding mellinCoordinates := by
  refine mellinCoordinates.continuous_of_finiteDimensional.measurableEmbedding (fun z w h => ?_)
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  change -z.1 / 2 + z.2 = -w.1 / 2 + w.2 at h1
  change -z.1 / 2 - z.2 = -w.1 / 2 - w.2 at h2
  exact Prod.ext (by linarith) (by linarith)

private noncomputable def mellinKernel (x p : ℝ) (z : ℝ × ℝ) : ℂ :=
  gammaLogIntegrand ((x : ℂ) + Complex.I * p) (mellinCoordinates z).1 *
    gammaLogIntegrand ((x : ℂ) - Complex.I * p) (mellinCoordinates z).2

private theorem mellinKernel_re (x p phi t : ℝ) : (mellinKernel x p (phi,t)).re =
    Real.exp (-x * phi) * Real.exp (-(2 * Real.exp (-phi/2)) * Real.cosh t) *
      Real.cos (2 * p * t) := by
  rw [mellinKernel, gammaLogIntegrand, gammaLogIntegrand, ← Complex.exp_add]
  have hre : ((↑((-phi / 2) + t) : ℂ) * ((x : ℂ) + Complex.I * p) - ↑(Real.exp (-phi / 2 + t)) +
      (↑((-phi / 2) - t) : ℂ) * ((x : ℂ) - Complex.I * p) - ↑(Real.exp (-phi / 2 - t))).re =
      -x * phi + -(2 * Real.exp (-phi/2)) * Real.cosh t := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, one_mul,
      Real.cosh_eq, sub_eq_add_neg, Real.exp_add]
    ring
  have him : ((↑((-phi / 2) + t) : ℂ) * ((x : ℂ) + Complex.I * p) - ↑(Real.exp (-phi / 2 + t)) +
      (↑((-phi / 2) - t) : ℂ) * ((x : ℂ) - Complex.I * p) - ↑(Real.exp (-phi / 2 - t))).im =
      2 * p * t := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, one_mul, add_zero, sub_zero]
    ring
  have hassoc : ∀ a b c d : ℂ, a - b + (c - d) = a - b + c - d := fun a b c d => by ring
  simp only [mellinCoordinates, LinearMap.coe_mk, AddHom.coe_mk, hassoc, Complex.exp_re, hre, him]
  rw [Real.exp_add]

private theorem integral_mellinKernel_re (x p phi : ℝ)
    (h : Integrable (fun t => (mellinKernel x p (phi,t)).re)) :
    (∫ t, (mellinKernel x p (phi,t)).re) =
      2 * (Real.exp (-x * phi) * besselImag p (2 * Real.exp (-phi/2))) := by
  have hneg (t : ℝ) :
      (mellinKernel x p (phi,-t)).re = (mellinKernel x p (phi,t)).re := by
    rw [mellinKernel_re, mellinKernel_re, Real.cosh_neg, mul_neg, Real.cos_neg]
  rw [← integral_add_compl (s := Ioi 0) measurableSet_Ioi h, compl_Ioi, ← neg_zero,
    ← integral_comp_neg_Ioi]
  simp only [neg_zero, hneg, mellinKernel_re, besselImag, ← mul_assoc]
  rw [show (fun t : ℝ =>
      Real.exp (-x * phi) * Real.exp (-(2 * Real.exp (-phi / 2)) * Real.cosh t) *
        Real.cos (2 * p * t)) =
      (fun t : ℝ => Real.exp (-x * phi) *
        (Real.exp (-(2 * Real.exp (-phi / 2)) * Real.cosh t) * Real.cos (2 * p * t))) from
        funext fun t => mul_assoc _ _ _]
  rw [integral_const_mul]
  ring

theorem besselImag_boundaryMellin (x p : ℝ) (hx : 0 < x) :
    let f := fun phi => Real.exp (-x*phi) * besselImag p (2 * Real.exp (-phi/2))
    Integrable f ∧
    2 * ((∫ phi, f phi : ℝ) : ℂ) =
      Complex.Gamma ((x : ℂ) + Complex.I*p) * Complex.Gamma ((x : ℂ) - Complex.I*p) := by
  let a := (x : ℂ) + Complex.I * p
  let b := (x : ℂ) - Complex.I * p
  have ha : 0 < a.re := by simpa [a, Complex.mul_re] using hx
  have hb : 0 < b.re := by simpa [b, Complex.mul_re] using hx
  have hprod : Integrable (fun z : ℝ × ℝ =>
      gammaLogIntegrand a z.1 * gammaLogIntegrand b z.2) :=
    (gammaLogIntegrand_integrable ha).mul_prod (gammaLogIntegrand_integrable hb)
  have hG : Integrable (mellinKernel x p) :=
    mellinCoordinates_preservesVolume.integrable_comp_of_integrable hprod
  have hGint : (∫ z, mellinKernel x p z) = Complex.Gamma a * Complex.Gamma b := by
    change (∫ z, (fun v : ℝ × ℝ => gammaLogIntegrand a v.1 * gammaLogIntegrand b v.2)
      (mellinCoordinates z)) = _
    calc
      _ = ∫ (v : ℝ × ℝ), gammaLogIntegrand a v.1 * gammaLogIntegrand b v.2 :=
        mellinCoordinates_preservesVolume.integral_comp mellinCoordinates_embedding _
      _ = _ := by
        change (∫ (v : ℝ × ℝ), gammaLogIntegrand a v.1 * gammaLogIntegrand b v.2
          ∂volume.prod volume) = _
        rw [integral_prod_mul, integral_gammaLogIntegrand ha, integral_gammaLogIntegrand hb]
  have hGre : Integrable (fun z => (mellinKernel x p z).re) := hG.re
  have hOuter := hGre.integral_prod_left
  have hAE : (fun phi => ∫ t, (mellinKernel x p (phi,t)).re) =ᵐ[volume]
      (fun phi => 2 * (Real.exp (-x * phi) * besselImag p (2 * Real.exp (-phi/2)))) := by
    filter_upwards [hGre.prod_right_ae] with phi hphi
    exact integral_mellinKernel_re x p phi hphi
  have hfin := (hOuter.congr hAE).const_mul (1 / 2 : ℝ)
  simp only [one_div, inv_mul_cancel_left₀ (two_ne_zero : (2 : ℝ) ≠ 0)] at hfin
  refine ⟨hfin, ?_⟩
  have heq := congrArg (RCLike.re (K := ℂ)) hGint
  rw [← integral_re hG] at heq
  change (∫ z, (mellinKernel x p z).re ∂volume.prod volume) =
    (Complex.Gamma a * Complex.Gamma b).re at heq
  rw [integral_prod _ hGre, integral_congr_ae hAE, integral_const_mul] at heq
  have hconj : b = conj a := by
    simp [a, b, sub_eq_add_neg]
  have hreal : ((Complex.Gamma a * Complex.Gamma b).re : ℂ) =
      Complex.Gamma a * Complex.Gamma b := by
    apply Complex.conj_eq_iff_re.mp
    rw [hconj, Complex.Gamma_conj, map_mul, starRingEnd_self_apply, mul_comm]
  exact (by exact_mod_cast heq : _ = ((Complex.Gamma a * Complex.Gamma b).re : ℂ)).trans hreal

theorem boundaryMellin : BoundaryMellin :=
  ⟨besselImag_integrableOn, besselImag_boundaryMellin⟩

end KPZJT
