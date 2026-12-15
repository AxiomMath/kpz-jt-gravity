module

public import KPZJT.Proofs.SpectralMellin
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

public section

open MeasureTheory Set Filter
open scoped Topology Matrix

namespace KPZJT

private noncomputable def besselEnvelope (x u : ℝ) : ℝ := Real.exp (-x*Real.cosh u)

private theorem besselEnvelope_integrable {x : ℝ} (hx : 0 < x) : Integrable (besselEnvelope x) := by
  have hR : IntegrableOn (besselEnvelope x) (Ioi (0 : ℝ)) :=
    (besselImag_integrableOn 0 x hx).congr_fun
      (fun _ _ => by simp only [besselEnvelope,mul_zero,zero_mul,Real.cos_zero,mul_one]) measurableSet_Ioi
  have hN := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding).mpr hR
  have hL : IntegrableOn (besselEnvelope x) (Iio (0 : ℝ)) := by
    convert hN using 1
    · funext u
      simp [Function.comp_def,besselEnvelope,Real.cosh_neg]
    · ext u
      simp
  have hLc : IntegrableOn (besselEnvelope x) (Iic (0 : ℝ)) :=
    (integrableOn_Iic_iff_integrableOn_Iio' (μ := volume) (by simp)).mpr hL
  have hall := hR.union hLc
  rwa [Ioi_union_Iic,integrableOn_univ] at hall

theorem integrable_exp_neg_mul_cosh {x : ℝ} (hx : 0 < x) :
    Integrable (fun u : ℝ => Real.exp (-x*Real.cosh u)) := besselEnvelope_integrable hx

private theorem integrable_besselImag_wave (p : ℝ) {x : ℝ} (hx : 0 < x) :
    Integrable (fun u => besselEnvelope x u*Real.cos (2*p*u)) := by
  refine (besselEnvelope_integrable hx).mono (by unfold besselEnvelope; fun_prop)
    (ae_of_all _ fun u => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

theorem integral_besselImag_wave (p : ℝ) {x : ℝ} (hx : 0 < x) :
    (∫ u, Real.exp (-x*Real.cosh u)*Real.cos (2*p*u)) = 2*besselImag p x := by
  let f := fun u => besselEnvelope x u*Real.cos (2*p*u)
  have hf : Integrable f := integrable_besselImag_wave p hx
  have he (u : ℝ) : f (-u) = f u := by simp [f,besselEnvelope]
  change (∫ u, f u) = _
  rw [← integral_add_compl (s := Ioi 0) measurableSet_Ioi hf,compl_Ioi,← neg_zero,
    ← integral_comp_neg_Ioi]
  simp only [he,neg_zero]
  change (∫ u in Ioi (0 : ℝ), f u)+(∫ u in Ioi (0 : ℝ), f u) = _
  rw [show (∫ u in Ioi (0 : ℝ), f u) = besselImag p x from rfl]
  ring

theorem measurable_besselImag : Measurable (fun z : ℝ × ℝ => besselImag z.1 z.2) := by
  let f := fun z : (ℝ × ℝ) × ℝ =>
    Real.exp (-z.1.2*Real.cosh z.2)*Real.cos (2*z.1.1*z.2)
  have hf : Continuous f := by unfold f; fun_prop
  exact (hf.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Ioi 0))).measurable

theorem abs_besselImag_le_zero (p r : ℝ) (hr : 0 < r) : |besselImag p r| ≤ besselImag 0 r := by
  unfold besselImag
  change ‖∫ z in Ioi (0 : ℝ), Real.exp (-r*Real.cosh z)*Real.cos (2*p*z)‖ ≤ _
  refine (norm_integral_le_integral_norm (fun z : ℝ =>
    Real.exp (-r*Real.cosh z)*Real.cos (2*p*z))).trans ?_
  apply setIntegral_mono_on (besselImag_integrableOn p r hr).norm
    (besselImag_integrableOn 0 r hr) measurableSet_Ioi
  intro z _
  simp only [norm_mul,Real.norm_of_nonneg (Real.exp_nonneg _),mul_zero,zero_mul,Real.cos_zero,mul_one]
  exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)

private theorem integral_besselImag_sine_zero (p x : ℝ) :
    (∫ u, besselEnvelope x u*Real.sin (2*p*u)) = 0 := by
  let f := fun u => besselEnvelope x u*Real.sin (2*p*u)
  have hNeg (u : ℝ) : f (-u) = -f u := by simp [f,besselEnvelope]
  have hI : (∫ u, f (-u)) = ∫ u, f u := integral_neg_eq_self f volume
  simp_rw [hNeg,integral_neg] at hI
  linarith

private noncomputable def besselDifferenceCoordinates : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ where
  toFun z := (z.1+z.2,z.2)
  map_add' z w := by ext <;> simp <;> ring
  map_smul' c z := by ext <;> simp <;> ring

private theorem besselDifferenceCoordinates_det : LinearMap.det besselDifferenceCoordinates = 1 := by
  let b := Module.Basis.finTwoProd ℝ
  have hm : LinearMap.toMatrix b b besselDifferenceCoordinates = !![1, 1; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [b,LinearMap.toMatrix_apply,besselDifferenceCoordinates]
  rw [← LinearMap.det_toMatrix b,hm,Matrix.det_fin_two]
  norm_num

private theorem besselDifferenceCoordinates_preserving :
    MeasurePreserving besselDifferenceCoordinates (volume : Measure (ℝ × ℝ)) volume := by
  let _ : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
  refine ⟨besselDifferenceCoordinates.continuous_of_finiteDimensional.measurable,?_⟩
  have hn : LinearMap.det besselDifferenceCoordinates ≠ 0 := by simp [besselDifferenceCoordinates_det]
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn,besselDifferenceCoordinates_det]
  simp

private theorem besselDifferenceCoordinates_embedding : MeasurableEmbedding besselDifferenceCoordinates := by
  refine besselDifferenceCoordinates.continuous_of_finiteDimensional.measurableEmbedding fun z w h => ?_
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  change z.1+z.2 = w.1+w.2 at h1
  change z.2 = w.2 at h2
  exact Prod.ext (by linarith) h2

private theorem bessel_shifted_kernel {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℝ) :
    let rho := Real.sqrt (x^2+y^2+2*x*y*Real.cosh s)
    (Integrable (fun v => besselEnvelope x (s+v)*besselEnvelope y v)) ∧
    (∫ v, besselEnvelope x (s+v)*besselEnvelope y v) = 2*besselImag 0 rho := by
  let A := x*Real.exp s+y
  let B := x*Real.exp (-s)+y
  let ρ := Real.sqrt (x^2+y^2+2*x*y*Real.cosh s)
  let z := (Real.log A-Real.log B)/2
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have hAB : A*B = x^2+y^2+2*x*y*Real.cosh s := by
    rw [Real.cosh_eq]
    dsimp only [A,B]
    rw [Real.exp_neg]
    field_simp [(Real.exp_pos s).ne']
    ring
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (hAB ▸ mul_pos hA hB)
  have hρ' : ρ = Real.exp ((Real.log A+Real.log B)/2) := by
    dsimp only [ρ]
    rw [← hAB,← Real.log_mul hA.ne' hB.ne',Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos (mul_pos hA hB)]
    congr 1
    ring
  have hPlus : ρ*Real.exp z = A := by
    rw [hρ',← Real.exp_add,show (Real.log A+Real.log B)/2+z = Real.log A by dsimp only [z]; ring,
      Real.exp_log hA]
  have hMinus : ρ*Real.exp (-z) = B := by
    rw [hρ',← Real.exp_add,show (Real.log A+Real.log B)/2+(-z) = Real.log B by dsimp only [z]; ring,
      Real.exp_log hB]
  have hPoint (v : ℝ) : besselEnvelope x (s+v)*besselEnvelope y v = besselEnvelope ρ (v+z) := by
    unfold besselEnvelope
    rw [← Real.exp_add]
    congr 1
    have hCosh : ρ*Real.cosh (v+z) = (A*Real.exp v+B*Real.exp (-v))/2 := by
      rw [Real.cosh_eq,Real.exp_add,neg_add,Real.exp_add]
      linear_combination (Real.exp v/2)*hPlus+(Real.exp (-v)/2)*hMinus
    rw [neg_mul ρ,hCosh,Real.cosh_eq (s+v),Real.cosh_eq v,Real.exp_add,neg_add,Real.exp_add]
    dsimp only [A,B]
    ring
  change Integrable (fun v => besselEnvelope x (s+v)*besselEnvelope y v) volume ∧
    (∫ v, besselEnvelope x (s+v)*besselEnvelope y v) = 2*besselImag 0 ρ
  simp_rw [hPoint]
  refine ⟨(besselEnvelope_integrable hρ).comp_add_right z (μ := volume),?_⟩
  rw [integral_add_right_eq_self]
  simpa [besselEnvelope] using integral_besselImag_wave 0 hρ

private theorem besselShifted_product_eval {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (p : ℝ) :
    (∫ s, (2*besselImag 0 (Real.sqrt (x^2+y^2+2*x*y*Real.cosh s)))*Real.cos (2*p*s)) =
      4*besselImag p x*besselImag p y := by
  let Fx := fun u => besselEnvelope x u*Real.cos (2*p*u)
  let Fy := fun u => besselEnvelope y u*Real.cos (2*p*u)
  let Sx := fun u => besselEnvelope x u*Real.sin (2*p*u)
  let Sy := fun u => besselEnvelope y u*Real.sin (2*p*u)
  let F := fun z : ℝ × ℝ => besselEnvelope x z.1*besselEnvelope y z.2*Real.cos (2*p*(z.1-z.2))
  have hF (z : ℝ × ℝ) : F z = Fx z.1*Fy z.2+Sx z.1*Sy z.2 := by
    dsimp only [F,Fx,Fy,Sx,Sy]
    rw [mul_sub,Real.cos_sub]
    ring
  have hI (r : ℝ) (hr : 0 < r) : Integrable (fun z => besselEnvelope r z*Real.sin (2*p*z)) := by
    refine (besselEnvelope_integrable hr).mono (by unfold besselEnvelope; fun_prop)
      (ae_of_all _ fun z => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)
  have hMC : Integrable (fun z : ℝ × ℝ => Fx z.1*Fy z.2) :=
    (integrable_besselImag_wave p hx).mul_prod (integrable_besselImag_wave p hy)
  have hMS : Integrable (fun z : ℝ × ℝ => Sx z.1*Sy z.2) := (hI x hx).mul_prod (hI y hy)
  have hFi : Integrable F := (hMC.add hMS).congr (ae_of_all _ fun z => (hF z).symm)
  have hEval : (∫ z, F z) = 4*besselImag p x*besselImag p y := by
    simp_rw [hF]
    rw [integral_add hMC hMS]
    change (∫ z : ℝ × ℝ, Fx z.1*Fy z.2 ∂volume.prod volume)+
      (∫ z : ℝ × ℝ, Sx z.1*Sy z.2 ∂volume.prod volume) = _
    rw [integral_prod_mul,integral_prod_mul]
    dsimp only [Fx,Fy,Sx,Sy]
    rw [integral_besselImag_sine_zero p x,integral_besselImag_sine_zero p y,
      zero_mul,add_zero]
    unfold besselEnvelope
    rw [integral_besselImag_wave p hx,integral_besselImag_wave p hy]
    ring
  let H := fun z : ℝ × ℝ => besselEnvelope x (z.1+z.2)*besselEnvelope y z.2*Real.cos (2*p*z.1)
  have hHF : F ∘ besselDifferenceCoordinates = H := by
    funext v
    simp [F,H,besselDifferenceCoordinates]
  have hHi : Integrable H := hHF ▸ besselDifferenceCoordinates_preserving.integrable_comp_of_integrable hFi
  rw [← besselDifferenceCoordinates_preserving.integral_comp besselDifferenceCoordinates_embedding F] at hEval
  change (∫ v, (F ∘ besselDifferenceCoordinates) v) = _ at hEval
  rw [hHF] at hEval
  change (∫ v, H v ∂volume.prod volume) = _ at hEval
  rw [integral_prod H hHi] at hEval
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun s => ?_)) hEval
  change _ = ∫ v, besselEnvelope x (s+v)*besselEnvelope y v*Real.cos (2*p*s)
  rw [integral_mul_const,(bessel_shifted_kernel hx hy s).2]

private theorem bessel_zero_schlafli {r : ℝ} (hr : 0 < r) :
    let f := fun v => Real.exp (-Real.exp v/2-r^2*Real.exp (-v)/2)
    Integrable f ∧ (∫ v, f v) = 2*besselImag 0 r := by
  let f := fun v => Real.exp (-Real.exp v/2-r^2*Real.exp (-v)/2)
  have hF (v : ℝ) : f v = besselEnvelope r (v+(-Real.log r)) := by
    dsimp only [f,besselEnvelope]
    rw [Real.cosh_eq,Real.exp_add,Real.exp_neg (Real.log r),Real.exp_log hr]
    congr 1
    rw [neg_add,neg_neg,Real.exp_add,Real.exp_log hr]
    field_simp [hr.ne']
    ring
  change Integrable f ∧ (∫ v, f v) = _
  rw [show f = fun v => besselEnvelope r (v+(-Real.log r)) from funext hF]
  refine ⟨(besselEnvelope_integrable hr).comp_add_right (-Real.log r) (μ := volume), ?_⟩
  rw [integral_add_right_eq_self]
  simpa [besselEnvelope] using integral_besselImag_wave 0 hr

/-- Macdonald's product identity in logarithmic coordinates. -/
theorem besselImag_product_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (p : ℝ) :
    let f := fun v : ℝ => Real.exp (-Real.exp v/2-(x^2+y^2)*Real.exp (-v)/2) *
      besselImag p (x*y*Real.exp (-v))
    Integrable f ∧ (∫ v, f v) = 2*besselImag p x*besselImag p y := by
  let ρ := fun s : ℝ => Real.sqrt (x^2+y^2+2*x*y*Real.cosh s)
  let D := fun z : ℝ × ℝ => besselEnvelope x (z.1+z.2)*besselEnvelope y z.2
  let K := fun z : ℝ × ℝ => Real.exp (-Real.exp z.2/2-(ρ z.1)^2*Real.exp (-z.2)/2)
  let F := fun z : ℝ × ℝ => K z*Real.cos (2*p*z.1)
  have hDi : Integrable D :=
    besselDifferenceCoordinates_preserving.integrable_comp_of_integrable
      ((besselEnvelope_integrable hx).mul_prod (besselEnvelope_integrable hy))
  have hρ (s : ℝ) : 0 < ρ s := by
    apply Real.sqrt_pos.mpr
    positivity
  have hKi : Integrable K (volume.prod volume) := by
    refine (integrable_prod_iff (f := K) (by unfold K ρ; fun_prop)).mpr
      ⟨ae_of_all _ (fun s => (bessel_zero_schlafli (hρ s)).1),?_⟩
    refine (hDi.integral_prod_left).congr (ae_of_all _ fun s => ?_)
    change (∫ v, D (s,v)) = ∫ v, ‖K (s,v)‖
    have hN (v : ℝ) : ‖K (s,v)‖ = K (s,v) := Real.norm_of_nonneg (Real.exp_nonneg _)
    simp_rw [hN]
    exact ((bessel_shifted_kernel hx hy s).2).trans ((bessel_zero_schlafli (hρ s)).2).symm
  have hFi : Integrable F (volume.prod volume) := by
    refine hKi.mono (by unfold F K ρ; fun_prop) (ae_of_all _ fun z => ?_)
    unfold F
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  have hInnerS (s : ℝ) :
      (∫ v, F (s,v)) = 2*besselImag 0 (ρ s)*Real.cos (2*p*s) := by
    change (∫ v, K (s,v)*Real.cos (2*p*s)) = _
    rw [integral_mul_const,(bessel_zero_schlafli (hρ s)).2]
  have hInnerV (v : ℝ) : (∫ s, F (s,v)) = 2*
      (Real.exp (-Real.exp v/2-(x^2+y^2)*Real.exp (-v)/2)*besselImag p (x*y*Real.exp (-v))) := by
    have hFv (s : ℝ) : F (s,v) =
        Real.exp (-Real.exp v/2-(x^2+y^2)*Real.exp (-v)/2)*
          (Real.exp (-(x*y*Real.exp (-v))*Real.cosh s)*Real.cos (2*p*s)) := by
      simp only [F,K,ρ,Real.sq_sqrt (by positivity : 0 ≤ x^2+y^2+2*x*y*Real.cosh s)]
      rw [← mul_assoc,← Real.exp_add]
      congr 2
      ring
    simp_rw [hFv]
    rw [integral_const_mul,integral_besselImag_wave p (by positivity)]
    ring
  have hI := hFi.swap.integral_prod_left.congr (ae_of_all _ hInnerV)
  have hFinal : (∫ v, 2*(Real.exp (-Real.exp v/2-(x^2+y^2)*Real.exp (-v)/2)*
        besselImag p (x*y*Real.exp (-v)))) = 4*besselImag p x*besselImag p y := by
    simp_rw [← hInnerV]
    have hSwap := integral_integral_swap (f := Function.curry F) hFi
    simp only [Function.curry_apply] at hSwap
    rw [← hSwap]
    simp_rw [hInnerS]
    exact besselShifted_product_eval hx hy p
  rw [integral_const_mul] at hFinal
  refine ⟨?_,by linarith⟩
  simpa only [← mul_assoc,show (2 : ℝ)⁻¹ * 2 = 1 by norm_num,one_mul] using hI.const_mul (2 : ℝ)⁻¹

end KPZJT
