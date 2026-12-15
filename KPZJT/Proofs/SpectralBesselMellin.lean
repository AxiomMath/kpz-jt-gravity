module

public import KPZJT.Proofs.SpectralBesselProduct
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

public section

open Set MeasureTheory MeasureTheory.Measure Filter
open scoped Topology Matrix

namespace KPZJT

private noncomputable def realGammaLog (a s : ℝ) := Real.exp (s*a-Real.exp s)

private theorem realGammaLog_integral {a : ℝ} (ha : 0 < a) :
    Integrable (realGammaLog a) ∧ (∫ s, realGammaLog a s) = Real.Gamma a := by
  have hC : Integrable (gammaLogIntegrand (a : ℂ)) := gammaLogIntegrand_integrable (by simpa)
  have hpt (s : ℝ) : (gammaLogIntegrand (a : ℂ) s).re = realGammaLog a s := by
    rw [gammaLogIntegrand,← Complex.ofReal_mul,← Complex.ofReal_sub,← Complex.ofReal_exp]
    rfl
  refine ⟨hC.re.congr (ae_of_all _ hpt),?_⟩
  have h := congrArg Complex.re (integral_gammaLogIntegrand (a := (a : ℂ)) (by simpa))
  change RCLike.re (K := ℂ) (∫ s, gammaLogIntegrand (a : ℂ) s) = (Complex.Gamma (a : ℂ)).re at h
  rw [← integral_re hC] at h
  change (∫ s, (gammaLogIntegrand (a : ℂ) s).re) = (Complex.Gamma (a : ℂ)).re at h
  simpa only [hpt,Complex.Gamma_ofReal,Complex.ofReal_re] using h

/-- The Mellin evaluation of a positive killing rate in logarithmic coordinates. -/
theorem real_logAreaMellin {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    let f := fun φ : ℝ => Real.exp (-a*φ-c*Real.exp (-φ/2))
    Integrable f ∧ (∫ φ, f φ) = 2*Real.Gamma (2*a)*Real.exp (-(2*a)*Real.log c) := by
  let f := fun φ : ℝ => Real.exp (-a*φ-c*Real.exp (-φ/2))
  let C := Real.exp (-(2*a)*Real.log c)
  let G := fun s : ℝ => realGammaLog (2*a) (s+Real.log c)
  have hΓ := realGammaLog_integral (show 0 < 2*a by positivity)
  have hP (φ : ℝ) : f φ = C*G ((-(1/2) : ℝ)*φ) := by
    dsimp only [f,C,G,realGammaLog]
    rw [← Real.exp_add]
    congr 1
    rw [Real.exp_add,Real.exp_log hc]
    congr 1 <;> ring
  have hG : Integrable G := hΓ.1.comp_add_right (Real.log c)
  change Integrable f ∧ (∫ φ, f φ) = _
  refine ⟨((hG.comp_mul_left' (by norm_num : (-(1/2) : ℝ) ≠ 0)).const_mul C).congr
    (ae_of_all _ fun φ => (hP φ).symm),?_⟩
  simp_rw [hP]
  rw [integral_const_mul,integral_comp_mul_left]
  dsimp only [G]
  rw [integral_add_right_eq_self,hΓ.2]
  norm_num
  dsimp only [C]
  ring

private noncomputable def coshPower (a v : ℝ) :=
  Real.exp (-(2*a)*Real.log (2*Real.cosh v))

private theorem coshPower_integrable {a : ℝ} (ha : 0 < a) : Integrable (coshPower a) := by
  have ht : 0 < 2*a := by positivity
  have hOn : IntegrableOn (coshPower a) (Ioi (0 : ℝ)) := by
    have hc : Continuous (fun v : ℝ => 2*Real.cosh v) := by fun_prop
    have hLog : Continuous (fun v : ℝ => Real.log (2*Real.cosh v)) :=
      hc.log (fun v => (mul_pos two_pos (Real.cosh_pos v)).ne')
    have hU : Continuous (coshPower a) :=
      Real.continuous_exp.comp (continuous_const.mul hLog)
    refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos ht) 0).mono'
      hU.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    change ‖coshPower a v‖ ≤ Real.exp (-(2*a)*v)
    rw [Real.norm_of_nonneg (show 0 ≤ coshPower a v from Real.exp_nonneg _)]
    unfold coshPower
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ht.le)
    calc
      v = Real.log (Real.exp v) := (Real.log_exp v).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) (by rw [Real.cosh_eq]; linarith [Real.exp_pos (-v)])
  have hNeg := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding).mpr hOn
  have hLeft : IntegrableOn (coshPower a) (Iio (0 : ℝ)) := by
    convert hNeg using 1
    · funext v
      simp [coshPower,Real.cosh_neg]
    · ext v
      simp
  have hLc : IntegrableOn (coshPower a) (Iic (0 : ℝ)) :=
    (integrableOn_Iic_iff_integrableOn_Iio' (μ := volume) (by simp)).mpr hLeft
  have h := hOn.union hLc
  rwa [Ioi_union_Iic,integrableOn_univ] at h

private theorem integral_coshPower_cos {a : ℝ} (ha : 0 < a) (p : ℝ) :
    (2*Real.Gamma (2*a) : ℂ) * ((∫ v, coshPower a v*Real.cos (2*p*v) : ℝ) : ℂ) =
      Complex.Gamma ((a : ℂ)+Complex.I*p)*Complex.Gamma ((a : ℂ)-Complex.I*p) := by
  let F := fun z : ℝ × ℝ => Real.exp (-a*z.1-(2*Real.cosh z.2)*Real.exp (-z.1/2))
  let G := fun z : ℝ × ℝ => F z*Real.cos (2*p*z.2)
  have hP (v : ℝ) := real_logAreaMellin ha (show 0 < 2*Real.cosh v from mul_pos two_pos (Real.cosh_pos _))
  have hf : Integrable F (volume.prod volume) := by
    refine (integrable_prod_iff' (by unfold F; fun_prop)).mpr
      ⟨ae_of_all _ (fun v => (hP v).1),?_⟩
    refine ((coshPower_integrable ha).const_mul (2*Real.Gamma (2*a))).congr (ae_of_all _ fun v => ?_)
    change _ = ∫ φ : ℝ, ‖F (φ,v)‖
    have hN (φ : ℝ) : ‖F (φ,v)‖ = F (φ,v) := Real.norm_of_nonneg (Real.exp_nonneg _)
    simp_rw [hN]
    exact (hP v).2.symm
  have hg : Integrable G (volume.prod volume) := by
    refine hf.mono (by unfold G F; fun_prop) (ae_of_all _ fun z => ?_)
    rw [show G z = _ from rfl,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  have hΦ (v : ℝ) : (∫ φ, G (φ,v)) = (2*Real.Gamma (2*a)*coshPower a v)*Real.cos (2*p*v) := by
    change (∫ φ, F (φ,v)*Real.cos (2*p*v)) = _
    rw [integral_mul_const,(hP v).2]
    rfl
  have hV (φ : ℝ) : (∫ v, G (φ,v)) =
      2*(Real.exp (-a*φ)*besselImag p (2*Real.exp (-φ/2))) := by
    have hEq (v : ℝ) : G (φ,v) = Real.exp (-a*φ) *
        (Real.exp (-(2*Real.exp (-φ/2))*Real.cosh v)*Real.cos (2*p*v)) := by
      dsimp only [G,F]
      rw [show -a*φ-(2*Real.cosh v)*Real.exp (-φ/2) =
        -a*φ+(-(2*Real.exp (-φ/2))*Real.cosh v) by ring,Real.exp_add,mul_assoc]
    simp_rw [hEq]
    rw [integral_const_mul,integral_besselImag_wave p (by positivity)]
    ring
  have heval : (2*Real.Gamma (2*a))*(∫ v, coshPower a v*Real.cos (2*p*v)) =
      2*∫ φ, Real.exp (-a*φ)*besselImag p (2*Real.exp (-φ/2)) := by
    have hSwap := integral_integral_swap (f := Function.curry G) hg
    simp only [Function.curry_apply,hΦ,hV] at hSwap
    simp_rw [mul_assoc] at hSwap
    rw [integral_const_mul,integral_const_mul,integral_const_mul] at hSwap
    simpa only [← mul_assoc] using hSwap.symm
  have h := (besselImag_boundaryMellin a p ha).2
  exact (by exact_mod_cast heval : _ = _).trans h

private theorem integral_even_bivariate_cos {F G : ℝ → ℝ}
    (hF : Integrable F) (hG : Integrable G) (hFe : ∀ u, F (-u) = F u)
    (hGe : ∀ u, G (-u) = G u) (c d : ℝ) :
    (∫ z : ℝ × ℝ, F z.1*G z.2*Real.cos (c*z.1+d*z.2)) =
      (∫ u, F u*Real.cos (c*u))*(∫ u, G u*Real.cos (d*u)) := by
  let Fc := fun u => F u*Real.cos (c*u)
  let Gc := fun u => G u*Real.cos (d*u)
  let Fs := fun u => F u*Real.sin (c*u)
  let Gs := fun u => G u*Real.sin (d*u)
  have hi (f : ℝ → ℝ) (hf : Integrable f) (g : ℝ → ℝ) (hg : Continuous g) (h : ∀ x, |g x| ≤ 1) :
      Integrable (fun x => f x*g x) := by
    refine hf.mono (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (h x)
  have hcF : Integrable Fc := hi F hF _ (by fun_prop) (fun _ => Real.abs_cos_le_one _)
  have hcG : Integrable Gc := hi G hG _ (by fun_prop) (fun _ => Real.abs_cos_le_one _)
  have hsF : Integrable Fs := hi F hF _ (by fun_prop) (fun _ => Real.abs_sin_le_one _)
  have hsG : Integrable Gs := hi G hG _ (by fun_prop) (fun _ => Real.abs_sin_le_one _)
  have hs (f : ℝ → ℝ) (hf : ∀ u, f (-u) = -f u) : (∫ u, f u) = 0 := by
    have hh := integral_neg_eq_self f volume
    simp_rw [hf,integral_neg] at hh
    linarith
  have hf0 : (∫ u, Fs u) = 0 := hs Fs (by intro u; simp [Fs,hFe])
  have hg0 : (∫ u, Gs u) = 0 := hs Gs (by intro u; simp [Gs,hGe])
  have hEval (z : ℝ × ℝ) : F z.1*G z.2*Real.cos (c*z.1+d*z.2) = Fc z.1*Gc z.2-Fs z.1*Gs z.2 := by
    dsimp only [Fc,Gc,Fs,Gs]
    rw [Real.cos_add]
    ring
  simp_rw [hEval]
  change (∫ z : ℝ × ℝ, Fc z.1*Gc z.2-Fs z.1*Gs z.2 ∂volume.prod volume) = _
  rw [integral_sub (hcF.mul_prod hcG) (hsF.mul_prod hsG),integral_prod_mul,integral_prod_mul,
    hf0,hg0,mul_zero,sub_zero]

private noncomputable def besselSumCoordinates : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ where
  toFun z := (z.1+z.2/2,z.1-z.2/2)
  map_add' z w := by ext <;> simp <;> ring
  map_smul' c z := by ext <;> simp <;> ring

private theorem besselSumCoordinates_det : LinearMap.det besselSumCoordinates = -1 := by
  let b := Module.Basis.finTwoProd ℝ
  have hm : LinearMap.toMatrix b b besselSumCoordinates = !![1, (1 : ℝ)/2; 1, -(1 : ℝ)/2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [b,LinearMap.toMatrix_apply,besselSumCoordinates]
  rw [← LinearMap.det_toMatrix b,hm,Matrix.det_fin_two]
  norm_num

private theorem besselSumCoordinates_preserving :
    MeasurePreserving besselSumCoordinates (volume : Measure (ℝ × ℝ)) volume := by
  let _ : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
  refine ⟨besselSumCoordinates.continuous_of_finiteDimensional.measurable,?_⟩
  have hn : LinearMap.det besselSumCoordinates ≠ 0 := by simp [besselSumCoordinates_det]
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn,besselSumCoordinates_det]
  simp

private theorem besselSumCoordinates_embedding : MeasurableEmbedding besselSumCoordinates := by
  refine besselSumCoordinates.continuous_of_finiteDimensional.measurableEmbedding fun z w h => ?_
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change z.1+z.2/2 = w.1+w.2/2 at h₁
  change z.1-z.2/2 = w.1-w.2/2 at h₂
  exact Prod.ext (by linarith) (by linarith)

private noncomputable def coshPairPower (a : ℝ) (z : ℝ × ℝ) :=
  Real.exp (-(2*a)*Real.log (2*(Real.cosh z.1+Real.cosh z.2)))

private theorem coshPairPower_decomp (a : ℝ) (z : ℝ × ℝ) :
    coshPairPower a (besselSumCoordinates z) = coshPower a z.1*coshPower a (z.2/2) := by
  change Real.exp (-(2*a)*Real.log (2*(Real.cosh (z.1+z.2/2)+Real.cosh (z.1-z.2/2)))) = _
  have h := show 2*(Real.cosh (z.1+z.2/2)+Real.cosh (z.1-z.2/2)) =
      (2*Real.cosh z.1)*(2*Real.cosh (z.2/2)) by
    rw [Real.cosh_add,Real.cosh_sub]
    ring
  rw [h,Real.log_mul (by positivity) (by positivity),mul_add,Real.exp_add]
  rfl

private theorem coshPairPower_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (coshPairPower a) := by
  rw [← besselSumCoordinates_preserving.integrable_comp_emb besselSumCoordinates_embedding]
  have h := coshPower_integrable ha
  have h' := h.comp_mul_left' (by norm_num : (1/2 : ℝ) ≠ 0)
  refine (h.mul_prod h').congr (ae_of_all _ fun z => ?_)
  rw [Function.comp_apply,coshPairPower_decomp]
  congr 1
  ring

private theorem coshPairPower_eval {a : ℝ} (ha : 0 < a) (p q : ℝ) :
    (∫ z : ℝ × ℝ, coshPairPower a z*Real.cos (2*p*z.1+2*q*z.2)) =
      2*(∫ u, coshPower a u*Real.cos (2*(p+q)*u))*
        (∫ u, coshPower a u*Real.cos (2*(p-q)*u)) := by
  let F := fun z : ℝ × ℝ => coshPairPower a z*Real.cos (2*p*z.1+2*q*z.2)
  change (∫ z, F z) = _
  rw [← besselSumCoordinates_preserving.integral_comp besselSumCoordinates_embedding F]
  have hEq (z : ℝ × ℝ) : F (besselSumCoordinates z) =
      coshPower a z.1*coshPower a (z.2/2)*Real.cos (2*(p+q)*z.1+(p-q)*z.2) := by
    dsimp only [F]
    rw [coshPairPower_decomp]
    congr 2
    change 2*p*(z.1+z.2/2)+2*q*(z.1-z.2/2) = _
    ring
  simp_rw [hEq]
  have h := coshPower_integrable ha
  have h' : Integrable (fun v => coshPower a (v/2)) := by
    convert h.comp_mul_left' (by norm_num : (1/2 : ℝ) ≠ 0) using 1
    funext v
    congr 1
    ring
  rw [integral_even_bivariate_cos h h' (by intro u; simp [coshPower,Real.cosh_neg])
    (by intro u; simp [coshPower,Real.cosh_neg,neg_div]) (2*(p+q)) (p-q)]
  rw [show (fun u : ℝ => coshPower a (u/2)*Real.cos ((p-q)*u)) =
    fun u => (fun v => coshPower a v*Real.cos (2*(p-q)*v)) ((1/2 : ℝ)*u) by
      funext u; dsimp only; congr 2 <;> ring]
  have hSc := Measure.integral_comp_mul_left (fun v => coshPower a v*Real.cos (2*(p-q)*v))
    (1/2 : ℝ)
  rw [hSc]
  norm_num
  ring

/-- The two-Bessel Mellin factor at a transition in the continuum Barnes formula. -/
theorem besselImag_productMellin (a p q : ℝ) (ha : 0 < a) :
    let f := fun φ : ℝ => Real.exp (-a*φ)*besselImag p (2*Real.exp (-φ/2))*
      besselImag q (2*Real.exp (-φ/2))
    Integrable f ∧
      (4*Real.Gamma (2*a) : ℂ) * ((∫ φ, f φ : ℝ) : ℂ) =
        (Complex.Gamma ((a : ℂ)+Complex.I*(p+q))*Complex.Gamma ((a : ℂ)-Complex.I*(p+q))) *
        (Complex.Gamma ((a : ℂ)+Complex.I*(p-q))*Complex.Gamma ((a : ℂ)-Complex.I*(p-q))) := by
  let f := fun φ : ℝ => Real.exp (-a*φ)*besselImag p (2*Real.exp (-φ/2))*
    besselImag q (2*Real.exp (-φ/2))
  let F := fun w : ℝ × (ℝ × ℝ) =>
    Real.exp (-a*w.1-(2*(Real.cosh w.2.1+Real.cosh w.2.2))*Real.exp (-w.1/2))
  let G := fun w : ℝ × (ℝ × ℝ) => F w*Real.cos (2*p*w.2.1+2*q*w.2.2)
  have hΦ (z : ℝ × ℝ) := real_logAreaMellin ha
    (by positivity : 0 < 2*(Real.cosh z.1+Real.cosh z.2))
  have hF : Integrable F (volume.prod volume) := by
    refine (integrable_prod_iff' (by unfold F; fun_prop)).mpr
      ⟨ae_of_all _ (fun z => (hΦ z).1),?_⟩
    refine ((coshPairPower_integrable ha).const_mul (2*Real.Gamma (2*a))).congr
      (ae_of_all _ fun z => ?_)
    change _ = ∫ φ : ℝ, ‖F (φ,z)‖
    have hNorm (v : ℝ) : ‖F (v,z)‖ = F (v,z) := Real.norm_of_nonneg (Real.exp_nonneg _)
    simp_rw [hNorm]
    exact (hΦ z).2.symm
  have hG : Integrable G (volume.prod volume) := by
    refine hF.mono (by unfold G F; fun_prop) (ae_of_all _ fun w => ?_)
    rw [show G w = _ from rfl,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  have hInnerΦ (z : ℝ × ℝ) : (∫ φ, G (φ,z)) =
      (2*Real.Gamma (2*a))*(coshPairPower a z*Real.cos (2*p*z.1+2*q*z.2)) := by
    change (∫ φ, F (φ,z)*Real.cos (2*p*z.1+2*q*z.2)) = _
    rw [integral_mul_const,(hΦ z).2]
    exact mul_assoc _ _ _
  have hInnerZ (φ : ℝ) : (∫ z, G (φ,z)) = 4*f φ := by
    let r := 2*Real.exp (-φ/2)
    let b := fun u => Real.exp (-r*Real.cosh u)
    have hr : 0 < r := by dsimp only [r]; positivity
    have hb : Integrable b := integrable_exp_neg_mul_cosh hr
    have hE (z : ℝ × ℝ) : G (φ,z) =
        Real.exp (-a*φ)*(b z.1*b z.2*Real.cos (2*p*z.1+2*q*z.2)) := by
      dsimp only [G,F,b,r]
      rw [← mul_assoc,← Real.exp_add,← Real.exp_add]
      congr 2
      ring
    simp_rw [hE]
    rw [integral_const_mul,integral_even_bivariate_cos hb hb
      (by intro u; simp [b,Real.cosh_neg]) (by intro u; simp [b,Real.cosh_neg]) (2*p) (2*q)]
    unfold b
    rw [integral_besselImag_wave p hr,integral_besselImag_wave q hr]
    dsimp only [f,r]
    ring
  have hi : Integrable (fun φ => 4*f φ) := hG.integral_prod_left.congr (ae_of_all _ hInnerZ)
  have hSwap := integral_integral_swap (f := Function.curry G) hG
  simp only [Function.curry_apply,hInnerΦ,hInnerZ] at hSwap
  rw [integral_const_mul,integral_const_mul,coshPairPower_eval ha p q] at hSwap
  have hMass : (∫ φ, f φ) = Real.Gamma (2*a)*
      (∫ u, coshPower a u*Real.cos (2*(p+q)*u))*
      (∫ u, coshPower a u*Real.cos (2*(p-q)*u)) := by linarith
  refine ⟨?_,?_⟩
  · change Integrable f
    simpa only [← mul_assoc,show (4 : ℝ)⁻¹ * 4 = 1 by norm_num,one_mul] using hi.const_mul (4 : ℝ)⁻¹
  · change (4*Real.Gamma (2*a) : ℂ)*((∫ φ, f φ : ℝ) : ℂ) = _
    simp only [← Complex.ofReal_add, ← Complex.ofReal_sub]
    rw [← integral_coshPower_cos ha (p+q),← integral_coshPower_cos ha (p-q),hMass]
    push_cast
    ring

end KPZJT
