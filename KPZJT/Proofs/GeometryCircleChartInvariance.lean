import KPZJT.Proofs.GeometryCircleDampedFlow
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace KPZJT.Geometry

private theorem map_withDensity_of_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {Q : X → Y} (hQ : Measurable Q) {D : Y → ℝ≥0∞} (hD : Measurable D) :
    (μ.withDensity (D ∘ Q)).map Q = (μ.map Q).withDensity D := by
  apply Measure.ext
  intro B hB
  rw [Measure.map_apply hQ hB,withDensity_apply _ (hQ hB),withDensity_apply _ hB,
    Measure.restrict_map hQ hB,lintegral_map hD hQ]
  rfl

private theorem ofReal_exp_sub_mul (x b y : ℝ) :
    ENNReal.ofReal (Real.exp (x-b*y)) =
      ENNReal.ofReal (Real.exp x)*ENNReal.ofReal (Real.exp (-b*y)) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
    show x+ -b*y = x-b*y by ring]

private theorem measure_eq_of_bounded_smooth_tests
    {m₁ m₂ : Measure (ℝ × Profile)} [IsFiniteMeasure m₁] [IsFiniteMeasure m₂]
    (hTest : ∀ {G : ℝ × Profile → ℝ}, ContDiff ℝ 1 G →
      ∀ {C : ℝ}, 0 ≤ C → (∀ p, ‖G p‖ ≤ C) →
        (∀ p h, ‖fderiv ℝ G p h‖ ≤ C*‖h‖) →
        (∫ p, G p ∂m₁) = ∫ p, G p ∂m₂) :
    m₁ = m₂ := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_apply,charFunDual_apply]
  let P (p : ℝ × Profile) := Complex.exp ((L p : ℂ)*Complex.I)
  have hP : Continuous P := by
    unfold P
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)
  have hPI (m : Measure (ℝ × Profile)) [IsFiniteMeasure m] : Integrable P m :=
    Integrable.of_bound hP.aestronglyMeasurable 1 (ae_of_all _ fun p =>
      (Complex.norm_exp_ofReal_mul_I (L p)).le)
  let C := 1+‖L‖
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hGC : ContDiff ℝ 1 (Real.cos ∘ L) := Real.contDiff_cos.comp L.contDiff
  have hGS : ContDiff ℝ 1 (Real.sin ∘ L) := Real.contDiff_sin.comp L.contDiff
  have hC₁ : 1 ≤ C := le_add_of_nonneg_right (norm_nonneg _)
  have hB (p : ℝ × Profile) : ‖Real.cos (L p)‖ ≤ C ∧ ‖Real.sin (L p)‖ ≤ C :=
    ⟨(Real.abs_cos_le_one _).trans hC₁,(Real.abs_sin_le_one _).trans hC₁⟩
  have hDC (p h : ℝ × Profile) : ‖fderiv ℝ (Real.cos ∘ L) p h‖ ≤ C*‖h‖ := by
    rw [((Real.hasDerivAt_cos (L p)).comp_hasFDerivAt p L.hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,norm_mul,norm_neg]
    exact (mul_le_mul (Real.abs_sin_le_one _) (L.le_opNorm h) (norm_nonneg _) zero_le_one).trans
      (by dsimp only [C]; nlinarith [norm_nonneg h,norm_nonneg L])
  have hDS (p h : ℝ × Profile) : ‖fderiv ℝ (Real.sin ∘ L) p h‖ ≤ C*‖h‖ := by
    rw [((Real.hasDerivAt_sin (L p)).comp_hasFDerivAt p L.hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,norm_mul]
    exact (mul_le_mul (Real.abs_cos_le_one _) (L.le_opNorm h) (norm_nonneg _) zero_le_one).trans
      (by dsimp only [C]; nlinarith [norm_nonneg h,norm_nonneg L])
  apply Complex.ext
  · change RCLike.re (∫ p, P p ∂m₁) = RCLike.re (∫ p, P p ∂m₂)
    rw [← integral_re (hPI (m₁)),← integral_re (hPI m₂)]
    change (∫ p, (P p).re ∂m₁) = ∫ p, (P p).re ∂m₂
    simpa only [P,Complex.exp_ofReal_mul_I_re,Function.comp_apply] using
      hTest hGC hC (fun p => (hB p).1) hDC
  · change RCLike.im (∫ p, P p ∂m₁) = RCLike.im (∫ p, P p ∂m₂)
    rw [← integral_im (hPI (m₁)),← integral_im (hPI m₂)]
    change (∫ p, (P p).im ∂m₁) = ∫ p, (P p).im ∂m₂
    simpa only [P,Complex.exp_ofReal_mul_I_im,Function.comp_apply] using
      hTest hGS hC (fun p => (hB p).2) hDS

set_option maxHeartbeats 1400000 in
/-- Postcomposition by the dilation flow preserves the enhanced angle and bridge law. -/
theorem circleChartEnhanced_map_dilation {sig : ℝ} (hSig : 0 < sig) (s : ℝ) :
    (circleChartEnhanced sig).map (circleCoordinateFlow (circleDilation s)) = circleChartEnhanced sig := by
  let a := thermalCoefficient sig
  let b := a*Real.exp (2*(‖s‖+1))+1
  let E (p : ℝ × Profile) := clockProfileEnergy p.2
  let Q := circleCoordinateFlow (circleDilation s)
  let μ := circleChartBase sig
  let ρ := circleChartEnhanced sig
  let w (p : ℝ × Profile) := Real.exp (a*E p-b*E (Q p))
  let w₀ (p : ℝ × Profile) := Real.exp (a*E p-b*E p)
  let D (p : ℝ × Profile) := ENNReal.ofReal (Real.exp (-b*E p))
  let ν := μ.withDensity fun p => ENNReal.ofReal (w p)
  let ν₀ := μ.withDensity fun p => ENNReal.ofReal (w₀ p)
  have hQ : Continuous Q := (contDiff_circleCoordinateFlow _).continuous
  have hE : Continuous E := contDiff_clockProfileEnergy.continuous.comp continuous_snd
  have hw : Continuous w := Real.continuous_exp.comp ((hE.const_mul a).sub ((hE.comp hQ).const_mul b))
  have hw₀ : Continuous w₀ := Real.continuous_exp.comp ((hE.const_mul a).sub (hE.const_mul b))
  have hD : Measurable D := (Real.continuous_exp.comp (hE.const_mul (-b))).measurable.ennreal_ofReal
  have ha : 0 ≤ a := by unfold a thermalCoefficient; positivity
  have hba : a*Real.exp (2*‖s‖) ≤ b := by
    have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith :
      2*‖s‖ ≤ 2*(‖s‖+1))) ha
    unfold b
    linarith
  have hb : a ≤ b := by
    have h : 1 ≤ Real.exp (2*‖s‖) := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by positivity)
    exact (le_mul_of_one_le_right ha h).trans hba
  have hwle (p : ℝ × Profile) : w p ≤ 1 := by
    change Real.exp (a*E p-b*E (Q p)) ≤ 1
    have h1 : E p ≤ Real.exp (2*‖s‖)*E (Q p) := circleCoordinateFlow_energy_le s p
    have h2 : a*E p ≤ b*E (Q p) :=
      (mul_le_mul_of_nonneg_left h1 ha).trans
        ((mul_assoc _ _ _).symm.le.trans
          (mul_le_mul_of_nonneg_right hba (clockProfileEnergy_nonneg _)))
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (sub_nonpos.mpr h2)
  have hw₀le (p : ℝ × Profile) : w₀ p ≤ 1 := by
    change Real.exp (a*E p-b*E p) ≤ 1
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (sub_nonpos.mpr (mul_le_mul_of_nonneg_right hb (clockProfileEnergy_nonneg _)))
  letI : IsFiniteMeasure ν := ⟨by
    change (μ.withDensity (fun p => ENNReal.ofReal (w p))) univ < ⊤
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact (lintegral_mono (g := fun _ => 1) fun p => by simpa using ENNReal.ofReal_le_ofReal (hwle p)).trans_lt
      (by simp [μ])⟩
  letI : IsFiniteMeasure ν₀ := ⟨by
    change (μ.withDensity (fun p => ENNReal.ofReal (w₀ p))) univ < ⊤
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact (lintegral_mono (g := fun _ => 1) fun p => by simpa using ENNReal.ofReal_le_ofReal (hw₀le p)).trans_lt
      (by simp [μ])⟩
  have hWeighted {G : ℝ × Profile → ℝ} (hG : ContDiff ℝ 1 G)
      {C : ℝ} (hC : 0 ≤ C) (hG₀ : ∀ p, ‖G p‖ ≤ C)
      (hG₁ : ∀ p h, ‖fderiv ℝ G p h‖ ≤ C*‖h‖) :
      (∫ p, G p ∂ν.map Q) = ∫ p, G p ∂ν₀ := by
    rw [integral_map hQ.measurable.aemeasurable hG.continuous.aestronglyMeasurable]
    change (∫ p, G (Q p) ∂μ.withDensity (fun p => ENNReal.ofReal (w p))) =
      ∫ p, G p ∂μ.withDensity (fun p => ENNReal.ofReal (w₀ p))
    rw [integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
        integral_withDensity_eq_integral_toReal_smul hw₀.measurable.ennreal_ofReal
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul,w,w₀]
    exact integral_circleCoordinateFlow_damped hSig s hG hC hG₀ hG₁
  have hEquality : ν.map Q = ν₀ := measure_eq_of_bounded_smooth_tests hWeighted
  have hρ : ρ = μ.withDensity (fun p => ENNReal.ofReal (Real.exp (a*E p))) := rfl
  have hρ' : Measurable (fun p => ENNReal.ofReal (Real.exp (a*E p))) :=
    (Real.continuous_exp.comp (hE.const_mul a)).measurable.ennreal_ofReal
  have hρD : ν = ρ.withDensity (D ∘ Q) := by
    rw [hρ, ← withDensity_mul μ hρ' (hD.comp hQ.measurable)]
    exact congrArg μ.withDensity (funext fun p => ofReal_exp_sub_mul (a*E p) b (E (Q p)))
  have hρD₀ : ν₀ = ρ.withDensity D := by
    rw [hρ, ← withDensity_mul μ hρ' hD]
    exact congrArg μ.withDensity (funext fun p => ofReal_exp_sub_mul (a*E p) b (E p))
  have hFinal := hEquality
  rw [hρD,hρD₀,map_withDensity_of_comp ρ hQ.measurable hD] at hFinal
  have hne (p : ℝ × Profile) : D p ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have ht (p : ℝ × Profile) : D p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hCancel (m : Measure (ℝ × Profile)) :
      (m.withDensity D).withDensity (fun x => (D x)⁻¹) = m :=
    withDensity_inv_same hD (ae_of_all _ hne) (ae_of_all _ ht)
  exact (hCancel (ρ.map Q)).symm.trans
    ((congrArg (fun m : Measure (ℝ × Profile) => m.withDensity fun x => (D x)⁻¹) hFinal).trans
      (hCancel ρ))

end KPZJT.Geometry
