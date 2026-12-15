import KPZJT.Proofs.GeometryCircleFlowLaw
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace KPZJT.Geometry

private theorem mul_exp_neg_le_one (x : ℝ) : x*Real.exp (-x) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  linarith [Real.add_one_le_exp x]

set_option maxHeartbeats 2100000 in
/-- The damped weighted integral is constant along a bounded portion of the dilation flow. -/
theorem integral_circleCoordinateFlow_damped {sig : ℝ} (hSig : 0 < sig) (s : ℝ)
    {G : ℝ × Profile → ℝ} (hG : ContDiff ℝ 1 G)
    {C : ℝ} (hC : 0 ≤ C) (hG₀ : ∀ p, ‖G p‖ ≤ C)
    (hG₁ : ∀ p h, ‖fderiv ℝ G p h‖ ≤ C*‖h‖) :
    let a := thermalCoefficient sig
    let b := a * Real.exp (2*(‖s‖+1)) + 1
    (∫ p, Real.exp (a*clockProfileEnergy p.2 -
        b*clockProfileEnergy (circleCoordinateFlow (circleDilation s) p).2) *
      G (circleCoordinateFlow (circleDilation s) p) ∂circleChartBase sig) =
    ∫ p, Real.exp (a*clockProfileEnergy p.2-b*clockProfileEnergy p.2) * G p ∂circleChartBase sig := by
  intro a b
  let S := ‖s‖+1
  let U := Metric.ball (0 : ℝ) S
  let Q (t : ℝ) := circleCoordinateFlow (circleDilation t)
  let E (p : ℝ × Profile) := clockProfileEnergy p.2
  let H (t : ℝ) (p : ℝ × Profile) := Real.exp (a*E p-b*E (Q t p)) * G (Q t p)
  let D (t : ℝ) (p : ℝ × Profile) := Real.exp (a*E p-b*E (Q t p)) *
    (-(b*fderiv ℝ E (Q t p) (dilationField (Q t p)))*G (Q t p) +
      fderiv ℝ G (Q t p) (dilationField (Q t p)))
  have ha : 0 ≤ a := by unfold a thermalCoefficient; positivity
  have hb : 0 ≤ b := by
    dsimp only [b]
    positivity
  have hE : ContDiff ℝ 1 E := contDiff_clockProfileEnergy.comp contDiff_snd
  have hQ (t : ℝ) : ContDiff ℝ 1 (Q t) := contDiff_circleCoordinateFlow (circleDilation t)
  have hD₀ (p h : ℝ × Profile) :
      fderiv ℝ E p h = fderiv ℝ clockProfileEnergy p.2 h.2 := by
    have hh := (contDiff_clockProfileEnergy.differentiable one_ne_zero p.2).hasFDerivAt.comp p
      (ContinuousLinearMap.snd ℝ ℝ Profile).hasFDerivAt
    change HasFDerivAt E _ p at hh
    rw [hh.fderiv]
    rfl
  have hE₁ (p h : ℝ × Profile) : ‖fderiv ℝ E p h‖ ≤ 4*E p*‖h‖ := by
    rw [hD₀]
    exact (norm_fderiv_clockProfileEnergy_apply_le p.2 h.2).trans
      (mul_le_mul_of_nonneg_left (norm_prod_le_iff.mp (le_refl ‖h‖)).2
        (mul_nonneg (by norm_num) (clockProfileEnergy_nonneg p.2)))
  have hExpArg (t : ℝ) (ht : t ∈ U) (p : ℝ × Profile) :
      a*E p-b*E (Q t p) ≤ -E (Q t p) := by
    have ht' : ‖t‖ ≤ S := by
      change dist t 0 < S at ht
      simpa only [dist_zero_right] using ht.le
    have hEq : b = a*Real.exp (2*S)+1 := rfl
    have he := clockProfileEnergy_nonneg (Q t p).2
    have h1 : E p ≤ Real.exp (2*S)*E (Q t p) :=
      (circleCoordinateFlow_energy_le t p).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by linarith)) he)
    rw [hEq]
    linarith [mul_le_mul_of_nonneg_left h1 ha]
  have hExp₀ (t : ℝ) (ht : t ∈ U) (p : ℝ × Profile) :
      Real.exp (a*E p-b*E (Q t p)) ≤ 1 := by
    apply (Real.exp_le_exp.mpr (hExpArg t ht p)).trans
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (clockProfileEnergy_nonneg _))
  have hExp₁ (t : ℝ) (ht : t ∈ U) (p : ℝ × Profile) :
      E (Q t p)*Real.exp (a*E p-b*E (Q t p)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hExpArg t ht p))
      (clockProfileEnergy_nonneg _)).trans (mul_exp_neg_le_one _)
  have hExp₂ (t : ℝ) (ht : t ∈ U) (p : ℝ × Profile) :
      E p*Real.exp (a*E p-b*E (Q t p)) ≤ Real.exp (2*S) := by
    have ht' : ‖t‖ ≤ S := by
      change dist t 0 < S at ht
      simpa only [dist_zero_right] using ht.le
    have hE' := circleCoordinateFlow_energy_le t p
    change E p ≤ Real.exp (2*‖t‖)*E (Q t p) at hE'
    calc
      _ ≤ Real.exp (2*‖t‖)*E (Q t p)*Real.exp (a*E p-b*E (Q t p)) :=
        mul_le_mul_of_nonneg_right hE' (Real.exp_pos _).le
      _ ≤ Real.exp (2*‖t‖)*1 := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hExp₁ t ht p) (Real.exp_pos _).le
      _ ≤ Real.exp (2*S) := by rw [mul_one]; exact Real.exp_le_exp.mpr (by linarith)
  have hH (t : ℝ) : ContDiff ℝ 1 (H t) := by
    have haE : ContDiff ℝ 1 (fun p => a*E p) := contDiff_const.mul hE
    have hbE : ContDiff ℝ 1 (fun p => b*E (Q t p)) := contDiff_const.mul (hE.comp (hQ t))
    exact (Real.contDiff_exp.comp (haE.sub hbE)).mul (hG.comp (hQ t))
  have hD (t : ℝ) : Continuous (D t) := by
    have hField := continuous_dilationField.comp (hQ t).continuous
    have hE' := ((hE.continuous_fderiv (by norm_num)).comp (hQ t).continuous).clm_apply hField
    have hG' := ((hG.continuous_fderiv (by norm_num)).comp (hQ t).continuous).clm_apply hField
    exact (Real.continuous_exp.comp ((hE.continuous.const_mul a).sub
      ((hE.continuous.comp (hQ t).continuous).const_mul b))).mul
      (((hE'.const_mul b).neg.mul (hG.continuous.comp (hQ t).continuous)).add hG')
  have hH₀ (t : ℝ) (ht : t ∈ U) (p : ℝ × Profile) : ‖H t p‖ ≤ C := by
    dsimp only [H]
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul (hExp₀ t ht p) (hG₀ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hD₁ (t : ℝ) (ht : t ∈ U) (p : ℝ × Profile) : ‖D t p‖ ≤ 8*b*C+2*C := by
    let z := Q t p
    let w := Real.exp (a*E p-b*E z)
    have hX := norm_dilationField_le z
    have h1 := (hE₁ z (dilationField z)).trans (mul_le_mul_of_nonneg_left hX
      (mul_nonneg (by norm_num) (clockProfileEnergy_nonneg z.2)))
    have h2 := (hG₁ z (dilationField z)).trans (mul_le_mul_of_nonneg_left hX hC)
    dsimp only [D]
    change ‖w * (_+_)‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le).trans
    rw [norm_mul,norm_neg,norm_mul,Real.norm_of_nonneg hb,mul_add]
    have hz : 0 ≤ E z := clockProfileEnergy_nonneg _
    have hFirst := mul_le_mul (mul_le_mul_of_nonneg_left h1 hb) (hG₀ z) (norm_nonneg _) (by positivity)
    have hw0 : w ≤ 1 := hExp₀ t ht p
    have hw1 : E z*w ≤ 1 := hExp₁ t ht p
    refine add_le_add ?_ ?_
    · apply (mul_le_mul_of_nonneg_left hFirst (Real.exp_pos _).le).trans
      calc
        w * (b * (4 * E z * 2) * C) = (8*b*C)*(E z*w) := by ring
        _ ≤ (8*b*C)*1 := mul_le_mul_of_nonneg_left hw1 (by positivity)
        _ = _ := mul_one _
    · exact (mul_le_mul hw0 h2 (norm_nonneg _) zero_le_one).trans_eq (by ring)
  have hTime (t : ℝ) (p : ℝ × Profile) : HasDerivAt (fun r => H r p) (D t p) t := by
    have hf : HasDerivAt (fun r => Q r p) (dilationField (Q t p)) t :=
      circleCoordinateFlow_dilation_hasDerivAt t p
    have he := (hE.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hf
    have hg := (hG.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hf
    have hh := (((he.const_mul b).const_sub (a*E p)).exp).mul hg
    change HasDerivAt (fun r => H r p) _ t at hh
    refine hh.congr_deriv ?_
    dsimp only [D,Function.comp_apply]
    ring
  have hSpace (t : ℝ) (p h : ℝ × Profile) :
      fderiv ℝ (H t) p h =
        Real.exp (a*E p-b*E (Q t p)) *
          ((a*fderiv ℝ E p h-b*fderiv ℝ E (Q t p) (fderiv ℝ (Q t) p h))*G (Q t p) +
            fderiv ℝ G (Q t p) (fderiv ℝ (Q t) p h)) := by
    have hq := ((hQ t).differentiable one_ne_zero p).hasFDerivAt
    have he₁ := (hE.differentiable one_ne_zero p).hasFDerivAt
    have he₂ := (hE.differentiable one_ne_zero (Q t p)).hasFDerivAt.comp p hq
    have hg := (hG.differentiable one_ne_zero (Q t p)).hasFDerivAt.comp p hq
    have hh := (((he₁.const_mul a).sub (he₂.const_mul b)).exp).mul hg
    change HasFDerivAt (H t) _ p at hh
    rw [hh.fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply,smul_eq_mul,Function.comp_apply,Pi.sub_apply]
    ring
  have hH₁ (t : ℝ) (ht : t ∈ U) :
      ∃ B : ℝ, 0 ≤ B ∧ C ≤ B ∧ ∀ p h, ‖fderiv ℝ (H t) p h‖ ≤ B*‖h‖ := by
    obtain ⟨K,hK⟩ := circleCoordinateFlow_dilation_lipschitz t
    have hK' (p h : ℝ × Profile) : ‖fderiv ℝ (Q t) p h‖ ≤ (K : ℝ)*‖h‖ :=
      ((fderiv ℝ (Q t) p).le_opNorm h).trans (mul_le_mul_of_nonneg_right
        (norm_fderiv_le_of_lipschitz ℝ hK) (norm_nonneg _))
    have hK₀ : 0 ≤ (K : ℝ) := K.coe_nonneg
    have hCB : C ≤ C+4*a*C*Real.exp (2*S)+4*b*C*K+C*K := by
      have h1 : 0 ≤ 4*a*C*Real.exp (2*S) := by positivity
      have h2 : 0 ≤ 4*b*C*K := by positivity
      have h3 : 0 ≤ C*K := by positivity
      linarith only [h1,h2,h3]
    refine ⟨C+4*a*C*Real.exp (2*S)+4*b*C*K+C*K,hC.trans hCB,hCB,?_⟩
    intro p h
    let z := Q t p
    let w := Real.exp (a*E p-b*E z)
    have hw0 : w ≤ 1 := hExp₀ t ht p
    have hw1 : E z*w ≤ 1 := hExp₁ t ht p
    have hw2 : E p*w ≤ Real.exp (2*S) := hExp₂ t ht p
    have hw : 0 ≤ w := (Real.exp_pos _).le
    have he := hE₁ p h
    have he' := (hE₁ z (fderiv ℝ (Q t) p h)).trans (mul_le_mul_of_nonneg_left (hK' p h)
      (mul_nonneg (by norm_num) (clockProfileEnergy_nonneg _)))
    have hg' := (hG₁ z (fderiv ℝ (Q t) p h)).trans (mul_le_mul_of_nonneg_left (hK' p h) hC)
    have hEp : 0 ≤ E p := clockProfileEnergy_nonneg _
    have hEz : 0 ≤ E z := clockProfileEnergy_nonneg _
    rw [hSpace,norm_mul,Real.norm_of_nonneg hw]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) hw).trans
    rw [norm_mul,mul_add]
    have hFirst : ‖a*fderiv ℝ E p h-b*fderiv ℝ E z (fderiv ℝ (Q t) p h)‖ ≤
        a*(4*E p*‖h‖)+b*(4*E z*((K : ℝ)*‖h‖)) := by
      apply (norm_sub_le _ _).trans
      rw [norm_mul,norm_mul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_left he ha) (mul_le_mul_of_nonneg_left he' hb)
    apply (add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul hFirst (hG₀ z) (norm_nonneg _) (by positivity)) hw)
      (mul_le_mul hw0 hg' (norm_nonneg _) zero_le_one)).trans
    calc
      _ = (4*a*C*‖h‖)*(E p*w) + (4*b*C*K*‖h‖)*(E z*w) + (C*K*‖h‖) := by ring
      _ ≤ (4*a*C*‖h‖)*Real.exp (2*S) + (4*b*C*K*‖h‖)*1 + (C*K*‖h‖) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hw2 (by positivity))
          (mul_le_mul_of_nonneg_left hw1 (by positivity))) le_rfl
      _ ≤ _ := by
        have h := mul_nonneg hC (norm_nonneg h)
        nlinarith only [h]
  have hZero (t : ℝ) (ht : t ∈ U) :
      HasDerivAt (fun r => ∫ p, H r p ∂circleChartBase sig) 0 t := by
    have hInt : Integrable (H t) (circleChartBase sig) :=
      Integrable.of_bound (hH t).continuous.aestronglyMeasurable _ (ae_of_all _ (hH₀ t ht))
    have hParam := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.isOpen_ball.mem_nhds ht)
      (Eventually.of_forall fun r => (hH r).continuous.aestronglyMeasurable) hInt
      (hD t).aestronglyMeasurable (ae_of_all _ fun p r hr => hD₁ r hr p)
      (integrable_const _) (ae_of_all _ fun p r _ => hTime r p)
    obtain ⟨B,hB,hBC,hB₁⟩ := hH₁ t ht
    have hIBP := integral_dilationField_chart hSig (hH t) hB
      (fun p => (hH₀ t ht p).trans hBC) hB₁
    have hEq (p : ℝ × Profile) :
        fderiv ℝ (H t) p (dilationField p) =
          D t p + H t p*(thermalCoefficient sig * fderiv ℝ clockProfileEnergy p.2 (dilationField p).2) := by
      rw [hSpace,circleCoordinateFlow_dilation_fderiv_field]
      dsimp only [D,H]
      rw [hD₀]
      change _ = _ + Real.exp _ * G _ * (a * _)
      ring
    have hRight : Integrable
        (fun p => H t p * (thermalCoefficient sig * fderiv ℝ clockProfileEnergy p.2 (dilationField p).2))
        (circleChartBase sig) := by
      let L (p : ℝ × Profile) := fderiv ℝ (H t) p (dilationField p)
      have hL : Integrable L (circleChartBase sig) :=
        Integrable.of_bound (((hH t).continuous_fderiv (by norm_num)).clm_apply
          continuous_dilationField).aestronglyMeasurable (B*2) (ae_of_all _ fun p =>
          (hB₁ p _).trans (mul_le_mul_of_nonneg_left (norm_dilationField_le p) hB))
      have hR := hL.sub hParam.1
      refine hR.congr (ae_of_all _ fun p => ?_)
      change fderiv ℝ (H t) p (dilationField p)-D t p = _
      rw [hEq]
      ring
    simp_rw [hEq] at hIBP
    rw [integral_add hParam.1 hRight] at hIBP
    have hz : (∫ p, D t p ∂circleChartBase sig) = 0 := by linarith
    exact hz ▸ hParam.2
  have hs : s ∈ U := by
    change dist s 0 < ‖s‖+1
    rw [dist_zero_right]
    linarith
  have h0 : (0 : ℝ) ∈ U := Metric.mem_ball_self (by unfold S; positivity)
  have hConst := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℝ) S).isPreconnected (fun x hx => (hZero x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hZero x hx).deriv) hs h0
  simpa only [H,Q,E,circleCoordinateFlow_dilation_zero] using hConst

end KPZJT.Geometry
