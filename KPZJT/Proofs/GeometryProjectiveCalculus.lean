import KPZJT.Proofs.GeometryCircle
import KPZJT.Proofs.GeometrySchwarzian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace KPZJT.Geometry

theorem projectiveDenominator_re_pos (g : ProjectiveGroup) (x : UnitCircle) :
    0 < (projectiveDenominator g x).re := by
  let z := star g.1.val * (x.toCircle : ℂ)
  have hz : ‖z‖ < 1 := by
    simpa only [z, norm_mul, norm_star, Circle.norm_coe, mul_one] using g.1.property
  change 0 < (1-z).re
  rw [Complex.sub_re, Complex.one_re]
  exact sub_pos.mpr ((Complex.re_le_norm z).trans_lt hz)

theorem projectiveDerivative_pos (g : ProjectiveGroup) (x : UnitCircle) :
    0 < projectiveDerivative g x := by
  unfold projectiveDerivative
  have h : 0 < 1-‖g.1.val‖^2 := by
    have ha := g.1.property
    nlinarith [mul_pos (sub_pos.mpr ha) (show 0 < 1+‖g.1.val‖ by positivity)]
  exact div_pos h (sq_pos_of_pos (norm_pos_iff.mpr (projectiveDenominator_ne_zero g x)))

theorem addCircle_exp (x : ℝ) :
    (AddCircle.toCircle (x : UnitCircle) : ℂ) =
      Complex.exp ((↑(2*Real.pi*x) : ℂ) * Complex.I) := by
  rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]

theorem addCircle_arg_coe (θ : UnitCircle) :
    ((Complex.arg (θ.toCircle : ℂ) / (2*Real.pi) : ℝ) : UnitCircle) = θ := by
  apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  rw [addCircle_exp, show 2*Real.pi*(Complex.arg (θ.toCircle : ℂ) / (2*Real.pi)) =
    Complex.arg (θ.toCircle : ℂ) by field_simp [Real.pi_ne_zero]]
  have h := Complex.norm_mul_exp_arg_mul_I (θ.toCircle : ℂ)
  rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
  exact h

theorem projectiveLift_coe (g : ProjectiveGroup) (x : ℝ) :
    (projectiveLift g x : UnitCircle) = projectivePoint g (x : UnitCircle) := by
  unfold projectiveLift projectivePoint
  rw [AddCircle.coe_sub, AddCircle.coe_add, addCircle_arg_coe]

theorem projectiveLift_period (g : ProjectiveGroup) (x : ℝ) :
    projectiveLift g (x+1) = projectiveLift g x+1 := by
  have h : ((x+1 : ℝ) : UnitCircle) = (x : UnitCircle) := by
    rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
  unfold projectiveLift
  rw [h]
  ring

private theorem denominatorLift_hasDerivAt (g : ProjectiveGroup) (x : ℝ) :
    HasDerivAt (fun x : ℝ => projectiveDenominator g (x : UnitCircle))
      ((↑(2*Real.pi) : ℂ) * Complex.I * (projectiveDenominator g (x : UnitCircle)-1)) x := by
  have hUnit : HasDerivAt (fun x : ℝ => Complex.exp ((↑(2*Real.pi*x) : ℂ) * Complex.I))
      (Complex.exp ((↑(2*Real.pi*x) : ℂ) * Complex.I) * ((↑(2*Real.pi) : ℂ)*Complex.I)) x := by
    simpa only [id_eq, mul_one] using
      ((((hasDerivAt_id x).const_mul (2*Real.pi)).ofReal_comp).mul_const Complex.I).cexp
  have he : (fun x : ℝ => projectiveDenominator g (x : UnitCircle)) =
    (fun x : ℝ => 1 - star g.1.val * Complex.exp ((↑(2*Real.pi*x) : ℂ)*Complex.I)) := by
    funext y
    unfold projectiveDenominator
    rw [addCircle_exp]
  rw [he]
  convert (hasDerivAt_const x (1 : ℂ)).sub (hUnit.const_mul (star g.1.val)) using 1
  unfold projectiveDenominator
  rw [addCircle_exp]
  ring

set_option maxHeartbeats 1000000 in
theorem projectiveLift_hasDerivAt (g : ProjectiveGroup) (x : ℝ) :
    HasDerivAt (projectiveLift g) (projectiveDerivative g (x : UnitCircle)) x := by
  let F := fun t : ℝ => projectiveDenominator g (t : UnitCircle)
  let d := F x
  let a := d.re
  let b := d.im
  have aPos : 0 < a := projectiveDenominator_re_pos g (x : UnitCircle)
  have hF : HasDerivAt F ((↑(2*Real.pi) : ℂ) * Complex.I * (d-1)) x :=
    denominatorLift_hasDerivAt g x
  have hRe : HasDerivAt (fun t => (F t).re) (-2*Real.pi*b) x := by
    have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hF
    change HasDerivAt (fun t => (F t).re) (((↑(2*Real.pi) : ℂ) * Complex.I * (d-1)).re) x at hh
    have he : ((↑(2*Real.pi) : ℂ) * Complex.I * (d-1)).re = -2*Real.pi*b := by
      simp [Complex.mul_re, Complex.mul_im, Complex.sub_im, b]
    exact he ▸ hh
  have hIm : HasDerivAt (fun t => (F t).im) (2*Real.pi*(a-1)) x := by
    have hh := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hF
    change HasDerivAt (fun t => (F t).im) (((↑(2*Real.pi) : ℂ) * Complex.I * (d-1)).im) x at hh
    have he : ((↑(2*Real.pi) : ℂ) * Complex.I * (d-1)).im = 2*Real.pi*(a-1) := by
      simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, a]
    exact he ▸ hh
  have hArg := (Real.hasDerivAt_arctan (b/a)).comp x (hIm.div hRe aPos.ne')
  let c := Complex.arg (g.2.toCircle : ℂ) / (2*Real.pi)
  have h := ((hasDerivAt_id x).const_add c).sub (hArg.div_const Real.pi)
  convert h using 1
  · rfl
  · have hNorm : ‖d‖^2 = a^2+b^2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have hCoeff : 1-‖g.1.val‖^2 = 2*a-(a^2+b^2) := by
      have hz : ‖1-d‖ = ‖g.1.val‖ := by
        change ‖1-(1-star g.1.val*(AddCircle.toCircle (x : UnitCircle) : ℂ))‖ = _
        rw [sub_sub_cancel, norm_mul, norm_star, Circle.norm_coe, mul_one]
      rw [← hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub, a, b]
      ring
    have hD : 0 < a^2+b^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos aPos) (sq_nonneg _)
    change (1-‖g.1.val‖^2)/‖d‖^2 =
      1 -(1/(1+(b/a)^2) * (((2*Real.pi*(a-1))*a-b*(-2*Real.pi*b))/a^2))/Real.pi
    rw [hCoeff, hNorm]
    field_simp
    <;> ring

private theorem continuous_circleValue (φ : CircleDiffeomorphism) : Continuous (circleValue φ) := by
  unfold circleValue intervalValue
  exact continuous_const.add ((AddCircle.continuous_mk' (1 : ℝ)).comp
    (unitPrimitive (intervalClock φ.2.val).val).continuous)

private theorem continuous_circleDerivative (φ : CircleDiffeomorphism) :
    Continuous (circleDerivative φ) := by
  exact (intervalClock φ.2.val).val.continuous.div_const 1

theorem continuous_projectiveDerivative (g : ProjectiveGroup) :
    Continuous (projectiveDerivative g) := by
  have hDen : Continuous (projectiveDenominator g) :=
    continuous_const.sub (continuous_const.mul
      (continuous_subtype_val.comp AddCircle.continuous_toCircle))
  exact continuous_const.div (hDen.norm.pow 2)
    (fun x => pow_ne_zero 2 (norm_ne_zero_iff.mpr (projectiveDenominator_ne_zero g x)))

private theorem circleDerivative_pos (φ : CircleDiffeomorphism) (t : unitInterval) :
    0 < circleDerivative φ t :=
  div_pos ((intervalClock φ.2.val).property.1 t) zero_lt_one

theorem circleValue_zero (φ : CircleDiffeomorphism) : circleValue φ 0 = φ.1 := by
  have h : intervalValue (intervalClock φ.2.val) 0 = 0 := by
    change (∫ s in (0 : ℝ)..0, (intervalClock φ.2.val).val (clampUnit s)) = 0
    exact intervalIntegral.integral_same
  simp [circleValue, h]

theorem circleValue_one (φ : CircleDiffeomorphism) : circleValue φ 1 = φ.1 := by
  unfold circleValue intervalValue
  rw [(intervalClock φ.2.val).property.2, AddCircle.coe_period, add_zero]

def liftCircle (φ : CircleDiffeomorphism) (x : ℝ) : ℝ :=
  Complex.arg (φ.1.toCircle : ℂ) / (2*Real.pi) +
    ∫ s in (0 : ℝ)..x, (intervalClock φ.2.val).val (clampUnit s)

theorem liftCircle_hasDerivAt (φ : CircleDiffeomorphism) (t : unitInterval) :
    HasDerivAt (liftCircle φ) (circleDerivative φ t) t.val := by
  let f := fun s : ℝ => (intervalClock φ.2.val).val (clampUnit s)
  have h : Continuous f := (intervalClock φ.2.val).val.continuous.comp continuous_projIcc
  have hClamp : clampUnit t.val = t := Set.projIcc_of_mem _ t.property
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (h.intervalIntegrable 0 (t : ℝ)) h.stronglyMeasurable.stronglyMeasurableAtFilter
      h.continuousAt).const_add (Complex.arg (φ.1.toCircle : ℂ) / (2*Real.pi))
  change HasDerivAt (liftCircle φ) ((intervalClock φ.2.val).val (clampUnit t.val)) t.val at hd
  rw [hClamp] at hd
  simpa only [circleDerivative, intervalDerivative, div_one] using hd

theorem liftCircle_coe (φ : CircleDiffeomorphism) (t : unitInterval) :
    (liftCircle φ t.val : UnitCircle) = circleValue φ t := by
  unfold liftCircle circleValue
  rw [AddCircle.coe_add, addCircle_arg_coe]
  rfl

theorem liftCircle_period (φ : CircleDiffeomorphism) :
    liftCircle φ 1 = liftCircle φ 0+1 := by
  unfold liftCircle
  have h : (∫ s in (0 : ℝ)..1, (intervalClock φ.2.val).val (clampUnit s)) = 1 :=
    (intervalClock φ.2.val).property.2
  rw [intervalIntegral.integral_same, add_zero, h]

private def composedVelocity (g : ProjectiveGroup) (φ : CircleDiffeomorphism) : Profile :=
  ⟨fun t => projectiveDerivative g (circleValue φ t) * circleDerivative φ t,
    ((continuous_projectiveDerivative g).comp (continuous_circleValue φ)).mul
      (continuous_circleDerivative φ)⟩

private def composedLift (g : ProjectiveGroup) (φ : CircleDiffeomorphism) (x : ℝ) : ℝ :=
  projectiveLift g (liftCircle φ x)

private theorem composedLift_hasDerivAt (g : ProjectiveGroup) (φ : CircleDiffeomorphism)
    (t : unitInterval) : HasDerivAt (composedLift g φ) (composedVelocity g φ t) t.val := by
  have h := (projectiveLift_hasDerivAt g (liftCircle φ t.val)).comp t.val (liftCircle_hasDerivAt φ t)
  rw [liftCircle_coe] at h
  exact h

private theorem composedLift_primitive (g : ProjectiveGroup) (φ : CircleDiffeomorphism)
    (t : unitInterval) :
    unitPrimitive (composedVelocity g φ) t =
      composedLift g φ t.val - composedLift g φ 0 := by
  let f := fun s : ℝ => composedVelocity g φ (clampUnit s)
  have h : Continuous f := (composedVelocity g φ).continuous.comp continuous_projIcc
  change (∫ s in (0 : ℝ)..t.val, f s) = _
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (h.intervalIntegrable _ _)
  intro x hx
  rw [uIcc_of_le t.property.1] at hx
  have hxt : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1,hx.2.trans t.property.2⟩
  change HasDerivAt (composedLift g φ) (composedVelocity g φ (clampUnit x)) x
  have hClamp : clampUnit x = ⟨x,hxt⟩ := Set.projIcc_of_mem _ hxt
  rw [hClamp]
  exact composedLift_hasDerivAt g φ ⟨x,hxt⟩

private def composedIntervalClock (g : ProjectiveGroup) (φ : CircleDiffeomorphism) :
    IntervalDiffeomorphism :=
  ⟨composedVelocity g φ, fun t =>
      mul_pos (projectiveDerivative_pos g _) (circleDerivative_pos φ t), by
    rw [composedLift_primitive]
    change composedLift g φ 1 - composedLift g φ 0 = 1
    rw [composedLift, liftCircle_period, projectiveLift_period, composedLift, add_sub_cancel_left]⟩

private theorem composedVelocity_log (g : ProjectiveGroup) (φ : CircleDiffeomorphism)
    (t : unitInterval) :
    Real.log (composedVelocity g φ t) =
      Real.log ((1-‖g.1.val‖^2) / pathArea 1 φ.2.val) +
        φ.2.val t + projectiveLogCorrection g φ t := by
  let d := ‖projectiveDenominator g (circleValue φ t)‖
  let c := 1-‖g.1.val‖^2
  let A := pathArea 1 φ.2.val
  have hD : 0 < d := norm_pos_iff.mpr (projectiveDenominator_ne_zero g _)
  have hC : 0 < c := by
    have h := g.1.property
    dsimp only [c]
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 1+‖g.1.val‖ by positivity)]
  have hA : 0 < A := by
    dsimp only [A]
    rw [pathArea_eq_physical_unitArea, one_mul]
    exact exponentialUnitArea_pos _
  change Real.log ((c/d^2) * circleDerivative φ t) =
    Real.log (c/A) + φ.2.val t + (-2 * Real.log d)
  rw [circleDerivative, intervalClock_derivative]
  change Real.log ((c/d^2) * (Real.exp (φ.2.val t)/A)) = _
  rw [Real.log_mul (div_ne_zero hC.ne' (pow_ne_zero _ hD.ne'))
      (div_ne_zero (Real.exp_ne_zero _) hA.ne'),
    Real.log_div hC.ne' (pow_ne_zero _ hD.ne'), Real.log_div (Real.exp_ne_zero _) hA.ne',
    Real.log_div hC.ne' hA.ne', Real.log_pow, Real.log_exp]
  ring

private theorem projectivePostcompose_clock (g : ProjectiveGroup) (φ : CircleDiffeomorphism) :
    intervalClock (projectivePostcompose g φ).2.val = composedIntervalClock g φ := by
  have hInv : (inverseIntervalClock (composedIntervalClock g φ)).val =
      (projectivePostcompose g φ).2.val := by
    ext t
    let C := projectiveLogCorrection g φ
    let v := composedVelocity g φ
    change Real.log (v t) - Real.log (v 0) =
      (φ.2.val t + C t) - (φ.2.val 0 + C 0) -
        (t : ℝ) * ((φ.2.val 1 + C 1) - (φ.2.val 0 + C 0))
    have hC : C 1 = C 0 := by
      change -2 * Real.log ‖projectiveDenominator g (circleValue φ 1)‖ =
        -2 * Real.log ‖projectiveDenominator g (circleValue φ 0)‖
      rw [circleValue_one, circleValue_zero]
    rw [show Real.log (v t) = _ from composedVelocity_log g φ t,
      show Real.log (v 0) = _ from composedVelocity_log g φ 0,
      φ.2.property.1, φ.2.property.2, hC]
    ring
  rw [← hInv, intervalClock_inverseIntervalClock]

theorem projectivePostcompose_derivative (g : ProjectiveGroup) (φ : CircleDiffeomorphism)
    (t : unitInterval) :
    circleDerivative (projectivePostcompose g φ) t =
      projectiveDerivative g (circleValue φ t) * circleDerivative φ t := by
  rw [circleDerivative, projectivePostcompose_clock]
  change composedVelocity g φ t / 1 = _
  rw [div_one]
  rfl

theorem projectivePostcompose_value (g : ProjectiveGroup) (φ : CircleDiffeomorphism)
    (t : unitInterval) :
    circleValue (projectivePostcompose g φ) t = projectivePoint g (circleValue φ t) := by
  have hLift (t : unitInterval) :
      (composedLift g φ t.val : UnitCircle) = projectivePoint g (circleValue φ t) := by
    rw [composedLift, projectiveLift_coe, liftCircle_coe]
  change projectivePoint g φ.1 + (unitPrimitive (intervalClock
    (projectivePostcompose g φ).2.val).val t : UnitCircle) = _
  rw [projectivePostcompose_clock]
  change projectivePoint g φ.1 + (unitPrimitive (composedVelocity g φ) t : UnitCircle) = _
  rw [composedLift_primitive, AddCircle.coe_sub, ← hLift]
  have h0 := hLift 0
  rw [circleValue_zero] at h0
  change (composedLift g φ 0 : UnitCircle) = _ at h0
  rw [← h0]
  abel

theorem projectiveDilation_derivative_zero (c : ℝ) (hc : 0 < c) :
    projectiveDerivative (projectiveDilation c hc) 0 = c := by
  let k := (c-1)/(c+1)
  have hRot : (AddCircle.toCircle (0 : UnitCircle) : ℂ) = 1 := by simp
  change (1-‖(k : ℂ)‖^2)/‖1-star (k : ℂ)*(AddCircle.toCircle (0 : UnitCircle) : ℂ)‖^2 = _
  rw [hRot, mul_one, Complex.star_def, Complex.conj_ofReal,
    show (1 : ℂ)-↑k = (↑(1-k) : ℂ) from by push_cast; ring,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have hc' : 0 < c+1 := by positivity
  have hk : 1 - k = 2/(c+1) := by dsimp only [k]; field_simp; ring
  rw [hk]
  dsimp only [k]
  field_simp
  ring

theorem circleRepresentativeLength_dilation {L : ℝ} (hL : 0 < L) (c : ℝ) (hc : 0 < c)
    (φ : CircleDiffeomorphism) (hφ : φ.1 = 0) :
    circleRepresentativeLength L (projectivePostcompose (projectiveDilation c hc) φ) =
      circleRepresentativeLength L φ / c := by
  unfold circleRepresentativeLength
  rw [projectivePostcompose_derivative, circleValue_zero, hφ, projectiveDilation_derivative_zero]
  have hn := (circleDerivative_pos φ 0).ne'
  field_simp

theorem circleObstructions {L variance : ℝ} (hL : 0 < L) (hvar : 0 < variance) (u v : ℝ) :
    CircleObstructions L variance u v := by
  refine ⟨smoothSchwarzianSign L variance, rawIntervalLaw_ae_derivative_mismatch hL hvar u v,
    suppressiveIntervalLaw_ae_derivative_mismatch hL hvar u v, circleDerivative_endpoints,
    circleRepresentativeLength_dilation hL, ?_⟩
  let φ : CircleDiffeomorphism := (0, pinProfile 0)
  refine ⟨projectiveDilation 2 two_pos, φ, ?_⟩
  rw [circleRepresentativeLength_dilation hL 2 two_pos φ rfl]
  have h : 0 < circleRepresentativeLength L φ := by
    unfold circleRepresentativeLength
    exact div_pos Real.pi_pos (div_pos (circleDerivative_pos φ 0) hL)
  linarith

end KPZJT.Geometry
