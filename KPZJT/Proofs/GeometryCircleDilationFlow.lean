import KPZJT.Proofs.GeometryCircleRotation
import KPZJT.Proofs.GeometryProjectiveCocycle

noncomputable section

open Set Filter
open scoped Topology

namespace KPZJT.Geometry

def circleDilation (s : ℝ) : ProjectiveGroup :=
  projectiveDilation (Real.exp s) (Real.exp_pos _)

def circleDilationGenerator (x : ℝ) : ℝ :=
  Real.sin (2*Real.pi*x)/(2*Real.pi)

def circleDilationGeneratorFirst (x : ℝ) : ℝ := Real.cos (2*Real.pi*x)

def circleDilationGeneratorSecond (x : ℝ) : ℝ := -(2*Real.pi)*Real.sin (2*Real.pi*x)

def circleDilationGeneratorThird (x : ℝ) : ℝ := -(2*Real.pi)^2*Real.cos (2*Real.pi*x)

theorem circleDilationGenerator_hasDerivAt (x : ℝ) :
    HasDerivAt circleDilationGenerator (circleDilationGeneratorFirst x) x := by
  have h := (((Real.hasDerivAt_sin (2*Real.pi*x)).comp x
    ((hasDerivAt_id x).const_mul (2*Real.pi))).div_const (2*Real.pi))
  refine h.congr_deriv ?_
  simp [circleDilationGeneratorFirst,id,Real.pi_ne_zero]

theorem circleDilationGeneratorFirst_hasDerivAt (x : ℝ) :
    HasDerivAt circleDilationGeneratorFirst (circleDilationGeneratorSecond x) x := by
  have h := (Real.hasDerivAt_cos (2*Real.pi*x)).comp x ((hasDerivAt_id x).const_mul (2*Real.pi))
  change HasDerivAt (fun t : ℝ => Real.cos (2*Real.pi*t)) (circleDilationGeneratorSecond x) x
  refine h.congr_deriv ?_
  simp [circleDilationGeneratorSecond,mul_comm]

theorem circleDilationGeneratorSecond_hasDerivAt (x : ℝ) :
    HasDerivAt circleDilationGeneratorSecond (circleDilationGeneratorThird x) x := by
  have h := ((Real.hasDerivAt_sin (2*Real.pi*x)).comp x
    ((hasDerivAt_id x).const_mul (2*Real.pi))).const_mul (-(2*Real.pi))
  refine h.congr_deriv ?_
  simp only [circleDilationGeneratorThird,id_eq,mul_one]
  ring

private def dilationRadius (s : ℝ) : ℝ := (Real.exp s-1)/(Real.exp s+1)

private theorem dilationRadius_hasDerivAt (s : ℝ) :
    HasDerivAt dilationRadius ((1-dilationRadius s^2)/2) s := by
  have h := ((Real.hasDerivAt_exp s).sub_const 1).div ((Real.hasDerivAt_exp s).add_const 1)
    (ne_of_gt (by positivity))
  refine h.congr_deriv ?_
  unfold dilationRadius
  field_simp
  ring

private def dilationDenominatorReal (s x : ℝ) : ℝ := 1-dilationRadius s*Real.cos (2*Real.pi*x)
private def dilationDenominatorImag (s x : ℝ) : ℝ := -dilationRadius s*Real.sin (2*Real.pi*x)

private theorem dilationDenominator_re (s x : ℝ) :
    (projectiveDenominator (circleDilation s) (x : UnitCircle)).re = dilationDenominatorReal s x := by
  change (1 - star ((dilationRadius s : ℝ) : ℂ) * (AddCircle.toCircle (x : UnitCircle) : ℂ)).re = _
  simp only [addCircle_exp, Complex.star_def,Complex.conj_ofReal,Complex.sub_re,Complex.one_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.exp_ofReal_mul_I_re,
    dilationDenominatorReal]

private theorem dilationDenominator_im (s x : ℝ) :
    (projectiveDenominator (circleDilation s) (x : UnitCircle)).im = dilationDenominatorImag s x := by
  change (1 - star ((dilationRadius s : ℝ) : ℂ) * (AddCircle.toCircle (x : UnitCircle) : ℂ)).im = _
  simp only [addCircle_exp, Complex.star_def,Complex.conj_ofReal,Complex.sub_im,Complex.one_im,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Complex.exp_ofReal_mul_I_im,
    dilationDenominatorImag,zero_sub,neg_mul]

private theorem dilationDenominatorReal_pos (s x : ℝ) : 0 < dilationDenominatorReal s x :=
  dilationDenominator_re s x ▸ projectiveDenominator_re_pos (circleDilation s) (x : UnitCircle)

private theorem circleDilation_lift_eq (s x : ℝ) :
    projectiveLift (circleDilation s) x =
      x-Real.arctan (dilationDenominatorImag s x/dilationDenominatorReal s x)/Real.pi := by
  unfold projectiveLift projectiveAngleShift
  dsimp only
  rw [dilationDenominator_re,dilationDenominator_im]
  change Complex.arg ((0 : UnitCircle).toCircle : ℂ)/(2*Real.pi) + x - _ = _
  simp

theorem continuous_circleDilation_lift_joint :
    Continuous (fun p : ℝ × ℝ => projectiveLift (circleDilation p.1) p.2) := by
  simp_rw [circleDilation_lift_eq]
  have hR : Continuous (fun p : ℝ × ℝ => dilationDenominatorReal p.1 p.2) := by
    unfold dilationDenominatorReal dilationRadius
    have hP : Continuous (fun p : ℝ × ℝ => Real.exp p.1+1) := by fun_prop
    exact continuous_const.sub
      ((((Real.continuous_exp.comp continuous_fst).sub continuous_const).div hP
        (fun _ => by positivity)).mul (Real.continuous_cos.comp (continuous_snd.const_mul _)))
  have hI : Continuous (fun p : ℝ × ℝ => dilationDenominatorImag p.1 p.2) := by
    unfold dilationDenominatorImag dilationRadius
    have hP : Continuous (fun p : ℝ × ℝ => Real.exp p.1+1) := by fun_prop
    exact ((((Real.continuous_exp.comp continuous_fst).sub continuous_const).div hP
      (fun _ => by positivity)).neg.mul (Real.continuous_sin.comp (continuous_snd.const_mul _)))
  exact continuous_snd.sub
    ((Real.continuous_arctan.comp (hI.div hR (fun p => (dilationDenominatorReal_pos p.1 p.2).ne'))).div_const _)

set_option maxHeartbeats 500000 in
private theorem circleDilation_lift_exp (s x : ℝ) :
    Complex.exp ((↑(2*Real.pi*projectiveLift (circleDilation s) x) : ℂ)*Complex.I) =
      (Complex.exp ((↑(2*Real.pi*x) : ℂ)*Complex.I)-dilationRadius s) /
        (1-(dilationRadius s : ℂ)*Complex.exp ((↑(2*Real.pi*x) : ℂ)*Complex.I)) := by
  rw [← addCircle_exp,projectiveLift_coe,projectivePoint_formula]
  unfold projectiveMap
  change ((0 : UnitCircle).toCircle : ℂ)*(_-dilationRadius s) /
    (1-star ((dilationRadius s : ℝ) : ℂ)*(AddCircle.toCircle (x : UnitCircle) : ℂ)) = _
  simp only [AddCircle.toCircle_zero,Circle.coe_one,one_mul,Complex.star_def,Complex.conj_ofReal,addCircle_exp]

private theorem circleDilation_lift_sin (s x : ℝ) :
    Real.sin (2*Real.pi*projectiveLift (circleDilation s) x) =
      (1-dilationRadius s^2)*Real.sin (2*Real.pi*x) /
        ((dilationDenominatorReal s x)^2+(dilationDenominatorImag s x)^2) := by
  have h := congrArg Complex.im (circleDilation_lift_exp s x)
  rw [Complex.exp_ofReal_mul_I_im,Complex.div_im,Complex.normSq_apply] at h
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.one_re,
    Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,zero_mul,add_zero,sub_zero,zero_sub] at h
  rw [h]
  unfold dilationDenominatorReal dilationDenominatorImag
  congr 1 <;> ring

private theorem circleDilation_lift_cos (s x : ℝ) :
    Real.cos (2*Real.pi*projectiveLift (circleDilation s) x) =
      ((1+dilationRadius s^2)*Real.cos (2*Real.pi*x)-2*dilationRadius s) /
        ((dilationDenominatorReal s x)^2+(dilationDenominatorImag s x)^2) := by
  have h := congrArg Complex.re (circleDilation_lift_exp s x)
  rw [Complex.exp_ofReal_mul_I_re,Complex.div_re,Complex.normSq_apply] at h
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.one_re,
    Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,zero_mul,add_zero,sub_zero,zero_sub] at h
  rw [h]
  have hDen : (1 - dilationRadius s * Real.cos (2*Real.pi*x)) *
      (1 - dilationRadius s * Real.cos (2*Real.pi*x)) +
      -(dilationRadius s * Real.sin (2*Real.pi*x)) * -(dilationRadius s * Real.sin (2*Real.pi*x)) =
      (dilationDenominatorReal s x)^2+(dilationDenominatorImag s x)^2 := by
    unfold dilationDenominatorReal dilationDenominatorImag
    ring
  rw [hDen,← add_div]
  congr 1
  nlinarith [congrArg (dilationRadius s * ·) (Real.sin_sq_add_cos_sq (2*Real.pi*x))]

set_option maxHeartbeats 650000 in
theorem circleDilation_lift_hasDerivAt_time (s x : ℝ) :
    HasDerivAt (fun t => projectiveLift (circleDilation t) x)
      (circleDilationGenerator (projectiveLift (circleDilation s) x)) s := by
  let r := dilationRadius s
  let a := dilationDenominatorReal s x
  let b := dilationDenominatorImag s x
  have ha : 0 < a := dilationDenominatorReal_pos s x
  have hD : 0 < a^2+b^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg b)
  have hR := dilationRadius_hasDerivAt s
  have hA : HasDerivAt (fun t => dilationDenominatorReal t x)
      (0-(1-r^2)/2*Real.cos (2*Real.pi*x)) s :=
    (hasDerivAt_const s 1).sub (hR.mul_const _)
  have hB : HasDerivAt (fun t => dilationDenominatorImag t x)
      (-((1-r^2)/2)*Real.sin (2*Real.pi*x)) s := hR.neg.mul_const _
  have h := (hasDerivAt_const s x).sub (((Real.hasDerivAt_arctan (b/a)).comp s (hB.div hA ha.ne')).div_const Real.pi)
  rw [show (fun t => projectiveLift (circleDilation t) x) =
    (fun t => x-Real.arctan (dilationDenominatorImag t x/dilationDenominatorReal t x)/Real.pi) from
    funext fun t => circleDilation_lift_eq t x]
  refine h.congr_deriv ?_
  rw [circleDilationGenerator,circleDilation_lift_sin]
  change 0 - (1/(1+(b/a)^2) * (((-((1-r^2)/2)*Real.sin (2*Real.pi*x))*a -
    b*(0-(1-r^2)/2*Real.cos (2*Real.pi*x)))/a^2))/Real.pi =
    ((1-r^2)*Real.sin (2*Real.pi*x)/(a^2+b^2))/(2*Real.pi)
  have hDen : 1+(b/a)^2 = (a^2+b^2)/a^2 := by field_simp
  rw [hDen]
  field_simp [ha.ne',hD.ne',Real.pi_ne_zero]
  unfold a b dilationDenominatorReal dilationDenominatorImag r
  ring

private theorem circleDilation_derivative_eq (s x : ℝ) :
    projectiveDerivative (circleDilation s) (x : UnitCircle) =
      (1-dilationRadius s^2) / ((dilationDenominatorReal s x)^2+(dilationDenominatorImag s x)^2) := by
  have he : (circleDilation s).1.val = (dilationRadius s : ℂ) := rfl
  rw [projectiveDerivative,he,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Complex.sq_norm,Complex.normSq_apply,dilationDenominator_re,dilationDenominator_im]
  ring

set_option maxHeartbeats 650000 in
theorem circleDilation_logDerivative_hasDerivAt_time (s x : ℝ) :
    HasDerivAt (fun t => projectiveLogDerivative (circleDilation t) x)
      (circleDilationGeneratorFirst (projectiveLift (circleDilation s) x)) s := by
  let r := dilationRadius s
  let a := dilationDenominatorReal s x
  let b := dilationDenominatorImag s x
  let k := 2*Real.pi
  let c := Real.cos (k*x)
  let d := Real.sin (k*x)
  let r' := (1-r^2)/2
  have ha : 0 < a := dilationDenominatorReal_pos s x
  have hD : 0 < a^2+b^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg b)
  have hR : HasDerivAt dilationRadius r' s := dilationRadius_hasDerivAt s
  have hA : HasDerivAt (fun t => dilationDenominatorReal t x) (0-r'*c) s :=
    (hasDerivAt_const s 1).sub (hR.mul_const _)
  have hB : HasDerivAt (fun t => dilationDenominatorImag t x) (-r'*d) s := hR.neg.mul_const _
  have hN : HasDerivAt (fun t => 1-dilationRadius t^2) (0-2*r*r') s := by
    refine ((hasDerivAt_const s (1 : ℝ)).sub (hR.pow 2)).congr_deriv ?_
    simp [r]
  have hNum : 0 < 1-r^2 := by
    have hder := projectiveDerivative_pos (circleDilation s) (x : UnitCircle)
    rw [circleDilation_derivative_eq] at hder
    exact (div_pos_iff_of_pos_right hD).mp hder
  have hh := (hN.div ((hA.pow 2).add (hB.pow 2)) hD.ne').log (div_pos hNum hD).ne'
  simp_rw [projectiveLogDerivative, circleDilation_derivative_eq]
  refine hh.congr_deriv ?_
  rw [circleDilationGeneratorFirst,circleDilation_lift_cos]
  simp only [Pi.add_apply,Pi.pow_apply,Nat.reduceSub,pow_one, Nat.cast_ofNat]
  change ((0-2*r*r')*(a^2+b^2) - (1-r^2)*(2*a*(0-r'*c)+2*b*(-r'*d))) /
    (a^2+b^2)^2 / ((1-r^2)/(a^2+b^2)) = ((1+r^2)*c-2*r)/(a^2+b^2)
  have ha' : a = 1-r*c := rfl
  have hb' : b = -r*d := rfl
  have htrig : d^2+c^2 = 1 := Real.sin_sq_add_cos_sq _
  have hD' : a^2+b^2 = 1+r^2-2*r*c := by
    rw [ha',hb']
    linear_combination r^2*htrig
  have hCross : 2*a*(0-r'*c)+2*b*(-r'*d) = (1-r^2)*(r-c) := by
    rw [ha',hb']
    dsimp only [r']
    linear_combination r*(1-r^2)*htrig
  rw [hCross]
  have hRatio : ((0-2*r*r')*(a^2+b^2) - (1-r^2)*((1-r^2)*(r-c))) /
      (a^2+b^2)^2 / ((1-r^2)/(a^2+b^2)) = (-r*(a^2+b^2)-(1-r^2)*(r-c))/(a^2+b^2) := by
    dsimp only [r']
    field_simp [hD.ne',hNum.ne']
    ring
  rw [hRatio]
  congr 1
  rw [hD']
  ring

end KPZJT.Geometry
