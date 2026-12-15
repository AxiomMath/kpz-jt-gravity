import KPZJT.Proofs.GeometryProjectiveCalculus

noncomputable section

open Filter Set
open scoped Topology

namespace KPZJT.Geometry

private def projectiveRadiusTerm (g : ProjectiveGroup) (x : ℝ) : ℂ :=
  star g.1.val * Complex.exp ((↑(2*Real.pi*x) : ℂ)*Complex.I)

private theorem norm_projectiveRadiusTerm (g : ProjectiveGroup) (x : ℝ) :
    ‖projectiveRadiusTerm g x‖ = ‖g.1.val‖ := by
  rw [projectiveRadiusTerm, norm_mul, norm_star, Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem projectiveRadiusTerm_hasDerivAt (g : ProjectiveGroup) (x : ℝ) :
    HasDerivAt (projectiveRadiusTerm g)
      (projectiveRadiusTerm g x * (↑(2*Real.pi) : ℂ)*Complex.I) x := by
  have h := ((((hasDerivAt_id x).const_mul (2*Real.pi)).ofReal_comp).mul_const Complex.I).cexp
  refine (h.const_mul (star g.1.val)).congr_deriv ?_
  simp only [projectiveRadiusTerm,id_eq,mul_one]
  ring

private theorem projectiveRadiusTerm_re_hasDerivAt (g : ProjectiveGroup) (x : ℝ) :
    HasDerivAt (fun y => (projectiveRadiusTerm g y).re) (-(2*Real.pi)*(projectiveRadiusTerm g x).im) x := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (projectiveRadiusTerm_hasDerivAt g x)
  refine h.congr_deriv ?_
  simp [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
  ring

private theorem projectiveRadiusTerm_im_hasDerivAt (g : ProjectiveGroup) (x : ℝ) :
    HasDerivAt (fun y => (projectiveRadiusTerm g y).im) ((2*Real.pi)*(projectiveRadiusTerm g x).re) x := by
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (projectiveRadiusTerm_hasDerivAt g x)
  refine h.congr_deriv ?_
  simp [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
  ring

private def projectiveDenominatorSq (g : ProjectiveGroup) (x : ℝ) : ℝ :=
  1 + ‖g.1.val‖^2 - 2*(projectiveRadiusTerm g x).re

private theorem projectiveDenominatorSq_eq (g : ProjectiveGroup) (x : ℝ) :
    projectiveDenominatorSq g x = ‖projectiveDenominator g (x : UnitCircle)‖^2 := by
  rw [projectiveDenominatorSq,projectiveDenominator, addCircle_exp]
  change 1 + ‖g.1.val‖^2 - 2*(projectiveRadiusTerm g x).re =
    ‖1-projectiveRadiusTerm g x‖^2
  have h := Complex.normSq_eq_norm_sq (projectiveRadiusTerm g x)
  rw [norm_projectiveRadiusTerm] at h
  rw [Complex.normSq_apply] at h
  rw [Complex.sq_norm (1-projectiveRadiusTerm g x),
    Complex.normSq_apply (1-projectiveRadiusTerm g x),Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  linarith [show (1-(projectiveRadiusTerm g x).re)*(1-(projectiveRadiusTerm g x).re) =
    1-2*(projectiveRadiusTerm g x).re+(projectiveRadiusTerm g x).re*(projectiveRadiusTerm g x).re by ring,
    show (0-(projectiveRadiusTerm g x).im)*(0-(projectiveRadiusTerm g x).im) =
      (projectiveRadiusTerm g x).im*(projectiveRadiusTerm g x).im by ring]

private theorem projectiveDenominatorSq_pos (g : ProjectiveGroup) (x : ℝ) :
    0 < projectiveDenominatorSq g x := by
  rw [projectiveDenominatorSq_eq]
  exact sq_pos_of_pos (norm_pos_iff.mpr (projectiveDenominator_ne_zero g _))

/-- The real lift of the logarithm of the projective derivative. -/
def projectiveLogDerivative (g : ProjectiveGroup) (x : ℝ) : ℝ :=
  Real.log (projectiveDerivative g (x : UnitCircle))

private theorem projectiveLogDerivative_eq (g : ProjectiveGroup) (x : ℝ) :
    projectiveLogDerivative g x = Real.log (1-‖g.1.val‖^2) - Real.log (projectiveDenominatorSq g x) := by
  have hg : 0 < 1-‖g.1.val‖^2 := by
    have h := mul_pos (sub_pos.mpr g.1.property) (show 0 < 1+‖g.1.val‖ by positivity)
    linarith [show (1-‖g.1.val‖)*(1+‖g.1.val‖)=1-‖g.1.val‖^2 by ring]
  rw [projectiveLogDerivative,projectiveDerivative,← projectiveDenominatorSq_eq,
    Real.log_div hg.ne' (projectiveDenominatorSq_pos _ _).ne']

private theorem projectiveDenominatorSq_hasDerivAt (g : ProjectiveGroup) (x : ℝ) :
    HasDerivAt (projectiveDenominatorSq g)
      (2*(2*Real.pi)*(projectiveRadiusTerm g x).im) x := by
  unfold projectiveDenominatorSq
  refine ((hasDerivAt_const x _).sub ((projectiveRadiusTerm_re_hasDerivAt g x).const_mul 2)).congr_deriv ?_
  ring

theorem projectiveLogDerivative_hasDerivAt (g : ProjectiveGroup) (x : ℝ) :
    HasDerivAt (projectiveLogDerivative g)
      (-2*(2*Real.pi)*(projectiveRadiusTerm g x).im / projectiveDenominatorSq g x) x := by
  rw [funext (projectiveLogDerivative_eq g)]
  refine ((hasDerivAt_const x _).sub
    ((projectiveDenominatorSq_hasDerivAt g x).log (projectiveDenominatorSq_pos g x).ne')).congr_deriv ?_
  ring

theorem projectiveLogDerivative_periodic (g : ProjectiveGroup) : Function.Periodic (projectiveLogDerivative g) 1 := by
  intro x
  unfold projectiveLogDerivative
  rw [AddCircle.coe_add,AddCircle.coe_period,add_zero]

theorem contDiff_projectiveLogDerivative (g : ProjectiveGroup) : ContDiff ℝ 1 (projectiveLogDerivative g) := by
  have hZ : Continuous (projectiveRadiusTerm g) := (fun x => (projectiveRadiusTerm_hasDerivAt g x).continuousAt)
    |> continuous_iff_continuousAt.mpr
  have hD : Continuous (projectiveDenominatorSq g) := (fun x => (projectiveDenominatorSq_hasDerivAt g x).continuousAt)
    |> continuous_iff_continuousAt.mpr
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (projectiveLogDerivative_hasDerivAt g x).differentiableAt,?_⟩
  rw [show deriv (projectiveLogDerivative g) = fun x =>
    -2*(2*Real.pi)*(projectiveRadiusTerm g x).im / projectiveDenominatorSq g x from
    funext fun x => (projectiveLogDerivative_hasDerivAt g x).deriv]
  exact ((Complex.continuous_im.comp hZ).const_mul _).div hD (fun x => (projectiveDenominatorSq_pos g x).ne')

set_option maxHeartbeats 800000 in
theorem projectiveLogDerivative_lipschitz (g : ProjectiveGroup) :
    ∃ L : NNReal, LipschitzWith L (projectiveLogDerivative g) := by
  let r := ‖g.1.val‖
  have hr : r < 1 := g.1.property
  let B := (2*(2*Real.pi)*r)/(1-r)^2
  have hB : 0 ≤ B := div_nonneg (by unfold r; positivity) (sq_nonneg _)
  refine ⟨B.toNNReal,lipschitzWith_of_nnNorm_deriv_le
    ((contDiff_projectiveLogDerivative g).differentiable one_ne_zero) fun x => ?_⟩
  apply NNReal.coe_le_coe.mp
  rw [coe_nnnorm,Real.coe_toNNReal _ hB,(projectiveLogDerivative_hasDerivAt g x).deriv,
    norm_div,Real.norm_of_nonneg (projectiveDenominatorSq_pos g x).le,norm_mul,norm_mul,
    norm_neg,Real.norm_of_nonneg (by positivity : 0 ≤ 2*Real.pi),
    Real.norm_of_nonneg (show (0 : ℝ) ≤ 2 from two_pos.le)]
  have hNum : ‖(projectiveRadiusTerm g x).im‖ ≤ r := by
    exact (Complex.abs_im_le_norm (projectiveRadiusTerm g x)).trans_eq (norm_projectiveRadiusTerm g x)
  have hDen : (1-r)^2 ≤ projectiveDenominatorSq g x := by
    rw [projectiveDenominatorSq_eq]
    have he : projectiveDenominator g (x : UnitCircle) = 1-projectiveRadiusTerm g x := by
      unfold projectiveDenominator projectiveRadiusTerm
      rw [addCircle_exp]
    rw [he]
    have h := norm_sub_norm_le (1 : ℂ) (projectiveRadiusTerm g x)
    rw [norm_one,norm_projectiveRadiusTerm] at h
    exact pow_le_pow_left₀ (sub_nonneg.mpr hr.le) h 2
  exact div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left hNum (by positivity)) (sq_pos_of_pos (sub_pos.mpr hr)) hDen

set_option maxHeartbeats 750000 in
/-- The Schwarzian of a projective circle lift is the negative change in the circle energy density. -/
theorem projectiveLogDerivative_cocycle (g : ProjectiveGroup) (x : ℝ) :
    deriv (deriv (projectiveLogDerivative g)) x - (deriv (projectiveLogDerivative g) x)^2/2 =
      2*Real.pi^2*(1-(projectiveDerivative g (x : UnitCircle))^2) := by
  let u := (projectiveRadiusTerm g x).re
  let v := (projectiveRadiusTerm g x).im
  let d := projectiveDenominatorSq g x
  let r := ‖g.1.val‖^2
  let k := 2*Real.pi
  have hD : 0 < d := projectiveDenominatorSq_pos g x
  have hD' : d = 1+r-2*u := rfl
  have hUV : u*u + v*v = r := by
    have h := Complex.normSq_eq_norm_sq (projectiveRadiusTerm g x)
    rw [Complex.normSq_apply,norm_projectiveRadiusTerm] at h
    exact h
  have hL : deriv (projectiveLogDerivative g) =
      fun y => -2*k*(projectiveRadiusTerm g y).im / projectiveDenominatorSq g y :=
    funext fun y => (projectiveLogDerivative_hasDerivAt g y).deriv
  have hL' : HasDerivAt (deriv (projectiveLogDerivative g))
      ((-2*k*(k*u)*d - (-2*k*v)*(2*k*v))/d^2) x := by
    rw [hL]
    exact (((projectiveRadiusTerm_im_hasDerivAt g x).const_mul (-2*k)).div
      (projectiveDenominatorSq_hasDerivAt g x) hD.ne')
  rw [hL'.deriv, congrFun hL x,projectiveDerivative,← projectiveDenominatorSq_eq]
  change (-2*k*(k*u)*d-(-2*k*v)*(2*k*v))/d^2-(-2*k*v/d)^2/2 =
    2*Real.pi^2*(1-((1-r)/d)^2)
  field_simp [hD.ne']
  rw [hD', ← hUV]
  unfold k
  ring

end KPZJT.Geometry
