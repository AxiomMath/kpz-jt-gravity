import KPZJT.Proofs.GeometryCircleCoordinateFlow
import KPZJT.Proofs.GeometryCircleWeakBalance

noncomputable section

open Set Filter MeasureTheory
open scoped Topology NNReal

namespace KPZJT.Geometry

private theorem dilationRadius_product (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    ((d-1)/(d+1)+(c-1)/(c+1))/(1+(c-1)/(c+1)*((d-1)/(d+1))) =
      (c*d-1)/(c*d+1) := by
  have h1 : c+1 ≠ 0 := by positivity
  have h2 : d+1 ≠ 0 := by positivity
  have h3 : c*d+1 ≠ 0 := by positivity
  have h4 : 1+(c-1)/(c+1)*((d-1)/(d+1)) = 2*(c*d+1)/((c+1)*(d+1)) := by
    field_simp
    ring
  rw [h4]
  field_simp
  ring

theorem circleDilation_add (s t : ℝ) :
    circleDilation (s+t) = projectiveProduct (circleDilation s) (circleDilation t) := by
  let c := Real.exp s
  let d := Real.exp t
  let r := (c-1)/(c+1)
  let w := (d-1)/(d+1)
  have h1 : 1+r*w ≠ 0 := by
    have hr : |r| < 1 := by
      have h := (circleDilation s).1.property
      change ‖(r : ℂ)‖ < 1 at h
      simpa only [Complex.norm_real, Real.norm_eq_abs] using h
    have hw : |w| < 1 := by
      have h := (circleDilation t).1.property
      change ‖(w : ℂ)‖ < 1 at h
      simpa only [Complex.norm_real, Real.norm_eq_abs] using h
    have h := mul_lt_mul'' hr hw (abs_nonneg _) (abs_nonneg _)
    rw [← abs_mul,one_mul,abs_lt] at h
    linarith [h.1]
  have hZ : (1 : ℂ) + (r : ℂ)*(w : ℂ) ≠ 0 := by exact_mod_cast h1
  apply Prod.ext
  · apply Subtype.ext
    change ((↑((Real.exp (s+t)-1)/(Real.exp (s+t)+1)) : ℂ)) =
      ((0 : UnitCircle).toCircle.val*(w : ℂ)+(r : ℂ))/
        ((0 : UnitCircle).toCircle.val+(r : ℂ)*star (w : ℂ))
    rw [Real.exp_add,show Real.exp s = c from rfl, show Real.exp t = d from rfl]
    rw [show star (w : ℂ) = (w : ℂ) from Complex.conj_ofReal w]
    have h := congrArg Complex.ofReal (dilationRadius_product c d (Real.exp_pos s) (Real.exp_pos t)).symm
    simpa only [AddCircle.toCircle_zero, Circle.coe_one,
      one_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one, r, w] using h
  · change (0 : UnitCircle) =
      ((Complex.arg ((0 : UnitCircle).toCircle.val *
        ((0 : UnitCircle).toCircle.val+(r : ℂ)*star (w : ℂ)) /
        (1+star (r : ℂ)*(0 : UnitCircle).toCircle.val*(w : ℂ))) / (2*Real.pi) : ℝ) : UnitCircle)
    simp [Complex.conj_ofReal, hZ, div_self]

private theorem circleDilation_lift_zero (s : ℝ) : projectiveLift (circleDilation s) 0 = 0 := by
  let r := (Real.exp s-1)/(Real.exp s+1)
  rw [projectiveLift, projectiveAngleShift]
  have h : projectiveDenominator (circleDilation s) ((0 : ℝ) : UnitCircle) = 1 - (r : ℂ) := by
    change 1 - star (r : ℂ) * (AddCircle.toCircle ((0 : ℝ) : UnitCircle) : ℂ) = _
    rw [show star (r : ℂ) = (r : ℂ) from Complex.conj_ofReal r]
    simp
  have h0 : (circleDilation s).2 = 0 := rfl
  rw [h,h0]
  simp

set_option maxHeartbeats 600000 in
theorem circleDilation_lift_add (s t x : ℝ) :
    projectiveLift (circleDilation (s+t)) x =
      projectiveLift (circleDilation s) (projectiveLift (circleDilation t) x) := by
  let f (x : ℝ) := projectiveLift (circleDilation (s+t)) x -
      projectiveLift (circleDilation s) (projectiveLift (circleDilation t) x)
  have hD (x : ℝ) : HasDerivAt f 0 x := by
    have h1 := projectiveLift_hasDerivAt (circleDilation (s+t)) x
    have h2 := (projectiveLift_hasDerivAt (circleDilation s) (projectiveLift (circleDilation t) x)).comp x
      (projectiveLift_hasDerivAt (circleDilation t) x)
    rw [circleDilation_add,projectiveDerivative_product,← projectiveLift_coe] at h1
    simpa only [f, circleDilation_add, sub_self, Function.comp_def] using h1.fun_sub h2
  have hConst := is_const_of_deriv_eq_zero (fun x => (hD x).differentiableAt) (fun x => (hD x).deriv) 0 x
  have h0 : f 0 = 0 := by simp [f,circleDilation_lift_zero]
  apply sub_eq_zero.mp
  change f x = 0
  rw [← hConst, h0]

theorem circleCoordinateFlow_add (s t : ℝ) (p : ℝ × Profile) :
    circleCoordinateFlow (circleDilation (s+t)) p =
      circleCoordinateFlow (circleDilation s) (circleCoordinateFlow (circleDilation t) p) := by
  have hLog (x : ℝ) : projectiveLogDerivative (circleDilation (s+t)) x =
      projectiveLogDerivative (circleDilation s) (projectiveLift (circleDilation t) x) +
        projectiveLogDerivative (circleDilation t) x := by
    unfold projectiveLogDerivative
    rw [circleDilation_add,projectiveDerivative_product,← projectiveLift_coe,
      Real.log_mul (projectiveDerivative_pos _ _).ne' (projectiveDerivative_pos _ _).ne']
  apply Prod.ext (circleDilation_lift_add s t p.1)
  ext x
  let q := circleCoordinateFlow (circleDilation t) p
  have h := congrArg (fun f : Profile => f x) (circleCoordinateFlow_clock_data (circleDilation t) p).1
  change q.1 + clockPrimitiveProfile q.2 x =
    projectiveLift (circleDilation t) (p.1+clockPrimitiveProfile p.2 x) at h
  rw [circleCoordinateFlow_apply,circleCoordinateFlow_apply,h,
    circleCoordinateFlow_apply,hLog,hLog]
  change _ = _ + _ - projectiveLogDerivative (circleDilation s) (projectiveLift (circleDilation t) p.1)
  ring

theorem circleCoordinateFlow_dilation_fderiv_field (s : ℝ) (p : ℝ × Profile) :
    fderiv ℝ (circleCoordinateFlow (circleDilation s)) p (dilationField p) =
      dilationField (circleCoordinateFlow (circleDilation s) p) := by
  let H (t : ℝ) := circleCoordinateFlow (circleDilation t)
  have h0 : H 0 p = p := circleCoordinateFlow_dilation_zero p
  have hA : HasDerivAt (fun t => H t p) (dilationField p) 0 := by
    have h : HasDerivAt (fun t => H t p) (dilationField (H 0 p)) 0 :=
      circleCoordinateFlow_dilation_hasDerivAt 0 p
    simpa only [h0] using h
  have hB : HasDerivAt (fun t => H s (H t p)) (fderiv ℝ (H s) p (dilationField p)) 0 := by
    have hf : HasFDerivAt (H s) (fderiv ℝ (H s) p) (H 0 p) := by
      rw [h0]
      exact ((contDiff_circleCoordinateFlow (circleDilation s)).differentiable one_ne_zero p).hasFDerivAt
    simpa only [Function.comp_def] using hf.comp_hasDerivAt 0 hA
  have hC : HasDerivAt (fun t : ℝ => H (s+t) p) (dilationField (H s p)) 0 := by
    have h : HasDerivAt (fun t => H t p) (dilationField (H s p)) s :=
      circleCoordinateFlow_dilation_hasDerivAt s p
    have h' : HasDerivAt (fun t => H t p) (dilationField (H s p)) (s+0) := by
      simpa only [add_zero] using h
    simpa only [Function.comp_def, one_smul, id_eq] using
      h'.scomp 0 ((hasDerivAt_id' (0 : ℝ)).const_add s)
  have hEq : (fun t => H (s+t) p) = (fun t => H s (H t p)) :=
    funext (fun t => circleCoordinateFlow_add s t p)
  rw [hEq] at hC
  exact hB.unique hC

theorem circleCoordinateFlow_dilation_lipschitz (s : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (circleCoordinateFlow (circleDilation s)) := by
  let g := circleDilation s
  obtain ⟨L,hL⟩ := projectiveLogDerivative_lipschitz g
  let K := (Real.exp ‖s‖ + 1 + 4*(L : ℝ)).toNNReal
  have hK : (K : ℝ) = Real.exp ‖s‖ + 1 + 4*(L : ℝ) := Real.coe_toNNReal _ (by positivity)
  have hP : LipschitzWith 2 clockPrimitiveProfile := by
    apply lipschitzWith_of_nnNorm_fderiv_le (contDiff_clockPrimitiveProfile.differentiable one_ne_zero)
    intro η
    apply NNReal.coe_le_coe.mp
    rw [coe_nnNorm]
    exact ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      (norm_fderiv_clockPrimitiveProfile_apply_le η)
  have hLift : LipschitzWith (Real.exp ‖s‖).toNNReal (projectiveLift g) := by
    apply lipschitzWith_of_nnNorm_deriv_le (fun x => (projectiveLift_hasDerivAt g x).differentiableAt)
    intro x
    apply NNReal.coe_le_coe.mp
    rw [coe_nnNorm,Real.coe_toNNReal _ (Real.exp_pos _).le,(projectiveLift_hasDerivAt g x).deriv,
      Real.norm_of_nonneg (projectiveDerivative_pos g _).le]
    exact (dilation_derivative_bounds s x).2
  refine ⟨K,LipschitzWith.of_dist_le_mul fun p q => ?_⟩
  have h1 := (norm_prod_le_iff.mp (le_refl ‖p-q‖)).1
  have h2 := (norm_prod_le_iff.mp (le_refl ‖p-q‖)).2
  change ‖p.1-q.1‖ ≤ ‖p-q‖ at h1
  change ‖p.2-q.2‖ ≤ ‖p-q‖ at h2
  rw [dist_eq_norm,dist_eq_norm,norm_prod_le_iff,hK]
  constructor
  · change ‖projectiveLift g p.1-projectiveLift g q.1‖ ≤ _
    have h := hLift.dist_le_mul p.1 q.1
    rw [dist_eq_norm,dist_eq_norm,Real.coe_toNNReal _ (Real.exp_pos _).le] at h
    exact h.trans ((mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right (by linarith [L.coe_nonneg] :
        Real.exp ‖s‖ ≤ Real.exp ‖s‖+1+4*(L : ℝ)) (norm_nonneg _)))
  · apply (ContinuousMap.norm_le _ (by positivity)).2
    intro x
    change ‖(circleCoordinateFlow g p).2 x-(circleCoordinateFlow g q).2 x‖ ≤ _
    simp_rw [circleCoordinateFlow_apply]
    have hP' := hP.dist_le_mul p.2 q.2
    rw [dist_eq_norm,dist_eq_norm] at hP'
    rw [NNReal.coe_ofNat] at hP'
    have hPx := (((clockPrimitiveProfile p.2)-(clockPrimitiveProfile q.2)).norm_coe_le_norm x).trans hP'
    have hL₁ := hL.dist_le_mul (p.1+clockPrimitiveProfile p.2 x) (q.1+clockPrimitiveProfile q.2 x)
    have hL₂ := hL.dist_le_mul p.1 q.1
    rw [dist_eq_norm,dist_eq_norm] at hL₁ hL₂
    have hpq := (p.2-q.2).norm_coe_le_norm x
    change ‖p.2 x-q.2 x‖ ≤ ‖p.2-q.2‖ at hpq
    change ‖clockPrimitiveProfile p.2 x-clockPrimitiveProfile q.2 x‖ ≤ _ at hPx
    have hNear : ‖(p.1+clockPrimitiveProfile p.2 x)-(q.1+clockPrimitiveProfile q.2 x)‖ ≤ 3*‖p-q‖ := by
      rw [show (p.1+clockPrimitiveProfile p.2 x)-(q.1+clockPrimitiveProfile q.2 x) =
        (p.1-q.1)+(clockPrimitiveProfile p.2 x-clockPrimitiveProfile q.2 x) by ring]
      exact (norm_add_le _ _).trans (by linarith)
    rw [show p.2 x + projectiveLogDerivative g (p.1+clockPrimitiveProfile p.2 x) -
        projectiveLogDerivative g p.1 -
      (q.2 x + projectiveLogDerivative g (q.1+clockPrimitiveProfile q.2 x) -
        projectiveLogDerivative g q.1) =
      (p.2 x-q.2 x + (projectiveLogDerivative g (p.1+clockPrimitiveProfile p.2 x) -
        projectiveLogDerivative g (q.1+clockPrimitiveProfile q.2 x))) -
        (projectiveLogDerivative g p.1-projectiveLogDerivative g q.1) by ring]
    exact (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hNear L.coe_nonneg,
        mul_le_mul_of_nonneg_left h1 L.coe_nonneg,
        mul_nonneg (Real.exp_pos ‖s‖).le (norm_nonneg (p-q))]))

end KPZJT.Geometry
