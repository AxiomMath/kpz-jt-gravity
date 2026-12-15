import KPZJT.Proofs.CircleVelocity
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Real
namespace KPZJT.Geometry.PartitionMass

def level (r : ℝ) := (1+r^2)/(1-r^2)

theorem square_lt (r : HaarRadius) : r.val^2 < 1 := by
  simpa using pow_lt_pow_left₀ r.property.2 r.property.1 (by decide : 2 ≠ 0)

theorem level_pos (r : HaarRadius) : 0 < level r :=
  div_pos (by positivity) (sub_pos.mpr (square_lt r))

theorem inv_derivative (g : ProjectiveGroup) :
    (∫ x, (projectiveDerivative g x)⁻¹ ∂uniformRotation) = level ‖g.1.val‖ := by
  let a : UnitCircle := (1/2:ℝ)
  have ha : (a.toCircle : ℂ) = -1 := by
    unfold a
    rw [addCircle_exp,show 2*π*(1/2) = π by ring,Complex.exp_pi_mul_I]
  let F := fun x => (projectiveDerivative g x)⁻¹
  have hF : Continuous F := (continuous_projectiveDerivative g).inv₀ (fun x =>
    (projectiveDerivative_pos g x).ne')
  have hs (x : UnitCircle) : F (x+a) + F x = 2 * level ‖g.1.val‖ := by
    simp only [F,projectiveDerivative,projectiveDenominator,AddCircle.toCircle_add,Circle.coe_mul,
      ha,mul_neg_one,mul_neg,sub_neg_eq_add,inv_div,← add_div,parallelogram_law_with_norm ℝ,
      norm_mul,norm_star,Circle.norm_coe,mul_one,norm_one,level]
    ring
  have he := integral_add (μ := uniformRotation)
    (rot_int (hF.comp (continuous_id.add (continuous_const (y:=a))))) (rot_int hF)
  change (∫ x, F (x+a) + F x ∂uniformRotation) = (∫ x, F (x+a) ∂uniformRotation) +
    (∫ x, F x ∂uniformRotation) at he
  simp only [hs, integral_add_right_eq_self,integral_const,probReal_univ,one_smul] at he
  change (∫ x, F x ∂uniformRotation) = _
  linarith

theorem derivative_sq (g : ProjectiveGroup) :
    (∫ x, (projectiveDerivative g x)^2 ∂uniformRotation) = level ‖g.1.val‖ := by
  let f := fun x => (projectiveDerivative (projectiveInverse g) x)⁻¹
  have hf : Continuous f := (continuous_projectiveDerivative _).inv₀ (fun x =>
    (projectiveDerivative_pos _ _).ne')
  have hnorm : ‖(projectiveInverse g).1.val‖ = ‖g.1.val‖ := by
    change ‖-((g.2.toCircle : ℂ)*g.1.val)‖ = _
    rw [norm_neg,norm_mul,Circle.norm_coe,one_mul]
  have he : (∫ x, f x ∂uniformRotation) = level ‖g.1.val‖ :=
    (inv_derivative _).trans (congrArg level hnorm)
  have hc := (continuous_projectiveDerivative g).comp (AddCircle.continuous_mk' 1)
  rw [← he,rotation_eq,← AddCircle.intervalIntegral_preimage 1 0,zero_add,
    ← AddCircle.intervalIntegral_preimage 1 (projectiveLift g 0),← projectiveLift_period,
    ← intervalIntegral.integral_comp_mul_deriv (g := fun x : ℝ => f (x : UnitCircle))
      (fun x _ => projectiveLift_hasDerivAt g x) hc.continuousOn
      (hf.comp (AddCircle.continuous_mk' _)),zero_add]
  apply intervalIntegral.integral_congr
  intro x _
  have h := projectiveDerivative_product (projectiveInverse g) g (x:UnitCircle)
  rw [(projectiveProduct_inverse _).1,projectiveDerivative_identity] at h
  have h' := eq_inv_of_mul_eq_one_left h.symm
  simp only [Function.comp_apply,f,projectiveLift_coe,h',inv_inv,sq]

def kernel (r : HaarRadius) (y x : UnitCircle) :=
  (projectiveDerivative (polarDisk (r,y),0) x)^2 / level r

theorem kernel_nonneg (r : HaarRadius) (x y : UnitCircle) : 0 ≤ kernel r y x :=
  div_nonneg (sq_nonneg _) (level_pos r).le

theorem kernel_mass (r : HaarRadius) (y : UnitCircle) :
    (∫ x, kernel r y x ∂uniformRotation) = 1 := by
  unfold kernel
  rw [integral_div,derivative_sq]
  have h : ‖(polarDisk (r,y)).val‖ = r.val := congrArg Subtype.val (polarDisk_radius (r,y))
  simp only [h,div_self (level_pos r).ne']

theorem kernel_symm (r : HaarRadius) (x y : UnitCircle) : kernel r y x = kernel r x y := by
  have hn (w) : ‖(polarDisk (r,w)).val‖ = r.val := congrArg Subtype.val (polarDisk_radius (r,w))
  unfold kernel projectiveDerivative
  simp only [hn]
  have hd : star (projectiveDenominator (polarDisk (r,y),0) x) =
      projectiveDenominator (polarDisk (r,x),0) y := by
    simp only [projectiveDenominator,polarDisk,star_sub,star_one,star_mul,star_star]
    simp only [Complex.star_def,Complex.conj_ofReal]
    ring
  rw [← hd,norm_star]

end KPZJT.Geometry.PartitionMass
