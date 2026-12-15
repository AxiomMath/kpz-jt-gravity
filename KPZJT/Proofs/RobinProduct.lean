import KPZJT.Proofs.RobinConvolution
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KPZJT.Robin

variable {L t T r : ℝ}

theorem scale_quad (hL : 0 < L) (ht : 0 < t) (hr : r ∈ Ioo (0:ℝ) 1) (x y : ℝ) :
    scale L t * (x+y)^2 ≤ scale L (t-t*r) * x^2 + scale L (t*r) * y^2 := by
  have h1 := sub_frac ht hr
  have h2 := mul_pos ht hr.1
  unfold scale
  rw [show t-t*r = t*(1-r) by ring]
  have h3 := sub_pos.mpr hr.2
  have h4 := hr.1
  field_simp
  nlinarith [sq_nonneg (r*x - (1-r)*y)]

theorem product_bound (hL : 0 < L) (ht : 0 < t) (hr : r ∈ Ioo (0:ℝ) 1) (x i y : U) :
    t * (gauss L (t-t*r) (x-i) * gauss L (t*r) (i-y)) ≤
    coeffG L * gauss L t (x-y) * (Real.sqrt t * beta r) := by
  have h1 := sub_frac ht hr
  have h2 := mul_pos ht hr.1
  have h3 := coeffG_pos hL
  have h4 := beta_pos hr
  have he := scale_quad hL ht hr ((x:ℝ)-i) ((i:ℝ)-y)
  rw [sub_add_sub_cancel] at he
  rw [gauss_eq,gauss_eq,gauss_eq,pref_eq,pref_eq,pref_eq,mul_mul_mul_comm,
    ← mul_assoc,frac_prod ht hr,← Real.exp_add]
  convert mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (show -(scale L (t-t*r) * ((x:ℝ)-i)^2) + -(scale L (t*r) * ((i:ℝ)-y)^2) ≤
    -(scale L t * ((x:ℝ)-y)^2) by linarith)) (show 0 ≤ coeffG L * coeffG L * beta r by positivity)
    using 1
  field_simp

end KPZJT.Robin
