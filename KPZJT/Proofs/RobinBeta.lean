import KPZJT.Proofs.RobinNeumann
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KPZJT.Robin

abbrev dR : Measure ℝ := volume.restrict (Ioo 0 1)

theorem aeR : ∀ᵐ r ∂dR, r ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo

theorem int_beta {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    Integrable (fun r : ℝ => r^a * (1-r)^b) dR := by
  have hi := Complex.betaIntegral_convergent (u := a+1) (v := b+1)
    (by simp; linarith) (by simp; linarith)
  replace hi := ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hi).norm
  apply hi.congr
  filter_upwards [aeR] with r hr
  simp only [add_sub_cancel_right,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_cpow_eq_rpow_re_of_pos hr.1,Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hr.2),
    Complex.ofReal_re]

def root4 (x : ℝ) := Real.sqrt (Real.sqrt x)

def beta (r : ℝ) := 1 / (Real.sqrt r * Real.sqrt (1-r))

def major (r : ℝ) := beta r / root4 (1-r)

theorem beta_pos {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) : 0 < beta r :=
  one_div_pos.mpr (mul_pos (Real.sqrt_pos.mpr hr.1) (Real.sqrt_pos.mpr (sub_pos.mpr hr.2)))

theorem root4_pos {t : ℝ} (ht : 0 < t) : 0 < root4 t :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ht)

theorem beta_int : Integrable beta dR := by
  apply (int_beta (by norm_num : (-1:ℝ) < -(1/2)) (by norm_num : (-1:ℝ) < -(1/2))).congr
  filter_upwards [aeR] with r hr
  rw [Real.rpow_neg hr.1.le, Real.rpow_neg (sub_nonneg.mpr hr.2.le),
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,beta,one_div,mul_inv]

theorem major_int : Integrable major dR := by
  apply (int_beta (by norm_num : (-1:ℝ) < -(1/2))
    (by norm_num : (-1:ℝ) < -(1/2+1/2*(1/2)))).congr
  filter_upwards [aeR] with r hr
  have hs := sub_pos.mpr hr.2
  rw [Real.rpow_neg hr.1.le,Real.rpow_neg hs.le,Real.rpow_add hs,Real.rpow_mul hs.le,
    ← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,major,beta,root4]
  simp only [div_eq_mul_inv,mul_inv,one_mul,mul_assoc]

theorem root4_exp {x : ℝ} (hx : 0 ≤ x) : root4 x ≤ Real.exp x := by
  have h : Real.sqrt x ≤ x + 1 := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  exact le_trans (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩ : root4 x ≤ x+1)
    (Real.add_one_le_exp _)

theorem root4_mul {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    root4 (x*y) = root4 x * root4 y := by
  rw [root4,Real.sqrt_mul hx,Real.sqrt_mul (Real.sqrt_nonneg _)]
  rfl

theorem weighted_beta {r t T b : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (ht : 0 < t)
    (htT : t ≤ T) (hb : 0 < b) :
    Real.sqrt t * beta r * Real.exp (b^4*(t*r)) ≤
      root4 T / b * Real.exp (b^4*t) * major r := by
  have hs := sub_pos.mpr hr.2
  have h1 : root4 (b^4) = b := by
    rw [root4,show b^4 = (b^2)^2 by ring,Real.sqrt_sq (by positivity),Real.sqrt_sq hb.le]
  have h2 := root4_exp (show 0 ≤ b^4*t*(1-r) by positivity)
  rw [root4_mul (by positivity),root4_mul (by positivity),h1] at h2
  have h3 : root4 t ≤ root4 T := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt htT)
  have hp := beta_pos hr
  have h4 := root4_pos hs
  have h5 := root4_pos ht
  rw [show Real.exp (b^4*t) = Real.exp (b^4*t*(1-r)) * Real.exp (b^4*(t*r)) by
    rw [← Real.exp_add]; ring_nf, major,show Real.sqrt t = root4 t * root4 t from
    (Real.mul_self_sqrt (Real.sqrt_nonneg _)).symm]
  convert mul_le_mul_of_nonneg_right (mul_le_mul h3 h2 (by positivity)
    (root4_pos (ht.trans_le htT)).le) (show 0 ≤ Real.exp (b^4*(t*r))*beta r/(b*root4 (1-r)) by
    positivity) using 1 <;> field_simp

end KPZJT.Robin
