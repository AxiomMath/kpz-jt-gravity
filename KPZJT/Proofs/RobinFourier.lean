import KPZJT.Proofs.RobinGaussian
noncomputable section
open MeasureTheory
open scoped Topology
namespace KPZJT.Robin
open Real (pi)

def freq (L : ℝ) := pi^2/(2*L^2)
def decay (L t : ℝ) (n : ℕ) := Real.exp (-(freq L*t*(n:ℝ)^2))
def wave (L t z : ℝ) (n : ℤ) := tail (freq L*t) n * Real.cos (n*pi*z)
def mode (n : ℕ) (x : U) := if n = 0 then (1:ℝ) else Real.sqrt 2 * Real.cos (n*pi*x)

theorem freq_pos {L : ℝ} (hL : 0 < L) : 0 < freq L := by unfold freq; positivity

theorem wave_norm (L t z : ℝ) (n : ℤ) : ‖wave L t z n‖ ≤ tail (freq L*t) n := by
  rw [wave,norm_mul,Real.norm_of_nonneg (show 0 ≤ tail (freq L*t) n from (Real.exp_pos _).le),
    Real.norm_eq_abs]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

variable {L t : ℝ}

theorem wave_sum (hL : 0 < L) (ht : 0 < t) (z : ℝ) : Summable (wave L t z) :=
  (summable_tail (mul_pos (freq_pos hL) ht)).of_norm_bounded (wave_norm L t z)

theorem decay_sum (hL : 0 < L) (ht : 0 < t) : Summable (decay L t) :=
  summable_tailNat (mul_pos (freq_pos hL) ht)

theorem dual_gaussian (hL : 0 < L) (ht : 0 < t) (z : ℝ) :
    (∑' k : ℤ, image L t z k) = (1/2:ℝ) * ∑' n, wave L t z n := by
  let a := pi*t/(2*L^2)
  have ha : 0 < a := by unfold a; positivity
  let A (n : ℤ) : ℂ := -pi * (a : ℂ) * n^2 + 2*pi*(-Complex.I * (z : ℂ)/2)*n
  have hA (n : ℤ) : (A n).re = -(freq L*t*(n:ℝ)^2) ∧ (A n).im = -(n*pi*z) := by
    unfold A
    rw [show -pi * (a : ℂ) * (n : ℂ)^2 + 2*pi*(-Complex.I * (z : ℂ)/2)*n =
      ((-(pi*a*(n:ℝ)^2) : ℝ) : ℂ) + ((-(n*pi*z) : ℝ) : ℂ) * Complex.I by push_cast;ring]
    simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.mul_I_re,Complex.mul_I_im,neg_zero,zero_add,add_zero,and_true]
    unfold a freq
    ring
  have hs : Summable (fun n => Complex.exp (A n)) := by
    refine (summable_tail (mul_pos (freq_pos hL) ht)).of_norm_bounded fun n => ?_
    rw [Complex.norm_exp,(hA n).1]
    exact le_rfl
  have hB (n : ℤ) : -pi / (a : ℂ) * (n + Complex.I * (-Complex.I * (z : ℂ)/2))^2 =
      ((-(scale L t * (z + 2*n)^2) : ℝ) : ℂ) := by
    have hi : Complex.I * (-Complex.I * (z : ℂ)/2) = z/2 := by
      rw [← mul_div_assoc,← mul_assoc,mul_neg,Complex.I_mul_I];ring
    rw [hi]
    unfold scale a
    push_cast
    have hp : (pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hl : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    field_simp
    ring
  have hq : (∑' n, Complex.exp (A n)) =
      ((1/Real.sqrt a * ∑' n : ℤ, Real.exp (-(scale L t * (z + 2*n)^2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul,Complex.ofReal_div,Real.sqrt_eq_rpow,Complex.ofReal_cpow ha.le,
      Complex.ofReal_one,show (((1/2 : ℝ)) : ℂ) = 1/2 by norm_num]
    unfold A
    rw [Complex.tsum_exp_neg_quadratic (a := (a:ℂ)) (by exact ha) (-Complex.I * (z:ℂ)/2)]
    simp_rw [hB,← Complex.ofReal_exp,← Complex.ofReal_tsum]
  have hr := congrArg Complex.re hq
  rw [Complex.re_tsum hs,Complex.ofReal_re] at hr
  simp only [Complex.exp_re,(hA _).1,(hA _).2,Real.cos_neg] at hr
  have hcoef : prefactor L t = 1/2 * (1/Real.sqrt a) := by
    have he : a = (2*pi*t)/(2*L)^2 := by unfold a; ring
    rw [he,Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity),prefactor,div_div_eq_mul_div,one_mul]
    ring
  simp only [image,gauss_eq,tsum_mul_left,hcoef,wave,tail]
  rw [hr]
  ring

theorem wave_total (hL : 0 < L) (ht : 0 < t) (z : ℝ) :
    (∑' n, wave L t z n) = 1 + 2 * ∑' n : ℕ, wave L t z ↑(n+1) := by
  have h := wave_sum hL ht z
  have hn : Summable (fun n : ℕ => wave L t z n) := h.comp_injective Nat.cast_injective
  have hs := (summable_nat_add_iff 1).mpr hn
  have he (n : ℕ) : wave L t z (-(↑n + 1)) = wave L t z ↑(n+1) := by
    rw [← Nat.cast_one (R := ℤ),← Nat.cast_add]
    simp only [wave,tail,Int.cast_neg,neg_sq,neg_mul,Real.cos_neg]
  rw [← tsum_nat_add_neg_add_one h]
  simp_rw [he]
  rw [hn.tsum_add hs,hn.tsum_eq_zero_add]
  rw [show wave L t z ↑(0:ℕ) = 1 by simp [wave,tail]]
  ring

theorem mode_bound (n : ℕ) (x : U) : ‖mode n x‖ ≤ 2 := by
  rw [mode]
  split
  · norm_num
  rw [norm_mul,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)).trans
    (Real.sqrt_le_iff.mpr (by norm_num))

theorem decay_modes (hL : 0 < L) (ht : 0 < t) (x y : U) :
    Summable (fun n => decay L t n * mode n x * mode n y) := by
  refine ((decay_sum hL ht).mul_right (2*2)).of_norm_bounded fun n => ?_
  rw [mul_assoc,norm_mul,norm_mul,Real.norm_of_nonneg (show 0 ≤ decay L t n from (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (mode_bound ..) (mode_bound ..) (norm_nonneg _)
    (by norm_num)) (Real.exp_pos _).le

theorem N_fourier (hL : 0 < L) (ht : 0 < t) (x y : U) :
    N L t x y = ∑' n, decay L t n * mode n x * mode n y := by
  rw [N_eq hL ht,dual_gaussian hL ht,dual_gaussian hL ht,wave_total hL ht,wave_total hL ht,
    (decay_modes hL ht x y).tsum_eq_zero_add]
  have h0 : decay L t 0 * mode 0 x * mode 0 y = 1 := by simp [decay,mode]
  have h (z : ℝ) : Summable (fun n : ℕ => wave L t z ↑(n+1)) :=
    (summable_nat_add_iff 1).mpr ((wave_sum hL ht z).comp_injective Nat.cast_injective)
  rw [h0,show ∀ a b : ℝ, 1/2 * (1+2*a) + 1/2 * (1+2*b) = 1 + (a+b) by intros;ring,
    ← (h (x-y)).tsum_add (h (x+y))]
  congr 1
  refine tsum_congr fun n => ?_
  simp only [wave,tail,Int.cast_natCast,decay,mode,Nat.succ_ne_zero,ite_false,mul_sub,mul_add,
    Real.cos_add,Real.cos_sub]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

end KPZJT.Robin
