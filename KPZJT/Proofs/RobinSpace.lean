import KPZJT.Proofs.RobinSemigroup
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KPZJT.Robin

variable {L t T : ℝ}

theorem mode_diff (n : ℕ) (x y : U) :
    ‖mode n x - mode n y‖ ≤ 2 * Real.sqrt Real.pi * Real.sqrt n * Real.sqrt (dist x y) := by
  by_cases h : n = 0
  · simp [h,mode]
  let a := n*Real.pi*(x:ℝ)
  let b := n*Real.pi*(y:ℝ)
  have h1 : |Real.cos a - Real.cos b| ≤ 2 := by
    linarith [abs_sub (Real.cos a) (Real.cos b),Real.abs_cos_le_one a,Real.abs_cos_le_one b]
  have h2 : |Real.cos a - Real.cos b| ≤ n*Real.pi*dist x y := by
    apply (Real.abs_cos_sub_cos_le a b).trans_eq
    rw [Subtype.dist_eq,Real.dist_eq,← abs_of_nonneg (show 0 ≤ n*Real.pi by positivity),
      ← abs_mul]
    unfold a b
    rw [mul_sub]
  rw [mode,mode,ite_eq_right h,ite_eq_right h,← mul_sub,norm_mul,Real.norm_of_nonneg (by positivity),
    Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (by positivity)
  simp only [mul_pow,Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2), Real.sq_sqrt Real.pi_pos.le,
    Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt dist_nonneg]
  have hh := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
  change 2 * |Real.cos a - Real.cos b|^2 ≤ _ 
  nlinarith

theorem decay_half (hL : 0 < L) (ht : 0 < t) (n : ℕ) :
    decay L t n * Real.sqrt n ≤ root4 (2/freq L) / root4 t * decay L (t/2) n := by
  have hf := freq_pos hL
  have h1 := root4_pos ht
  have he : Real.sqrt n * root4 t ≤ root4 (2/freq L) * Real.exp (freq L * (t/2) * (n:ℝ)^2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (root4_exp (by positivity))
      (root4_pos (by positivity : 0 < 2/freq L)).le)
    rw [← root4_mul (by positivity),show 2/freq L * (freq L * (t/2) * (n:ℝ)^2) =
      (n:ℝ)^2*t by field_simp, root4_mul (by positivity),
      show root4 ((n:ℝ)^2) = Real.sqrt n by rw [root4,Real.sqrt_sq (by positivity)]]
  have h := mul_le_mul_of_nonneg_left he (decay_pos L t n).le
  rw [← mul_assoc, mul_left_comm (decay L t n) (root4 _),decay,← Real.exp_add,
    show -(freq L*t*(n:ℝ)^2)+freq L*(t/2)*(n:ℝ)^2 = -(freq L*(t/2)*(n:ℝ)^2) by ring] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ h1]
  exact h

theorem decay_total (hL : 0 < L) (ht : 0 < t) (htT : t ≤ T) :
    (∑' n, decay L t n) ≤ comparison L T * coeffG L / Real.sqrt t := by
  have he (n : ℕ) : decay L t n ≤ decay L t n * mode n 0 * mode n 0 := by
    have := decay_pos L t n
    by_cases hn : n = 0
    · simp [hn,mode]
    simp only [mode,ite_eq_right hn,show ((0:U):ℝ) = 0 from rfl,mul_zero,Real.cos_zero,mul_one,
      mul_assoc,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  refine ((decay_sum hL ht).tsum_le_tsum he (decay_modes hL ht 0 0)).trans ?_
  rw [← N_fourier hL ht,mul_div_assoc]
  exact (N_compare hL ht htT _ _).2.trans
    (mul_le_mul_of_nonneg_left (gauss_bound hL ht _) (comparison_pos hL (ht.trans_le htT)).le)

def Spatial (T : ℝ) (F : Heat) := ∃ A : ℝ, 0 < A ∧ ∀ t, 0 < t → t ≤ T → ∀ x y z,
  ‖F t x z - F t y z‖ ≤ A * Real.sqrt (dist x y) / (Real.sqrt t * root4 t)

theorem N_spatial (hL : 0 < L) (hT : 0 < T) : Spatial T (N L) := by
  let A := 4 * Real.sqrt Real.pi * root4 (2/freq L)
  have hA : 0 < A := by
    have := root4_pos (div_pos (show (0:ℝ) < 2 by norm_num) (freq_pos hL))
    unfold A
    positivity
  have hB := comparison_pos hL hT
  have hC := coeffG_pos hL
  refine ⟨A * comparison L T * coeffG L * Real.sqrt 2,by positivity,fun t ht htT x y z => ?_⟩
  let D := A * Real.sqrt (dist x y) / root4 t
  have hD : 0 ≤ D := div_nonneg (by positivity) (root4_pos ht).le
  have hf (n : ℕ) : ‖decay L t n * mode n x * mode n z - decay L t n * mode n y * mode n z‖ ≤
      D * decay L (t/2) n := by
    rw [← sub_mul,← mul_sub,norm_mul,norm_mul,Real.norm_of_nonneg (decay_pos ..).le]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (mode_diff n x y) (decay_pos ..).le)
      (mode_bound ..) (norm_nonneg _) (by have := decay_pos L t n;positivity)).trans ?_
    unfold D A
    convert mul_le_mul_of_nonneg_right (decay_half hL ht n)
      (show 0 ≤ 4 * Real.sqrt Real.pi * Real.sqrt (dist x y) by positivity) using 1 <;> ring
  rw [N_fourier hL ht,N_fourier hL ht,← (decay_modes hL ht x z).tsum_sub (decay_modes hL ht y z)]
  have hs := ((decay_modes hL ht x z).sub (decay_modes hL ht y z)).norm
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hf
    ((decay_sum hL (half_pos ht)).mul_left D)).trans ?_)
  rw [tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left (decay_total hL (half_pos ht) (by linarith : t/2 ≤ T)) hD).trans_eq
  rw [Real.sqrt_div ht.le]
  unfold D
  have := root4_pos ht
  field_simp
  <;> ring

end KPZJT.Robin
