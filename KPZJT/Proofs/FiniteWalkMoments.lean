import KPZJT.Proofs.FiniteWalkTail
import KPZJT.Proofs.FiniteWalkWeights

open Set Filter MeasureTheory

namespace KPZJT

theorem discreteHeight_real_eq_spinSum {N : ℕ} (τ : Configuration N) {k : ℕ} (hk : k ≤ N) :
    (discreteHeight τ k:ℝ) = spinSum τ k := signed_sum_real τ hk

theorem norm_interpolatedHeight_le {L : ℝ} {N : ℕ} (τ : Configuration N) :
    ‖interpolatedHeight L τ‖ ≤ (epsilonN L N/2) * (spinMaximum τ + 1) := by
  have hε : 0 ≤ epsilonN L N/2 := by unfold epsilonN; positivity
  apply (ContinuousMap.norm_le _ (mul_nonneg hε (by positivity [spinMaximum_nonneg τ]))).mpr
  intro t
  let k := ⌊(N:ℝ)*(t:ℝ)⌋₊
  have hk : k ≤ N := by
    have hle := (Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) t.2.1)).trans
      (mul_le_of_le_one_right (Nat.cast_nonneg N) t.2.2)
    exact_mod_cast hle
  change |interpolatedHeight L τ t| ≤ _
  have h := abs_interpolatedHeight_sub_floor (L := L) τ t
  change |interpolatedHeight L τ t - (epsilonN L N/2) * (discreteHeight τ k:ℝ)| ≤ _ at h
  rw [discreteHeight_real_eq_spinSum τ hk] at h
  calc
    |interpolatedHeight L τ t| ≤ |interpolatedHeight L τ t - (epsilonN L N/2) * (discreteHeight τ k:ℝ)| +
        |(epsilonN L N/2) * (discreteHeight τ k:ℝ)| := by
      conv_lhs => rw [← sub_add_cancel (interpolatedHeight L τ t) ((epsilonN L N/2)*(discreteHeight τ k:ℝ))]
      exact abs_add_le _ _
    _ ≤ _ := by
      rw [mul_add,mul_one,abs_mul,abs_of_nonneg hε,discreteHeight_real_eq_spinSum τ hk,add_comm]
      exact add_le_add (mul_le_mul_of_nonneg_left (abs_spinSum_le_spinMaximum τ hk) hε) h

theorem fairWords_exp_norm_interpolatedHeight_le {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    {c : ℝ} (hc : 0 ≤ c) :
    (∫ τ, Real.exp (c * ‖interpolatedHeight L τ‖) ∂fairWords N) ≤
      Real.exp (c * Real.sqrt L) * (1 + 2 * Real.exp (2 * c^2 * L)) := by
  let e := Real.sqrt (L/N)
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have he' : e ≤ Real.sqrt L := Real.sqrt_le_sqrt (div_le_self hL.le (by exact_mod_cast hN))
  have hesq : e^2 = L/N := Real.sq_sqrt (div_nonneg hL.le hN'.le)
  have hε : epsilonN L N/2 = e := by unfold epsilonN e; ring
  calc
    _ ≤ ∫ τ, Real.exp (c * (e * (spinMaximum τ + 1))) ∂fairWords N := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      exact fun τ => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hε ▸ norm_interpolatedHeight_le τ) hc)
    _ = Real.exp (c*e) * ∫ τ, Real.exp ((c*e) * spinMaximum τ) ∂fairWords N := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun τ => by dsimp; rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by
      have h := fairWords_exp_spinMaximum_le N (c*e) (mul_nonneg hc he)
      rw [show (N:ℝ)*(2*(c*e))^2/2 = 2*c^2*L by
        calc
          _ = 2*c^2*((N:ℝ)*e^2) := by ring
          _ = _ := by rw [hesq,mul_div_cancel₀ _ hN'.ne']] at h
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left he' hc)) h
        (integral_nonneg fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le

theorem fairLayers_exp_norm_le {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 0 ≤ c) :
    (∫ x, Real.exp (c * (‖(walkLayers L x).1‖ + ‖(walkLayers L x).2‖))
      ∂(fairWords N).prod (fairWords N)) ≤
      (Real.exp (c * Real.sqrt L) * (1 + 2 * Real.exp (2 * c^2 * L)))^2 := by
  let F (τ : Configuration N) := Real.exp (c * ‖interpolatedHeight L τ‖)
  calc
    _ = (∫ x : Configuration N × Configuration N, F x.1 * F x.2 ∂(fairWords N).prod (fairWords N)) := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by dsimp [F,walkLayers]; rw [mul_add,Real.exp_add]
    _ = (∫ τ, F τ ∂fairWords N)^2 := by rw [integral_prod_mul F F,pow_two]
    _ ≤ _ := pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le)
      (fairWords_exp_norm_interpolatedHeight_le hL hN hc) 2

end KPZJT
