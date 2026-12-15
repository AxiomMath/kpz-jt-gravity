import KPZJT.Proofs.FiniteQProductBounds

open Set Filter
open scoped Topology

namespace KPZJT

theorem qDifferenceMass_tendsto {q : ℕ → ℝ} {p : ℕ → List ℝ}
    (hq : Tendsto q atTop (𝓝 1)) (hq₀ : ∀ n, 0 ≤ q n) (hq₁ : ∀ n, q n ≤ 1)
    (hp : ∀ n a, a ∈ p n → 0 ≤ a ∧ a ≤ 1)
    (hM : Tendsto (fun n => (p n).sum) atTop atTop) (r : ℕ) :
    Tendsto (fun n => qDifferenceMass (q n) (p n) r / (p n).sum^r) atTop (𝓝 1) := by
  induction r with
  | zero => simp [qDifferenceMass,qDifferenceIter]
  | succ r ih =>
    let M (n : ℕ) := (p n).sum
    let F (n : ℕ) := qDifferenceMass (q n) (p n) r / M n^r
    have hminv : Tendsto (fun n => (M n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hM
    have hQ : Tendsto (fun n => (q n)^r - (r:ℝ)/M n) atTop (𝓝 1) := by
      simpa only [div_eq_mul_inv,one_pow,mul_zero,sub_zero] using (hq.pow r).sub (hminv.const_mul (r:ℝ))
    have hl : Tendsto (fun n => ((q n)^r - (r:ℝ)/M n)*F n) atTop (𝓝 1) := by
      simpa only [one_mul] using hQ.mul ih
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
    · filter_upwards [hM.eventually_gt_atTop 0] with n hn
      have hn' : 0 < M n := hn
      rw [show ((q n)^r-(r:ℝ)/M n)*F n =
          ((q n)^r*M n-r)*qDifferenceMass (q n) (p n) r / M n^(r+1) by
        dsimp only [F]; rw [pow_succ]; field_simp]
      exact div_le_div_of_nonneg_right (qDifferenceIter_weight_lower (hq₀ n) (hq₁ n) (hp n) r) (by positivity)
    · filter_upwards [hM.eventually_gt_atTop 0] with n hn
      exact (div_le_one (pow_pos (show 0 < M n from hn) _)).2
        (qDifferenceIter_weight_bounds (hq₀ n) (hq₁ n) (hp n) (r+1)).2

theorem qDifferenceValue_tendsto {q : ℕ → ℝ} {p : ℕ → List ℝ} {X : ℕ → ℝ} {x : ℝ}
    (hq : Tendsto q atTop (𝓝 1)) (hq₀ : ∀ n, 0 ≤ q n) (hq₁ : ∀ n, q n ≤ 1)
    (hp : ∀ n a, a ∈ p n → 0 ≤ a ∧ a ≤ 1)
    (hM : Tendsto (fun n => (p n).sum) atTop atTop) (r : ℕ)
    (hX : Tendsto X atTop (𝓝 x)) (hX₀ : ∀ᶠ n in atTop, 0 ≤ X n) :
    Tendsto (fun n => qDifferenceValue (q n) (p n) r (X n / (p n).sum) / (p n).sum^r)
      atTop (𝓝 (Real.exp (-x))) := by
  let M (n : ℕ) := (p n).sum
  let F (n : ℕ) := qDifferenceMass (q n) (p n) r / M n^r
  have hF : Tendsto F atTop (𝓝 1) := qDifferenceMass_tendsto hq hq₀ hq₁ hp hM r
  have hMinv : Tendsto (fun n => (M n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hM
  have hXdiv : Tendsto (fun n => X n/M n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using hX.mul hMinv
  have hL : Tendsto (fun n => (Real.exp (-X n) - X n^2/M n)*F n) atTop (𝓝 (Real.exp (-x))) := by
    have hT : Tendsto (fun n => X n^2/M n) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,mul_zero] using (hX.pow 2).mul hMinv
    simpa only [sub_zero,mul_one, Real.exp_eq_exp_ℝ] using ((hX.neg.exp).sub hT).mul hF
  have hU : Tendsto (fun n => Real.exp (-X n*((q n)^r-r/M n))*F n) atTop (𝓝 (Real.exp (-x))) := by
    have hT : Tendsto (fun n => (q n)^r-(r:ℝ)/M n) atTop (𝓝 1) := by
      simpa only [div_eq_mul_inv,one_pow,mul_zero,sub_zero] using (hq.pow r).sub (hMinv.const_mul (r:ℝ))
    simpa only [mul_one, Real.exp_eq_exp_ℝ] using (hX.neg.mul hT).exp.mul hF
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
  · filter_upwards [hM.eventually_gt_atTop 0,hXdiv.eventually_lt_const zero_lt_one,hX₀] with n hn hdiv hx
    have hn' : 0 < M n := hn
    have he := (qDifferenceValue_estimate (hq₀ n) (hq₁ n) (hp n) r
      (div_nonneg hx hn'.le) hdiv.le).2.1
    have hpoly : -(X n/M n)*M n = -X n := by field_simp
    have hpow : (X n/M n)^2 * M n = X n^2/M n := by field_simp
    change (Real.exp (-X n)-X n^2/M n)*F n ≤ _
    change (Real.exp (-(X n/M n)*M n)-(X n/M n)^2*M n)*qDifferenceMass (q n) (p n) r ≤ _ at he
    rw [hpoly,hpow] at he
    dsimp only [F]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right he (pow_nonneg hn'.le _)
  · filter_upwards [hM.eventually_gt_atTop 0,hXdiv.eventually_lt_const zero_lt_one,hX₀] with n hn hdiv hx
    have hn' : 0 < M n := hn
    have he := (qDifferenceValue_estimate (hq₀ n) (hq₁ n) (hp n) r
      (div_nonneg hx hn'.le) hdiv.le).2.2
    have hpoly : -(X n/M n)*((q n)^r*M n-r) = -X n*((q n)^r-r/M n) := by field_simp
    change _ ≤ Real.exp (-(X n/M n)*((q n)^r*M n-r))*_ at he
    rw [hpoly] at he
    dsimp only [F]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right he (pow_nonneg hn'.le _)

end KPZJT
