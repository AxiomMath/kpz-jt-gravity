import KPZJT.Proofs.FiniteWalkUniform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Set Filter
open scoped Topology

namespace KPZJT

theorem tendsto_cos_pow_rademacher {L : ℝ} (hL : 0 < L) (a : ℝ) {m : ℕ → ℕ} {w : ℝ}
    (hm : Tendsto (fun n => (m n:ℝ)/(n+1:ℕ)) atTop (𝓝 w)) :
    Tendsto (fun n => (Real.cos ((epsilonN L (n+1)/2)*a))^(m n))
      atTop (𝓝 (Real.exp (-w*L*a^2/2))) := by
  by_cases ha : a = 0
  · simp [ha]
  let x (n : ℕ) := epsilonN L (n+1)/2*a
  let q (n : ℕ) := Real.cos (x n)
  have hε : Tendsto (fun n : ℕ => epsilonN L (n+1)) atTop (𝓝 0) :=
    (epsilonN_tendsto_zero L).comp (tendsto_add_atTop_nat 1)
  have hx : Tendsto x atTop (𝓝 0) := by simpa [x] using (hε.div_const 2).mul_const a
  have hx₀ (n : ℕ) : x n/2 ≠ 0 := by
    apply div_ne_zero _ two_ne_zero
    apply mul_ne_zero _ ha
    refine div_ne_zero ?_ two_ne_zero
    unfold epsilonN
    exact (mul_pos zero_lt_two (Real.sqrt_pos.mpr (div_pos hL (by exact_mod_cast Nat.succ_pos n)))).ne'
  have hhalf : Tendsto (fun n => x n/2) atTop (𝓝[≠] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall (fun n => hx₀ n)⟩
    simpa only [zero_div] using hx.div_const 2
  let R (n : ℕ) := Real.sin (x n/2)/(x n/2)
  have hR : Tendsto R atTop (𝓝 1) := Real.tendsto_sin_div_nhdsNE_zero.comp hhalf
  have hQ : Tendsto q atTop (𝓝 1) := by
    have h := Real.continuous_cos.continuousAt.tendsto.comp hx
    rw [Real.cos_zero] at h
    exact h.congr fun _ => rfl
  have he (n : ℕ) : q n - 1 = -2 * (Real.sin (x n/2))^2 := by
    have hh := Real.cos_two_mul (x n/2)
    rw [show 2*(x n/2)=x n by ring] at hh
    change Real.cos (x n)-1 = _
    nlinarith only [hh,Real.sin_sq_add_cos_sq (x n/2)]
  have hsin (n : ℕ) : Real.sin (x n/2) = R n * (x n/2) :=
    (div_mul_cancel₀ _ (hx₀ n)).symm
  have hq₁ : ∀ᶠ n in atTop, q n < 1 := by
    filter_upwards [hR.eventually_const_lt zero_lt_one] with n hn
    have hNZ := mul_ne_zero hn.ne' (hx₀ n)
    have hn' := sq_pos_of_ne_zero hNZ
    rw [← hsin] at hn'
    linarith only [he n,hn']
  have hq₀ : ∀ᶠ n in atTop, 0 < q n := hQ.eventually_const_lt zero_lt_one
  have hQ' : Tendsto q atTop (𝓝[<] 1) := tendsto_nhdsWithin_iff.mpr ⟨hQ,hq₁⟩
  have hlog : Tendsto (fun n => Real.log (q n)/(q n-1)) atTop (𝓝 1) := by
    refine (qMellinMesh_div_tendsto.comp hQ').congr fun n => ?_
    rw [Function.comp_apply,qMellinMesh,neg_div,←div_neg,neg_sub]
  have heScale (n : ℕ) : ((n+1:ℕ) : ℝ) * (q n - 1) = -(L*a^2/2)*(R n)^2 := by
    rw [he,hsin]
    have hscale := epsilonN_scaling hL.le (Nat.succ_pos n)
    dsimp only [x]
    linear_combination -(a^2*(R n)^2/8) * hscale
  have hScale : Tendsto (fun n => ((n+1:ℕ):ℝ)*(q n-1)) atTop (𝓝 (-(L*a^2/2))) := by
    apply (show Tendsto (fun n => -(L*a^2/2)*(R n)^2) atTop (𝓝 (-(L*a^2/2))) from
      by simpa only [one_pow,mul_one] using (hR.pow 2).const_mul (-(L*a^2/2))).congr
    exact fun n => (heScale n).symm
  have h := ((hm.mul hScale).mul hlog)
  have htm : Tendsto (fun n => (m n:ℝ)*Real.log (q n)) atTop (𝓝 (-w*L*a^2/2)) := by
    rw [mul_one,show w * -(L*a^2/2) = -w*L*a^2/2 by ring] at h
    refine h.congr' ?_
    filter_upwards [hq₁] with n hn
    have hn' : q n-1 ≠ 0 := sub_ne_zero.mpr hn.ne
    have hn₀ : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
    field_simp
  have ht := Real.continuous_exp.continuousAt.tendsto.comp htm
  apply ht.congr'
  filter_upwards [hq₀] with n hn
  change Real.exp ((m n:ℝ)*Real.log (q n)) = (q n)^(m n)
  rw [Real.exp_nat_mul,Real.exp_log hn]

end KPZJT
