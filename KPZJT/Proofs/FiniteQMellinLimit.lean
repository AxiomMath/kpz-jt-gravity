import KPZJT.Proofs.FiniteQMellinRiemann
import KPZJT.Proofs.FiniteQIteratedSeries
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Set Filter
open scoped Topology

namespace KPZJT

private theorem tendsto_apply_of_tendstoUniformlyOn {F : ℝ → ℂ → ℂ} {G : ℂ → ℂ}
    {q : ℕ → ℝ} {s : ℕ → ℂ} {z : ℂ} {K : Set ℂ}
    (h : TendstoUniformlyOn F G (𝓝[<] 1) K) (hq : Tendsto q atTop (𝓝[<] 1))
    (hs : Tendsto s atTop (𝓝 z)) (hmem : ∀ᶠ n in atTop, s n ∈ K) (hG : ContinuousAt G z) :
    Tendsto (fun n => F (q n) (s n)) atTop (𝓝 (G z)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he := (Metric.tendstoUniformlyOn_iff.mp h) (ε/2) (half_pos hε)
  have hG' := (Metric.tendsto_nhds.mp (hG.tendsto.comp hs)) (ε/2) (half_pos hε)
  filter_upwards [hq.eventually he,hmem,hG'] with n hn hK hG''
  have hn' : dist (F (q n) (s n)) (G (s n)) < ε/2 := by rw [dist_comm]; exact hn _ hK
  change dist (G (s n)) (G z) < ε/2 at hG''
  exact (dist_triangle _ (G (s n)) _).trans_lt (by linarith only [hn',hG''])

private theorem qGamma_tendsto_seq {q : ℕ → ℝ} {s : ℕ → ℂ} {z : ℂ}
    (hq : Tendsto q atTop (𝓝 1)) (hq₀ : ∀ n, 0 < q n) (hq₁ : ∀ n, q n < 1)
    (hs : Tendsto s atTop (𝓝 z)) (hz : 0 < z.re) :
    Tendsto (fun n => qGamma (q n) (s n)) atTop (𝓝 (Complex.Gamma z)) := by
  let K := Metric.closedBall z (z.re/2)
  have hK : IsCompact K := isCompact_closedBall ..
  have hKpos (y : ℂ) (hy : y ∈ K) : 0 < y.re := by
    have h := Complex.abs_re_le_norm (y-z)
    rw [Complex.sub_re, ← dist_eq_norm] at h
    have hy' : dist y z ≤ z.re/2 := hy
    linarith only [(neg_le_neg h).trans (neg_abs_le (y.re-z.re)),hy',hz]
  have hq' : Tendsto q atTop (𝓝[<] 1) := tendsto_nhdsWithin_iff.mpr ⟨hq, .of_forall hq₁⟩
  have hmem : ∀ᶠ n in atTop, s n ∈ K := hs.eventually_mem (Metric.closedBall_mem_nhds z (half_pos hz))
  have hcont : ContinuousAt Complex.Gamma z := Complex.continuousAt_Gamma z (fun k hk => by
    rw [hk,Complex.neg_re,Complex.natCast_re] at hz
    exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg k))) hz)
  apply (tendsto_apply_of_tendstoUniformlyOn (tendstoUniformlyOn_qGamma hK hKpos) hq' hs hmem hcont).congr
  exact fun n => (qGamma_eq_complexQGamma (hq₀ n) (hq₁ n) (s n)).symm

private theorem qBracket_tendsto_seq {q : ℕ → ℝ} {s : ℕ → ℂ} {z : ℂ}
    (hq : Tendsto q atTop (𝓝 1)) (hq₀ : ∀ n, 0 < q n) (hq₁ : ∀ n, q n < 1)
    (hs : Tendsto s atTop (𝓝 z)) :
    Tendsto (fun n => (1-positiveComplexPow (q n) (s n))/(1-(q n:ℂ))) atTop (𝓝 z) := by
  let K := Metric.closedBall z 1
  have hq' : Tendsto q atTop (𝓝[<] 1) := tendsto_nhdsWithin_iff.mpr ⟨hq, .of_forall hq₁⟩
  have hmem : ∀ᶠ n in atTop, s n ∈ K := hs.eventually_mem (Metric.closedBall_mem_nhds z zero_lt_one)
  have h := tendsto_apply_of_tendstoUniformlyOn (tendstoUniformlyOn_qBracket (isCompact_closedBall z 1))
    hq' hs hmem continuousAt_id
  exact h.congr (fun n => by simp [qBracket,positiveComplexPow_eq_cpow (hq₀ n)])

private theorem walkGammaInv_has_tendsto {q : ℕ → ℝ}
    (hq : Tendsto q atTop (𝓝 1)) (hq₀ : ∀ n, 0 < q n) (hq₁ : ∀ n, q n < 1)
    (r : ℕ) {s : ℕ → ℂ} {z : ℂ} (hs : Tendsto s atTop (𝓝 z)) (hz : 0 < z.re+r) :
    ∃ G : ℂ, Tendsto (fun n => walkGammaInv (q n) (s n)) atTop (𝓝 G) := by
  induction r generalizing s z with
  | zero =>
    have hz : 0 < z.re := by simpa using hz
    refine ⟨(Complex.Gamma z)⁻¹,?_⟩
    simpa only [walkGammaInv_eq_inv] using (qGamma_tendsto_seq hq hq₀ hq₁ hs hz).inv₀
      (Complex.Gamma_ne_zero_of_re_pos hz)
  | succ r ih =>
    have hs' : Tendsto (fun n => s n + 1) atTop (𝓝 (z+1)) := hs.add_const 1
    have hz' : 0 < (z+1).re+r := by simp only [Complex.add_re,Complex.one_re,Nat.cast_succ] at *; linarith
    obtain ⟨G,hG⟩ := ih hs' hz'
    exact ⟨z*G,((qBracket_tendsto_seq hq hq₀ hq₁ hs).mul hG).congr fun n =>
      (walkGammaInv_step (hq₀ n) (hq₁ n) (s n)).symm⟩

theorem qMellinMesh_div_tendsto :
    Tendsto (fun q : ℝ => qMellinMesh q/(1-q)) (𝓝[<] 1) (𝓝 1) := by
  have h := ((Real.hasDerivAt_log one_ne_zero).tendsto_slope.mono_left (nhdsLT_le_nhdsNE (1:ℝ)))
  rw [inv_one] at h
  apply h.congr
  intro q
  rw [slope_def_field,Real.log_one,sub_zero,qMellinMesh,neg_div, ← div_neg,neg_sub]

noncomputable def qMellinNormalized (q : ℝ) (p : List ℝ) (r : ℕ) (s : ℂ) : ℂ :=
  (qMellinMesh q:ℂ) * (positiveComplexPow p.sum s / (p.sum^r:ℝ)) * qDifferenceRegularized q p r s

private theorem qMellinNormalized_step {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) {p : List ℝ} (hp : 0 < p.sum)
    (r : ℕ) (s : ℂ) :
    qMellinNormalized q p r s =
      ((qMellinMesh q/(1-q):ℝ):ℂ) * walkGammaInv q (s+1) *
        ((positiveComplexPow p.sum s / (p.sum^r:ℝ)) * (qDifferenceValue q p r 1:ℂ)) +
      positiveComplexPow q s * qMellinNormalized q p (r+1) (s+1) := by
  have he : positiveComplexPow p.sum (s+1) / (p.sum^(r+1):ℝ) = positiveComplexPow p.sum s / (p.sum^r:ℝ) := by
    rw [positiveComplexPow_add,show positiveComplexPow p.sum 1 = (p.sum:ℂ) by
      simpa using positiveComplexPow_natCast hp 1]
    push_cast
    rw [pow_succ]
    field_simp [Complex.ofReal_ne_zero.mpr hp.ne']
  rw [qMellinNormalized, qDifferenceRegularized_step hq hq₁, qMellinNormalized, he]
  push_cast
  ring

private theorem qMellinBoundary_tendsto {q : ℕ → ℝ} {p : ℕ → List ℝ} {s : ℕ → ℂ} {z : ℂ}
    (hq : Tendsto q atTop (𝓝 1)) (hq₀ : ∀ n, 0 < q n) (hq₁ : ∀ n, q n < 1)
    (hp : ∀ n a, a ∈ p n → 0 ≤ a ∧ a ≤ 1) (hM : Tendsto (fun n => (p n).sum) atTop atTop)
    (r : ℕ) (hs : Tendsto s atTop (𝓝 z)) :
    Tendsto (fun n => (positiveComplexPow (p n).sum (s n) / ((p n).sum^r:ℝ)) *
      (qDifferenceValue (q n) (p n) r 1:ℂ)) atTop (𝓝 0) := by
  let B := z.re+1
  have hB : ∀ᶠ n in atTop, (s n).re ≤ B := ((Complex.continuous_re.continuousAt.tendsto.comp hs).eventually_lt_const
    (by dsimp [B];linarith)).mono fun _ h => h.le
  have hqpow : ∀ᶠ n in atTop, 1/2 ≤ (q n)^r := by
    have h : Tendsto (fun n => q n^r) atTop (𝓝 1) := by simpa using hq.pow r
    exact (h.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)).mono fun _ h => h.le
  have hBound : Tendsto (fun n => Real.exp r * (p n).sum^B * Real.exp (-(1/2:ℝ)*(p n).sum)) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero B (1/2) (by norm_num : (0:ℝ) < 1/2)).comp hM).const_mul (Real.exp r)
    simpa only [Function.comp_apply,mul_zero,mul_assoc] using h
  refine squeeze_zero_norm' ?_ hBound
  filter_upwards [hB,hqpow,hM.eventually_ge_atTop 1] with n hsB hn hMn
  have hMn' : 0 < (p n).sum := zero_lt_one.trans_le hMn
  have hx := qDifferenceValue_bound (hq₀ n).le (hq₁ n).le (hp n) r zero_le_one le_rfl
  have hx0 := (qDifferenceValue_estimate (hq₀ n).le (hq₁ n).le (hp n) r zero_le_one le_rfl).1
  simp only [mul_one] at hx
  rw [norm_mul,norm_div,positiveComplexPow_eq_cpow hMn', Complex.norm_cpow_eq_rpow_re_of_pos hMn',
    Complex.norm_of_nonneg hx0,Complex.norm_of_nonneg (pow_nonneg hMn'.le _)]
  refine (mul_le_mul_of_nonneg_left hx (div_nonneg (Real.rpow_nonneg hMn'.le _) (pow_nonneg hMn'.le _))).trans ?_
  have hEq : (p n).sum ^ (s n).re / (p n).sum^r *
      (Real.exp (r:ℝ) * (p n).sum^r * Real.exp (-(q n)^r*(p n).sum)) =
      Real.exp (r:ℝ) * (p n).sum ^ (s n).re * Real.exp (-(q n)^r*(p n).sum) := by field_simp
  rw [hEq]
  gcongr

set_option maxHeartbeats 600000 in
private theorem qMellinNormalized_tendsto_aux {q : ℕ → ℝ} {p : ℕ → List ℝ}
    (hq : Tendsto q atTop (𝓝 1)) (hq₀ : ∀ n, 0 < q n) (hq₁ : ∀ n, q n < 1)
    (hp : ∀ n a, a ∈ p n → 0 ≤ a ∧ a ≤ 1) (hP : ∀ n, 0 < (p n).sum)
    (hM : Tendsto (fun n => (p n).sum) atTop atTop)
    (j r : ℕ) {s : ℕ → ℂ} {z : ℂ} (hs : Tendsto s atTop (𝓝 z)) (hz : 0 < z.re+j) :
    Tendsto (fun n => qMellinNormalized (q n) (p n) r (s n)) atTop (𝓝 1) := by
  induction j generalizing r s z with
  | zero =>
    have hz : 0 < z.re := by simpa using hz
    have hi := (qGamma_tendsto_seq hq hq₀ hq₁ hs hz).inv₀ (Complex.Gamma_ne_zero_of_re_pos hz)
    have hlim := (qMellin_sum_tendsto hq hq₀ hq₁ hp hP hM r hs hz).mul hi
    rw [mul_inv_cancel₀ (Complex.Gamma_ne_zero_of_re_pos hz)] at hlim
    apply hlim.congr'
    filter_upwards [(Complex.continuous_re.continuousAt.tendsto.comp hs).eventually_const_lt hz] with n hn
    simp only [qMellinNormalized,qDifferenceRegularized_eq_tsum (hq₀ n) (hq₁ n) _ _ hn,
      walkGammaInv_eq_inv,mul_assoc]
  | succ j ih =>
    have hs' : Tendsto (fun n => s n+1) atTop (𝓝 (z+1)) := hs.add_const 1
    have hz' : 0 < (z+1).re+j := by simp only [Complex.add_re,Complex.one_re,Nat.cast_succ] at *; linarith
    have hmain := ih (r+1) hs' hz'
    have hq' : Tendsto q atTop (𝓝[<] 1) := tendsto_nhdsWithin_iff.mpr ⟨hq,.of_forall hq₁⟩
    have hqpow : Tendsto (fun n => positiveComplexPow (q n) (s n)) atTop (𝓝 1) := by
      have hLog := (Real.continuousAt_log one_ne_zero).tendsto.comp hq
      have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hLog
      simpa only [positiveComplexPow,Real.log_one,Complex.ofReal_zero,zero_mul,Complex.exp_zero,Function.comp_apply]
        using (hc.mul hs).cexp
    obtain ⟨G,hG⟩ := walkGammaInv_has_tendsto hq hq₀ hq₁ j hs' hz'
    have hRatio := Complex.continuous_ofReal.continuousAt.tendsto.comp (qMellinMesh_div_tendsto.comp hq')
    have hb := qMellinBoundary_tendsto hq hq₀ hq₁ hp hM r hs
    have h := ((hRatio.mul hG).mul hb).add (hqpow.mul hmain)
    rw [mul_zero,one_mul,zero_add] at h
    exact h.congr fun n => (qMellinNormalized_step (hq₀ n) (hq₁ n) (hP n) r (s n)).symm

theorem qMellinNormalized_tendsto {q : ℕ → ℝ} {p : ℕ → List ℝ} {s : ℕ → ℂ} {z : ℂ}
    (hq : Tendsto q atTop (𝓝 1)) (hq₀ : ∀ n, 0 < q n) (hq₁ : ∀ n, q n < 1)
    (hp : ∀ n a, a ∈ p n → 0 ≤ a ∧ a ≤ 1) (hP : ∀ n, 0 < (p n).sum)
    (hM : Tendsto (fun n => (p n).sum) atTop atTop) (hs : Tendsto s atTop (𝓝 z)) :
    Tendsto (fun n => (qMellinMesh (q n):ℂ) * positiveComplexPow (p n).sum (s n) *
      walkListRegularized (q n) (p n) (s n)) atTop (𝓝 1) := by
  obtain ⟨j,hj⟩ := exists_nat_gt (-z.re)
  simpa only [qMellinNormalized,pow_zero,Complex.ofReal_one,div_one,qDifferenceRegularized_zero] using
    qMellinNormalized_tendsto_aux hq hq₀ hq₁ hp hP hM j 0 hs (by linarith)

end KPZJT
