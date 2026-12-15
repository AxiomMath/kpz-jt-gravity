import KPZJT.Proofs.FiniteEDContinuation
import KPZJT.Proofs.FiniteWalkLimit

open Set MeasureTheory ProbabilityTheory
open scoped Topology BigOperators

namespace KPZJT

noncomputable def walkDensity (L : ℝ) {N : ℕ} (u v : ℂ) (x : Configuration N × Configuration N) : ℂ :=
  normalizedWalkMellin L (layerEncode N x) (u+v) * walkAreaWeight L u v x

noncomputable def walkWeightedTest (L : ℝ) {N : ℕ} (u v : ℂ) (Φ : Configuration N → ℂ) : ℂ :=
  ∫ x, walkDensity L u v x * Φ x.1 ∂(fairWords N).prod (fairWords N)

noncomputable def stationaryWordTest (L : ℝ) {N : ℕ} (u v : ℝ) (Φ : Configuration N → ℂ) : ℂ :=
  ∑ τ : Configuration N, (asepMass (qN L N) (scaledRates L N u v 1 1) τ : ℂ) * Φ τ

private theorem encodedWalkDensity {L : ℝ} {N : ℕ} (hL : 0 < L) (hN : 0 < N) (u v : ℂ)
    (x : Configuration N × Configuration N) :
    walkDensity L u v x = (epsilonN L N:ℂ) * positiveComplexPow ((N:ℝ)/L) (u+v) *
      (positiveComplexPow (qN L N) (-(u+v)*(walkMinimum (layerEncode N x):ℂ) + v*(walkS (layerEncode N x) N:ℂ)) *
        regularizedQMellin (qN L N) (walkPole (qN L N) (layerEncode N x)) (u+v)) := by
  unfold walkDensity normalizedWalkMellin walkAreaWeight
  linear_combination (norm := ring) -((epsilonN L N:ℂ)*regularizedQMellin (qN L N)
    (walkPole (qN L N) (layerEncode N x)) (u+v)) * walkWeight_exponents hL hN (u+v) v x

theorem walkWeightedTest_one {L : ℝ} {N : ℕ} (hL : 0 < L) (hN : 0 < N) (u v : ℂ) :
    walkWeightedTest (N := N) L u v (fun _ => 1) = asepFiniteNumerator (oneBlock L hL) N u v 0 := by
  rw [asepFiniteNumerator_eq_layerIntegral hL hN]
  simp only [walkWeightedTest,walkDensity,stepIncrementObservable,Pi.zero_apply,zero_mul,
    Finset.sum_const_zero,Complex.exp_zero,mul_one]

private theorem walkWeightedTest_eq_edWeight_of_sum_pos {L : ℝ} {N : ℕ} (hL : 0 < L) (hN : 0 < N)
    {u v : ℝ} (hs : 0 < u+v) (Φ : Configuration N → ℂ) :
    walkWeightedTest L u v Φ =
      ((epsilonN L N:ℂ) * positiveComplexPow ((N:ℝ)/L) ((u:ℂ)+v) / ((4:ℂ)^N * qGamma (qN L N) ((u:ℂ)+v))) *
        (dehpNormalizer N (edWeight (qN L N) ((qN L N)^u) ((qN L N)^v)) * stationaryWordTest L u v Φ) := by
  let q := qN L N
  let s := (u:ℂ)+v
  let W := edWeight q (q^u) (q^v)
  have hq : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := (scaledRoots_physical (u := u) (v := v) hL hN zero_lt_one zero_lt_one).2.1
  have ha : 0 < q^u := Real.rpow_pos_of_pos hq _
  have hb : 0 < q^v := Real.rpow_pos_of_pos hq _
  have hab : q^u*q^v < 1 := (Real.rpow_add hq u v) ▸ Real.rpow_lt_one hq.le hq₁ hs
  have hs' : 0 < s.re := by simpa [s] using hs
  let J (ω : ASEPWalk N) := positiveComplexPow q (-s*(walkMinimum ω:ℂ)+(v:ℂ)*(walkS ω N:ℂ)) *
    walkMellinSum q (walkPole q ω) s
  have hweight (τ : Configuration N) : W (List.ofFn τ) = ∑ η : Configuration N, J (layerEncode N (τ,η)) := by
    rw [sum_layerEncode_second]
    change edWeight q (q^u) (q^v) (List.ofFn τ) = _
    rw [edWeight_eq_pathSum hq.le hq₁.le hb.ne' (mul_nonneg ha.le hb.le) hab]
    exact Finset.sum_congr rfl fun η _ => edPath_tsum_eq_mellin hq hq₁ hs _
  have hstat : dehpNormalizer N W * stationaryWordTest L u v Φ =
      ∑ τ : Configuration N, W (List.ofFn τ) * Φ τ := by
    rw [stationaryWordTest,Finset.mul_sum,scaledRates_eq_edRates hL hN]
    apply Finset.sum_congr rfl
    intro τ _
    change dehpNormalizer N W * ((asepMass q (edRates q (q^u) (q^v)) τ:ℂ)*Φ τ) = _
    dsimp only [W]
    rw [edWeight_stationary hN hq.le hq₁ ha hb hab,mul_assoc]
  simp only [walkWeightedTest,fairWords,← uniform_univ_prod,integral_uniform_fintype,Complex.real_smul]
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
  have hterm (x : Configuration N × Configuration N) : walkDensity L u v x * Φ x.1 =
      ((epsilonN L N:ℂ)*positiveComplexPow ((N:ℝ)/L) s / qGamma q s) *
        (J (layerEncode N x) * Φ x.1) := by
    rw [encodedWalkDensity hL hN, regularizedQMellin_eq_walkMellinSum_div_qGamma hq hq₁ _ hs']
    simp only [J,q,s,div_eq_mul_inv]
    ring
  change _ = ((epsilonN L N:ℂ)*positiveComplexPow ((N:ℝ)/L) s / ((4:ℂ)^N*qGamma q s))*
    (dehpNormalizer N W * stationaryWordTest L u v Φ)
  simp_rw [hterm,← Finset.mul_sum,Fintype.sum_prod_type,← Finset.sum_mul,← hweight]
  rw [hstat,← mul_pow,show (2:ℂ)*2 = 4 by norm_num]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

private theorem analyticAt_walkWeightedTest_u {L : ℝ} {N : ℕ} (hL : 0 < L) (hN : 0 < N)
    (u v : ℝ) (Φ : Configuration N → ℂ) : AnalyticAt ℝ (fun x : ℝ => walkWeightedTest L x v Φ) u := by
  let q := qN L N
  have hq : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := (scaledRoots_physical (u := u) (v := v) hL hN zero_lt_one zero_lt_one).2.1
  have hqP : qPochhammer q q ≠ 0 := qPochhammer_ne_zero_small hq.le hq₁
    (by rw [Complex.norm_of_nonneg hq.le]; exact hq₁)
  have ha (x : ℝ) : walkWeightedTest L x v Φ =
      ((Fintype.card (Configuration N × Configuration N):ℝ)⁻¹:ℝ) •
        ∑ y : Configuration N × Configuration N, walkDensity L x v y * Φ y.1 := by
    simp only [walkWeightedTest,fairWords,← uniform_univ_prod,integral_uniform_fintype]
  simp only [ha,Complex.real_smul]
  apply analyticAt_const.fun_mul
  apply Finset.analyticAt_fun_sum
  intro y _
  apply AnalyticAt.fun_mul _ analyticAt_const
  simp only [encodedWalkDensity hL hN]
  let ω := layerEncode N y
  let Z (x : ℝ) : ℂ := (x:ℂ) + v
  have hZ : AnalyticAt ℝ Z u := (Complex.ofRealCLM.analyticAt u).fun_add analyticAt_const
  have hP (a : ℝ) (z : ℂ) : AnalyticAt ℝ (positiveComplexPow a) z := by
    have h : AnalyticAt ℂ (positiveComplexPow a) z := by unfold positiveComplexPow; fun_prop
    exact h.restrictScalars (𝕜 := ℝ)
  have hR : AnalyticAt ℝ (regularizedQMellin q (walkPole q ω)) (Z u) :=
    (regularizedQMellin_analyticAt (qPochhammer_analyticOnNhd hq.le hq₁) hqP _ _).restrictScalars (𝕜 := ℝ)
  exact (analyticAt_const.fun_mul ((hP _ _).comp hZ)).fun_mul
    (((hP q _).comp ((hZ.fun_neg.fun_mul analyticAt_const).fun_add analyticAt_const)).fun_mul (hR.comp hZ))

theorem walkWeightedTest_factor {L : ℝ} {N : ℕ} (hL : 0 < L) (hN : 0 < N)
    (u v : ℝ) (Φ : Configuration N → ℂ) :
    stationaryWordTest L u v Φ * asepFiniteNumerator (oneBlock L hL) N u v 0 = walkWeightedTest L u v Φ := by
  rw [← walkWeightedTest_one hL hN]
  let F (a : ℝ) := stationaryWordTest L a v Φ * walkWeightedTest (N := N) L a v (fun _ => 1)
  let G (a : ℝ) := walkWeightedTest L a v Φ
  have hF : AnalyticOnNhd ℝ F univ := fun a _ =>
    (analyticAt_scaledMassTest_u hL hN a v Φ).fun_mul (analyticAt_walkWeightedTest_u hL hN a v _)
  have hG : AnalyticOnNhd ℝ G univ := fun a _ => analyticAt_walkWeightedTest_u hL hN a v Φ
  have he : F =ᶠ[𝓝 (1-v)] G := by
    filter_upwards [Ioi_mem_nhds (show -v < 1-v by linarith)] with a ha
    have hs : 0 < a+v := by linarith [show -v < a from ha]
    have htest : stationaryWordTest (N := N) L a v (fun _ => 1) = 1 := by
      rw [stationaryWordTest]
      simp only [mul_one,← Complex.ofReal_sum]
      exact congrArg Complex.ofReal (sum_asepMass_eq_one
        (rootRates_physical (scaledRoots_physical (u := a) (v := v) hL hN zero_lt_one zero_lt_one)))
    dsimp only [F,G]
    rw [walkWeightedTest_eq_edWeight_of_sum_pos hL hN hs Φ,walkWeightedTest_eq_edWeight_of_sum_pos hL hN hs,
      htest]
    ring
  exact congrFun (hF.eq_of_eventuallyEq hG he) u

end KPZJT
