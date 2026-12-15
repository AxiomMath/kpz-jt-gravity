module

public import KPZJT.Proofs.SpectralDictionaryNormalization
public import KPZJT.Proofs.SpectralDictionary

public section

open Filter Set
open scoped Topology BigOperators

namespace KPZJT

private noncomputable def dictionaryHeightProduct {d : ℕ} (eps : ℝ)
    (m : Fin (d+1) → ℕ) (lam w : Fin (d+1) → ℂ) : ℂ :=
  (∏ i, awEigenvalue (dictionaryExp eps (lam i)) (dictionaryExp eps (w i)) ^ m i) /
    (4^(∑ i, m i) * Complex.exp ((eps : ℂ)/2 * ∑ i, lam i * m i))

private theorem dictionaryK_eq {eps : ℝ} (he : 0 < eps) (u v r s : ℝ) :
    dictionaryK eps u v r s =
      ((1-dictionaryQ eps : ℝ) : ℂ)^(2*((u : ℂ)+v)) *
        Complex.Gamma ((u : ℂ)+v+r+s) /
        ((((4 : ℝ)^(u+v) : ℝ) : ℂ) * Complex.Gamma ((r : ℂ)+s)) := by
  have hq : dictionaryQ eps < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he)
  simp only [dictionaryK, Complex.ofReal_div, Complex.ofReal_mul, ← Complex.Gamma_ofReal,
    Complex.ofReal_cpow (sub_nonneg.mpr hq.le), Complex.ofReal_add, Complex.ofReal_ofNat]

private theorem normalization_measure {eps : ℝ} (he : 0 < eps) (u v r s : ℝ) (n : ℕ) :
    ((1-dictionaryQ eps : ℝ) : ℂ)^(2*((u : ℂ)+v)-(n : ℂ)) *
      ((eps : ℂ)/(8*(Real.pi : ℂ)*Complex.I))^n / dictionaryK eps u v r s =
      ((((4 : ℝ)^(u+v) : ℝ) : ℂ) *
        ((eps : ℂ)/(1-(dictionaryQ eps : ℂ)))^n *
        (8*(Real.pi : ℂ)*Complex.I)⁻¹^n) *
        (Complex.Gamma ((r : ℂ)+s) / Complex.Gamma ((u : ℂ)+v+r+s)) := by
  have hq : dictionaryQ eps < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he)
  have hB : ((1-dictionaryQ eps : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sub_pos.mpr hq).ne'
  rw [dictionaryK_eq he, Complex.cpow_sub _ _ hB, Complex.cpow_natCast, div_pow, div_pow]
  simp only [div_eq_mul_inv, mul_inv, inv_inv, ← Complex.ofReal_one,
    ← Complex.ofReal_sub]
  have hB' : ((1-dictionaryQ eps : ℝ) : ℂ)^(2*((u : ℂ)+v)) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hB)
  linear_combination (norm := ring_nf)
    ((eps : ℂ)^n * ((8*(Real.pi : ℂ)*Complex.I)^n)⁻¹ *
      (((1-dictionaryQ eps : ℝ) : ℂ)^n)⁻¹ *
      ((((4 : ℝ)^(u+v) : ℝ) : ℂ) * Complex.Gamma ((r : ℂ)+s)) *
      (Complex.Gamma ((u : ℂ)+v+r+s))⁻¹) * mul_inv_cancel₀ hB'
  norm_num
  ring

private theorem real_four_rpow_mul_two_cpow (x : ℝ) :
    (((4 : ℝ)^x : ℝ) : ℂ) * (2 : ℂ)^(-2*(x : ℂ)) = 1 := by
  have h := Complex.natCast_cpow_natCast_mul 2 2 (x : ℂ)
  norm_num only [Nat.cast_ofNat] at h
  rw [Complex.ofReal_cpow (by norm_num : 0 ≤ (4 : ℝ)),
    Complex.ofReal_ofNat, ← h,
    ← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0),
    show 2*(x : ℂ)+ -2*(x : ℂ) = 0 by ring, Complex.cpow_zero]

private theorem analyticAt_dictionaryGaussian {d : ℕ} (tau : Fin (d+1) → ℝ)
    (lam w : Fin (d+1) → ℂ) : AnalyticAt ℂ (dictionaryGaussian tau lam) w := by
  have hs (s : Finset (Fin (d+1))) :
      AnalyticAt ℂ (fun w : Fin (d+1) → ℂ =>
        ∑ i ∈ s, (tau i : ℂ)*(lam i^2+w i^2)) w := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact analyticAt_const
    | insert i s hi ih =>
      have hproj : AnalyticAt ℂ (fun w : Fin (d+1) → ℂ => w i) w :=
        (ContinuousLinearMap.proj (R := ℂ) i : (Fin (d+1) → ℂ) →L[ℂ] ℂ).analyticAt w
      have hp : AnalyticAt ℂ (fun w : Fin (d+1) → ℂ =>
          (tau i : ℂ)*(lam i^2+w i^2)) w :=
        analyticAt_const.mul (analyticAt_const.add (hproj.pow 2))
      simpa only [Finset.sum_insert hi, Pi.add_def] using hp.add ih
  unfold dictionaryGaussian
  exact analyticAt_cexp.comp ((hs Finset.univ).div_const)

private theorem dictionaryGaussian_ne_zero {d : ℕ} (tau : Fin (d+1) → ℝ)
    (lam w : Fin (d+1) → ℂ) : dictionaryGaussian tau lam w ≠ 0 := by
  unfold dictionaryGaussian
  exact Complex.exp_ne_zero _

private theorem tendstoUniformlyOn_dictionaryHeightRatio {d : ℕ}
    (tau : Fin (d+1) → ℝ) (m : ℝ → Fin (d+1) → ℕ) (lam : Fin (d+1) → ℂ)
    (hm : ∀ i, Tendsto (fun eps : ℝ => eps^2 * (m eps i : ℝ)) (𝓝[>] 0) (𝓝 (4*tau i)))
    {K : Set (Fin (d+1) → ℂ)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun eps w => dictionaryHeightProduct eps (m eps) lam w /
      dictionaryGaussian tau lam w) (fun _ => 1) (𝓝[>] 0) K := by
  have hh : TendstoUniformlyOn (fun eps => dictionaryHeightProduct eps (m eps) lam)
      (dictionaryGaussian tau lam) (𝓝[>] 0) K := by
    unfold dictionaryHeightProduct dictionaryGaussian
    exact tendstoUniformlyOn_dictionaryHeightProduct lam tau m hm hK
  have hG : Continuous (dictionaryGaussian tau lam) := continuous_iff_continuousAt.mpr
    fun w => (analyticAt_dictionaryGaussian tau lam w).continuousAt
  have hG' : ContinuousOn (fun w => (dictionaryGaussian tau lam w)⁻¹) K :=
    hG.continuousOn.inv₀ fun w _ => dictionaryGaussian_ne_zero tau lam w
  have hid : TendstoUniformlyOn (fun (_ : ℝ) w => (dictionaryGaussian tau lam w)⁻¹)
      (fun w => (dictionaryGaussian tau lam w)⁻¹) (𝓝[>] 0) K :=
    Metric.tendstoUniformlyOn_iff.mpr fun _ hε => .of_forall fun _ _ _ => by simpa
  have hp := tendstoUniformlyOn_mul_of_bdd hh hid (hK.exists_bound_of_continuousOn hG.continuousOn)
    (hK.exists_bound_of_continuousOn hG')
  simpa only [← div_eq_mul_inv, div_self (dictionaryGaussian_ne_zero tau lam _)] using hp

set_option maxHeartbeats 1200000 in
theorem dictionaryIntegrandClaim {L : ℝ} {d : ℕ} (x : Partition L (d+1))
    (u v r s : ℝ) (hrs : 0 < r+s) : DictionaryIntegrandClaim x u v r s := by
  intro lam m hsum hm p K U Xi hK hU hKU hXi hXiEq
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  let B : Set (Fin (d+1) → ℂ) := Metric.closedBall 0 (M+1)
  let V : Set (Fin (d+1) → ℂ) := Metric.ball 0 (M+1) ∩ U
  have hKB : K ⊆ B := fun w hw => by
    change dist w 0 ≤ M+1
    rw [dist_zero_right]
    exact (hM w hw).trans (by linarith)
  have hVB : V ⊆ B := fun w hw => Metric.ball_subset_closedBall hw.1
  have hB : IsCompact B := isCompact_closedBall _ _
  refine ⟨V, Metric.isOpen_ball.inter hU, fun w hw => ⟨?_, hKU hw⟩, inter_subset_right, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right]
    exact (hM w hw).trans_lt (by linarith)
  obtain ⟨E, hEan, hE, hEe⟩ := exists_analytic_dictionaryGamma_comparison p r s hsum hB
  let D := dictionaryContinuumDensity p Xi
  let c : ℂ := (((4 : ℝ)^(u+v) : ℝ) : ℂ)
  let Q := fun eps : ℝ => (((eps : ℂ)/(1-(dictionaryQ eps : ℂ)))^(d+1))
  let H := fun eps w => dictionaryHeightProduct eps (m eps) lam w / dictionaryGaussian x.width lam w
  let F := fun eps w => c * Q eps * dictionaryNegativeProduct eps p r s w * H eps w * E eps w * D w
  have hDa : AnalyticOnNhd ℂ D U := fun w hw => by
    unfold D dictionaryContinuumDensity
    exact analyticAt_const.mul (hXi w hw)
  refine ⟨F, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0), hEan,
      dictionaryNegativeProduct_analyticOnNhd p r s hB] with eps he hEa hNa
    refine ⟨?_, ?_⟩
    · intro w hw
      have hHa : AnalyticAt ℂ (H eps) w :=
        ((dictionaryHeightProduct_analyticOnNhd eps lam (m eps)) w (mem_univ _)).div
          (analyticAt_dictionaryGaussian x.width lam w) (dictionaryGaussian_ne_zero _ _ _)
      simpa only [F, Pi.mul_def] using
        ((((analyticAt_const.mul (hNa w (hVB hw))).mul hHa).mul (hEa w (hVB hw))).mul (hDa w hw.2))
    · intro w hw
      have hsafe : avoidsBarnesGammaPoles p w :=
        dictionaryFiniteSafe_avoidsBarnesGammaPoles u v r s lam w hw.2
      have hq : 0 < dictionaryQ eps := Real.exp_pos _
      have hq' : dictionaryQ eps < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he)
      have hg0 : Complex.Gamma ((r : ℂ)+s) ≠ 0 :=
        Complex.Gamma_ne_zero_of_re_pos (by simpa using hrs)
      have hg1 : Complex.Gamma ((u : ℂ)+v+r+s) ≠ 0 :=
        Complex.Gamma_ne_zero fun n hn => hsum ⟨n, hn.symm⟩
      have hXs := hXiEq (show w ∈ U ∩ {w | avoidsBarnesGammaPoles p w} from ⟨hw.1.2, hsafe⟩)
      have h := dictionaryGammaProduct_mul_Gaussian p r s x.width w
      change dictionaryGammaProduct Complex.Gamma p r s w * dictionaryGaussian x.width lam w = _ at h
      have hGauss : dictionaryGaussian x.width lam w ≠ 0 := dictionaryGaussian_ne_zero _ _ _
      have hHeightQuot : dictionaryCenteredIntegrand eps u v r s (m eps) lam w =
          (((1-dictionaryQ eps : ℝ) : ℂ)^(2*((u : ℂ)+v)-((d+1 : ℕ) : ℂ)) *
            ((eps : ℂ)/(8*(Real.pi : ℂ)*Complex.I))^(d+1) / dictionaryK eps u v r s) *
            dictionaryNegativeProduct eps p r s w * dictionaryHeightProduct eps (m eps) lam w *
            dictionaryGammaProduct (complexQGamma (dictionaryQ eps)) p r s w := by
        rw [dictionaryCenteredIntegrand, dictionaryIntegrand_eq_products,
          dictionaryPositiveProduct_eq hq hq']
        simp only [dictionaryHeightProduct, div_eq_mul_inv, mul_inv]
        dsimp only [p]
        ring
      rw [hHeightQuot, normalization_measure he, hEe eps he w hsafe]
      change c * Q eps * _ * (_ / _) * E eps w * D w = _
      unfold D dictionaryContinuumDensity
      rw [hXs]
      have hGaussEq := eq_div_iff hGauss |>.mpr h
      rw [hGaussEq]
      simp only [div_eq_mul_inv, mul_inv, c, Q]
      dsimp only [p]
      field_simp [hg0, hg1]
  · have hQ : Tendsto Q (𝓝[>] 0) (𝓝 1) := by
      have h := tendsto_dictionary_measure_ratio.pow (d+1)
      simpa only [Q, one_pow] using h
    have hN := (dictionaryNegativeProduct_tendstoUniformlyOn p r s hB).mono hKB
    have hH := tendstoUniformlyOn_dictionaryHeightRatio x.width m lam hm hK
    have hcQ : TendstoUniformlyOn (fun eps (_ : Fin (d+1) → ℂ) => c * Q eps)
        (fun _ => c) (𝓝[>] 0) K := by
      simpa only [mul_one] using (hQ.const_mul c).tendstoUniformlyOn_const K
    have h1 := tendstoUniformlyOn_mul_of_bdd hcQ hN
      ⟨‖c‖, fun _ _ => le_rfl⟩ ⟨‖(2 : ℂ)^(-2*(p.1+p.2.1))‖, fun _ _ => le_rfl⟩
    have hc : c * (2 : ℂ)^(-2*(p.1+p.2.1)) = 1 := by
      simpa only [p, c, Complex.ofReal_add] using real_four_rpow_mul_two_cpow (u+v)
    simp only [hc] at h1
    have h2 := tendstoUniformlyOn_mul_of_bdd h1 hH
      ⟨1, fun _ _ => norm_one.le⟩ ⟨1, fun _ _ => norm_one.le⟩
    simp only [one_mul] at h2
    have h3 := tendstoUniformlyOn_mul_of_bdd h2 (hE.mono hKB)
      ⟨1, fun _ _ => norm_one.le⟩ ⟨1, fun _ _ => norm_one.le⟩
    simp only [one_mul] at h3
    have hD : ContinuousOn D K := fun w hw =>
      (hDa w (hKU hw)).continuousAt.continuousWithinAt
    have hId : TendstoUniformlyOn (fun (_ : ℝ) w => D w) D (𝓝[>] 0) K :=
      Metric.tendstoUniformlyOn_iff.mpr fun _ hε => .of_forall fun _ _ _ => by simpa
    simpa only [F, H, D, one_mul] using tendstoUniformlyOn_mul_of_bdd h3 hId
      ⟨1, fun _ _ => norm_one.le⟩ (hK.exists_bound_of_continuousOn hD)

end KPZJT
