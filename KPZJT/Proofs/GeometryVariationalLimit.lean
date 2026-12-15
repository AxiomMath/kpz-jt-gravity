import KPZJT.Proofs.GeometryVariationalCalibration

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace KPZJT.Geometry

private theorem suppressiveEnergy_nonneg {L a : ℝ} (hL : 0 ≤ L) (f : ℝ → ℝ) :
    0 ≤ suppressiveEnergy L a f := by
  unfold suppressiveEnergy
  have h₁ := intervalIntegral.integral_nonneg (μ := volume) hL
    (fun t (_ : t ∈ Icc 0 L) => sq_nonneg (deriv f t))
  have h₂ := intervalIntegral.integral_nonneg (μ := volume) hL
    (fun t (_ : t ∈ Icc 0 L) => (Real.exp_pos (2*f t)).le)
  positivity

private theorem average_area_point {L a : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : FiniteAreaCompetitor L a f) :
    ∃ t ∈ Icc 0 L, Real.exp (f t) ≤ a/L := by
  have hSet : (Icc (0 : ℝ) L).Nonempty := ⟨0, le_rfl, hL.le⟩
  have hc : ContinuousOn (fun t => Real.exp (f t)) (Icc 0 L) := by
    have h := hf.2.1.continuousOn
    rw [uIcc_of_le hL.le] at h
    exact Real.continuous_exp.continuousOn.comp h (mapsTo_univ _ _)
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn hSet hc
  have h := intervalIntegral.integral_mono_on (μ := volume) hL.le
    (continuous_const.intervalIntegrable 0 L) (hc.intervalIntegrable_of_Icc hL.le)
    (fun s hs => hm hs)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, hf.2.2.2] at h
  exact ⟨t,ht,(le_div_iff₀ hL).2 (by linarith)⟩

private theorem finite_variational_lower {L a : ℝ} (hL : 0 < L) (ha : 0 < a)
    {f : ℝ → ℝ} (hf : FiniteAreaCompetitor L a f) {T : ℝ} (hT : T ∈ Icc 0 L) :
    lengthVariationalConstant - variationalPotential (f T) ≤ a * suppressiveEnergy L a f := by
  have hS : uIcc (0 : ℝ) T ⊆ uIcc 0 L := by
    rw [uIcc_of_le hT.1, uIcc_of_le hL.le]
    exact Icc_subset_Icc_right hT.2
  have hFT := hf.2.1.mono hS
  have hD : IntervalIntegrable (fun t => deriv f t ^ 2) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).2
      (hf.2.2.1.mono_set Ioc_subset_Icc_self)
  have hDT : IntervalIntegrable (fun t => deriv f t ^ 2) volume 0 T :=
    hD.mono_set hS
  have hAreaInt : IntervalIntegrable (fun t => Real.exp (f t)) volume 0 L :=
    (Real.continuous_exp.continuousOn.comp hf.2.1.continuousOn (mapsTo_univ _ _)).intervalIntegrable
  have hEInt : IntervalIntegrable (variationalEnergyDensity a f) volume 0 L := by
    have hth : IntervalIntegrable (fun t => Real.exp (2*f t)) volume 0 L :=
      (Real.continuous_exp.continuousOn.comp (hf.2.1.continuousOn.const_mul 2)
        (mapsTo_univ _ _)).intervalIntegrable
    exact ((hD.const_mul a).div_const 2).add (hth.const_mul _)
  have hE : (∫ t in (0 : ℝ)..L, variationalEnergyDensity a f t) =
      a * suppressiveEnergy L a f := by
    have hth : IntervalIntegrable (fun t => Real.exp (2*f t)) volume 0 L :=
      (Real.continuous_exp.continuousOn.comp (hf.2.1.continuousOn.const_mul 2)
        (mapsTo_univ _ _)).intervalIntegrable
    unfold variationalEnergyDensity suppressiveEnergy
    rw [intervalIntegral.integral_add ((hD.const_mul a).div_const 2) (hth.const_mul _),
      intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    field_simp
  have hCal := (variationalCalibration ha hT.1 hFT hDT).2
  have hNonneg := intervalIntegral.integral_nonneg (μ := volume) hT.1
    (fun t (_ : t ∈ Icc 0 T) => variationalDefect_nonneg ha.le f t)
  have hEmono := intervalIntegral.integral_mono_interval le_rfl hT.1 hT.2
    (ae_of_all _ (variationalEnergyDensity_nonneg ha.le f)) hEInt
  rw [hE] at hEmono
  have hAmono := intervalIntegral.integral_mono_interval le_rfl hT.1 hT.2
    (ae_of_all _ fun t => (Real.exp_pos (f t)).le) hAreaInt
  rw [hf.2.2.2] at hAmono
  have hA : (2*variationalK^2/a) * (∫ t in (0 : ℝ)..T, Real.exp (f t)) ≤
      2*variationalK^2 := by
    refine (mul_le_mul_of_nonneg_left hAmono (by positivity)).trans_eq ?_
    field_simp
  rw [hf.1, variationalPotential_zero] at hCal
  linarith

private theorem rescaled_candidate {L a κ : ℝ} (hL : 0 < L) (ha : 0 < a)
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hInt : (∫ t in (0 : ℝ)..(κ/a*L), Real.exp (variationalProfile t)) = κ) :
    ∃ f, FiniteAreaCompetitor L a f ∧
      a * suppressiveEnergy L a f ≤ lengthVariationalConstant / κ := by
  let r := κ/a
  let f := fun t => variationalProfile (r*t)
  have hr : 0 < r := div_pos hκ ha
  have hmap : MapsTo (fun t : ℝ => r*t) (uIcc 0 L) (Ici 0) := by
    rw [uIcc_of_le hL.le]
    exact fun t ht => mul_nonneg hr.le ht.1
  have hfd : ContDiffOn ℝ 1 f (uIcc 0 L) :=
    (variationalProfile_contDiffOn 1).comp (by fun_prop) hmap
  have hDeriv (t : ℝ) (ht : 0 ≤ t) : deriv f t = r * deriv variationalProfile (r*t) := by
    have h := ((variationalProfile_hasDerivAt (mul_nonneg hr.le ht)).comp t
      ((hasDerivAt_id t).const_mul r)).deriv
    change deriv f t = _ at h
    rw [h, (variationalProfile_hasDerivAt (mul_nonneg hr.le ht)).deriv, mul_one, mul_comm]
  have hDerivCont : ContinuousOn (fun t => deriv f t) (Icc 0 L) := by
    have hCont : ContinuousOn
        (fun t => r * (-variationalSlope (r*t) / variationalPolynomial (r*t))) (Icc 0 L) := by
      unfold variationalSlope variationalPolynomial
      apply ContinuousOn.const_mul
      refine (by fun_prop : Continuous (fun t : ℝ =>
        -(lengthVariationalConstant + 2*variationalK^2*(r*t)))).continuousOn.div
        (by fun_prop : Continuous (fun t : ℝ =>
          1 + lengthVariationalConstant*(r*t) + variationalK^2*(r*t)^2)).continuousOn ?_
      intro t ht
      exact (variationalPolynomial_pos (mul_nonneg hr.le ht.1)).ne'
    apply hCont.congr
    intro t ht
    change deriv f t = r * (-variationalSlope (r*t) / variationalPolynomial (r*t))
    rw [hDeriv t ht.1, (variationalProfile_hasDerivAt (mul_nonneg hr.le ht.1)).deriv]
  have hA : (∫ t in (0 : ℝ)..L, Real.exp (f t)) = a := by
    change (∫ t in (0 : ℝ)..L, Real.exp (variationalProfile (r*t))) = _
    have hInt' : (∫ t in (0 : ℝ)..(r*L), Real.exp (variationalProfile t)) = κ := hInt
    rw [intervalIntegral.integral_comp_mul_left (fun t => Real.exp (variationalProfile t))
      hr.ne', mul_zero, smul_eq_mul, hInt']
    dsimp only [r]
    field_simp
  refine ⟨f, ⟨by simp [f], hfd.absolutelyContinuousOnInterval, (hDerivCont.pow 2).integrableOn_Icc,
    hA⟩, ?_⟩
  let K := ∫ t in Ici (0 : ℝ), deriv variationalProfile t ^ 2
  let B := ∫ t in Ici (0 : ℝ), Real.exp (2*variationalProfile t)
  let Kₜ := ∫ t in (0 : ℝ)..(r*L), deriv variationalProfile t ^ 2
  let Bₜ := ∫ t in (0 : ℝ)..(r*L), Real.exp (2*variationalProfile t)
  have hKₜ : Kₜ ≤ K := intervalIntegral_le_halfLineIntegral
    (mul_nonneg hr.le hL.le) variationalProfile_deriv_sq_integrable (fun t => sq_nonneg _)
  have hBₜ : Bₜ ≤ B := intervalIntegral_le_halfLineIntegral
    (mul_nonneg hr.le hL.le) variationalProfile_exp_two_integrable (fun t => (Real.exp_pos _).le)
  have hK₀ : 0 ≤ K := integral_nonneg (fun t => sq_nonneg _)
  have hB₀ : 0 ≤ B := integral_nonneg (fun t => (Real.exp_pos _).le)
  have hK : (∫ t in (0 : ℝ)..L, deriv f t ^ 2) = r * Kₜ := by
    calc
      _ = ∫ t in (0 : ℝ)..L, (r * deriv variationalProfile (r*t))^2 := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hL.le] at ht
        change deriv f t ^ 2 = (r * deriv variationalProfile (r*t))^2
        rw [hDeriv t ht.1]
      _ = _ := by
        simp only [mul_pow]
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_mul_left (fun t => deriv variationalProfile t ^ 2) hr.ne',
          mul_zero, smul_eq_mul]
        change r^2 * (r⁻¹ * Kₜ) = _
        field_simp
  have hB : (∫ t in (0 : ℝ)..L, Real.exp (2*f t)) = r⁻¹ * Bₜ := by
    change (∫ t in (0 : ℝ)..L, Real.exp (2*variationalProfile (r*t))) = _
    rw [intervalIntegral.integral_comp_mul_left (fun t => Real.exp (2*variationalProfile t))
      hr.ne', mul_zero, smul_eq_mul]
  have hE : K/2 + 2*Real.pi^2*B = lengthVariationalConstant := by
    rw [← variationalProfile_energy, integral_add (variationalProfile_deriv_sq_integrable.div_const 2)
      (variationalProfile_exp_two_integrable.const_mul (2*Real.pi^2)), integral_div, integral_const_mul]
  calc
    a * suppressiveEnergy L a f = κ*Kₜ/2 + (2*Real.pi^2/κ)*Bₜ := by
      rw [suppressiveEnergy, hK, hB]
      dsimp only [r]
      field_simp
    _ ≤ κ*K/2 + (2*Real.pi^2/κ)*B := by gcongr
    _ ≤ (K/2 + 2*Real.pi^2*B)/κ := by
      apply (le_div_iff₀ hκ).2
      have hκ₂ : κ^2 ≤ 1 := pow_le_one₀ hκ.le hκ₁
      rw [show (κ*K/2 + (2*Real.pi^2/κ)*B)*κ = κ^2*(K/2)+2*Real.pi^2*B by field_simp]
      exact add_le_add (mul_le_of_le_one_left (show 0 ≤ K/2 by positivity) hκ₂) le_rfl
    _ = _ := by rw [hE]

private theorem recovery_family {L q : ℝ} (hL : 0 < L) (hq : 0 < q) (hq' : q < 1) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ f, FiniteAreaCompetitor L a f ∧
      a * suppressiveEnergy L a f ≤ lengthVariationalConstant / q := by
  have hTime : Tendsto (fun a : ℝ => q/a*L) (𝓝[>] 0) atTop := by
    refine ((tendsto_const_mul_atTop_of_pos (mul_pos hq hL)).mpr tendsto_inv_nhdsGT_zero).congr ?_
    intro a
    simp only [div_eq_mul_inv]
    ring
  have hMeasure := (variationalProfile_area_tendsto.comp hTime).eventually (lt_mem_nhds hq')
  filter_upwards [self_mem_nhdsWithin, hMeasure] with a ha h 
  let G := fun κ : ℝ => κ - ∫ t in (0 : ℝ)..(κ/a*L), Real.exp (variationalProfile t)
  have ha₀ : 0 < a := ha
  have hG : ContinuousOn G (Icc q 1) := by
    apply continuousOn_id.sub
    exact variationalProfile_partial_area_continuousOn.comp (by fun_prop)
      (fun κ hκ => mul_nonneg (div_nonneg (hq.le.trans hκ.1) ha₀.le) hL.le)
  have hqG : G q ≤ 0 := by
    change q < (∫ t in (0 : ℝ)..(q/a*L), Real.exp (variationalProfile t)) at h
    exact sub_nonpos.mpr h.le
  have hOneG : 0 ≤ G 1 := by
    apply sub_nonneg.mpr
    have hA := intervalIntegral_le_halfLineIntegral (mul_nonneg (div_nonneg zero_le_one ha₀.le) hL.le)
      variationalProfile_area_integrable (fun t => (Real.exp_pos _).le)
    rwa [variationalProfile_area] at hA
  obtain ⟨κ,hκ,hκG⟩ := intermediate_value_Icc hq'.le hG (show 0 ∈ Icc (G q) (G 1) from ⟨hqG,hOneG⟩)
  have hκ₀ : 0 < κ := hq.trans_le hκ.1
  unfold G at hκG
  obtain ⟨f,hf,hBound⟩ := rescaled_candidate hL ha₀ hκ₀ hκ.2 (sub_eq_zero.mp hκG).symm
  exact ⟨f,hf,hBound.trans (div_le_div_of_nonneg_left lengthVariationalConstant_pos.le hq hκ.1)⟩

theorem variationalLimit {L : ℝ} (hL : 0 < L) : VariationalLimit L := by
  unfold VariationalLimit
  let c := lengthVariationalConstant
  have hc : 0 < c := lengthVariationalConstant_pos
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    let ε := (c-b)/2
    have hε : 0 < ε := by dsimp only [ε]; exact div_pos (sub_pos.2 hb) two_pos
    obtain ⟨δ,hδ,hPotential⟩ := variationalPotential_eventually_small ε hε
    have hSmall : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < L*δ :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (mul_pos hL hδ))
    have hRecovery := recovery_family (q := (1/2 : ℝ)) hL (by norm_num) (by norm_num)
    filter_upwards [self_mem_nhdsWithin, hSmall, hRecovery] with a ha hA hRec
    have ha₀ : 0 < a := ha
    have hδa : a/L < δ := (div_lt_iff₀ hL).2 (by linarith)
    have hNonempty : {e | ∃ f, FiniteAreaCompetitor L a f ∧ e = suppressiveEnergy L a f}.Nonempty := by
      obtain ⟨f,hf,_⟩ := hRec
      exact ⟨suppressiveEnergy L a f, f, hf, rfl⟩
    have hInf : (c-ε)/a ≤ JSup L a := by
      apply le_csInf hNonempty
      rintro e ⟨f,hf,rfl⟩
      obtain ⟨t,ht,hExp⟩ := average_area_point hL hf
      have hPot := hPotential (f t) (hExp.trans_lt hδa)
      have hLBound := finite_variational_lower hL ha₀ hf ht
      rw [div_le_iff₀ ha₀, mul_comm]
      change c - variationalPotential (f t) ≤ _ at hLBound
      linarith
    have h := (div_le_iff₀ ha₀).1 hInf
    change b < a * JSup L a
    dsimp only [ε] at h
    linarith
  · intro b hb
    have hb₀ : 0 < b := hc.trans hb
    let q := (c/b + 1)/2
    have hq : 0 < q := by dsimp only [q]; positivity
    have hRatio : c/b < 1 := (div_lt_one hb₀).2 hb
    have hq₁ : q < 1 := by dsimp only [q]; linarith
    have hqBound : c/q < b := by
      have h : c/b < q := by dsimp only [q]; linarith
      rw [div_lt_iff₀ hb₀] at h
      exact (div_lt_iff₀ hq).2 (by linarith)
    filter_upwards [self_mem_nhdsWithin, recovery_family hL hq hq₁] with a ha hRec
    obtain ⟨f,hf,hBound⟩ := hRec
    have hBdd : BddBelow {e | ∃ g, FiniteAreaCompetitor L a g ∧ e = suppressiveEnergy L a g} := by
      refine ⟨0, ?_⟩
      rintro e ⟨g,hg,rfl⟩
      exact suppressiveEnergy_nonneg hL.le g
    have hInf : JSup L a ≤ suppressiveEnergy L a f := csInf_le hBdd ⟨f,hf,rfl⟩
    exact ((mul_le_mul_of_nonneg_left hInf (show 0 < a from ha).le).trans hBound).trans_lt hqBound

end KPZJT.Geometry
