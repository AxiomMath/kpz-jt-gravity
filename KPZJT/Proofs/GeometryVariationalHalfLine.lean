import KPZJT.Proofs.GeometryVariationalCalibration

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace KPZJT.Geometry

private theorem halfLine_exists_small {f : ℝ → ℝ}
    (hi : IntegrableOn (fun t => Real.exp (f t)) (Ici 0)) {T δ : ℝ}
    (hT : 0 ≤ T) (hδ : 0 < δ) : ∃ t ≥ T, Real.exp (f t) < δ := by
  by_contra! h
  have hsub : Ioi T ⊆ Ici (0 : ℝ) := fun t ht => hT.trans ht.le
  have hc : IntegrableOn (fun _ : ℝ => δ) (Ioi T) :=
    (hi.mono_set hsub).mono' (aestronglyMeasurable_const)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
        rw [Real.norm_of_nonneg hδ.le]
        exact h t ht.le)
  have hp := (integrableOn_const_iff (C := δ)).mp hc
  simp [hδ.ne', Real.volume_Ioi] at hp

private theorem halfLine_defect_bound {f : ℝ → ℝ} (hf₀ : f 0 = 0)
    (hfAC : ∀ T ≥ 0, AbsolutelyContinuousOnInterval f 0 T)
    (hf₂ : IntegrableOn (fun t => deriv f t ^ 2) (Ici 0))
    (hfA : IntegrableOn (fun t => Real.exp (f t)) (Ici 0))
    (hfB : IntegrableOn (fun t => Real.exp (2*f t)) (Ici 0))
    (hArea : (∫ t in Ici (0 : ℝ), Real.exp (f t)) = 1)
    {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, variationalDefect 1 f t) ≤
      (∫ t in Ici (0 : ℝ), variationalEnergyDensity 1 f t) - lengthVariationalConstant := by
  let E := variationalEnergyDensity 1 f
  have hE : IntegrableOn E (Ici 0) := ((hf₂.const_mul 1).div_const 2).add
    (hfB.const_mul (2*Real.pi^2/1))
  by_contra! h
  let ε := (∫ t in (0 : ℝ)..T, variationalDefect 1 f t) -
    ((∫ t in Ici (0 : ℝ), E t) - lengthVariationalConstant)
  have hε : 0 < ε := sub_pos.mpr h
  obtain ⟨δ,hδ,hPotential⟩ := variationalPotential_eventually_small ε hε
  obtain ⟨S,hSₜ,hSδ⟩ := halfLine_exists_small hfA hT hδ
  have hS := hT.trans hSₜ
  have hfS₂ : IntervalIntegrable (fun t => deriv f t ^ 2) volume 0 S :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hS).2
      (hf₂.mono_set (Ioc_subset_Icc_self.trans Icc_subset_Ici_self))
  obtain ⟨hDInt,hCal⟩ := variationalCalibration zero_lt_one hS (hfAC S hS) hfS₂
  have hd := intervalIntegral.integral_mono_interval le_rfl hT hSₜ
    (ae_of_all _ (variationalDefect_nonneg zero_le_one f)) hDInt
  have hEbound := intervalIntegral_le_halfLineIntegral hS hE (variationalEnergyDensity_nonneg zero_le_one f)
  have hAbound := intervalIntegral_le_halfLineIntegral hS hfA (fun t => (Real.exp_pos _).le)
  rw [hArea] at hAbound
  have hA' : (2*variationalK^2/1) * (∫ t in (0 : ℝ)..S, Real.exp (f t)) ≤ 2*variationalK^2 := by
    rw [div_one]
    exact (mul_le_mul_of_nonneg_left hAbound (by positivity)).trans_eq (mul_one _)
  rw [hf₀, variationalPotential_zero] at hCal
  have hPot := hPotential (f S) hSδ
  dsimp only [ε] at hPot
  linarith

private def comparisonCoordinate (z : ℝ) : ℝ :=
  Real.sqrt (variationalK^2 * Real.exp (-z) + Real.pi^2)

private theorem comparisonCoordinate_pos (z : ℝ) : 0 < comparisonCoordinate z := by
  have := Real.pi_pos
  unfold comparisonCoordinate
  positivity

private theorem comparisonCoordinate_sq (z : ℝ) :
    comparisonCoordinate z ^ 2 = variationalK^2 * Real.exp (-z) + Real.pi^2 :=
  Real.sq_sqrt (by positivity)

private theorem comparisonCoordinate_hasDerivAt (z : ℝ) :
    HasDerivAt comparisonCoordinate
      (-(variationalK^2 * Real.exp (-z)) / (2 * comparisonCoordinate z)) z := by
  have h : 0 < variationalK^2 * Real.exp (-z) + Real.pi^2 := by positivity
  have hd := (((hasDerivAt_id z).neg.exp).const_mul (variationalK^2)).add_const (Real.pi^2)
  have hs := (Real.hasDerivAt_sqrt h.ne').comp z hd
  convert hs using 1
  · rfl
  · simp only [id_eq, Pi.neg_apply, mul_neg, mul_one, comparisonCoordinate]
    ring

private theorem comparisonCoordinate_contDiff : ContDiff ℝ 1 comparisonCoordinate := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun z => (comparisonCoordinate_hasDerivAt z).differentiableAt, ?_⟩
  rw [show deriv comparisonCoordinate =
    (fun z => -(variationalK^2 * Real.exp (-z)) / (2 * comparisonCoordinate z)) from
      funext fun z => (comparisonCoordinate_hasDerivAt z).deriv]
  have hc : Continuous comparisonCoordinate := by unfold comparisonCoordinate; fun_prop
  exact (by fun_prop : Continuous (fun z => -(variationalK^2 * Real.exp (-z)))).div
    (hc.const_mul 2) (fun z => (mul_pos two_pos (comparisonCoordinate_pos z)).ne')

private theorem force_comparisonCoordinate (z : ℝ) :
    variationalForce z = 2 * Real.exp z * comparisonCoordinate z := by
  have hRight : 0 ≤ 2 * Real.exp z * comparisonCoordinate z := by
    have := comparisonCoordinate_pos z
    positivity
  rw [← sq_eq_sq₀ (variationalForce_pos z).le hRight, variationalForce_sq,
    mul_pow, mul_pow, comparisonCoordinate_sq, two_mul z, Real.exp_add, Real.exp_neg]
  field_simp [Real.exp_ne_zero z]
  norm_num

private theorem comparisonCoordinate_zero :
    comparisonCoordinate 0 = lengthVariationalConstant / 2 := by
  rw [← sq_eq_sq₀ (comparisonCoordinate_pos _).le (by
    have := lengthVariationalConstant_pos
    positivity), comparisonCoordinate_sq, neg_zero, Real.exp_zero, mul_one, div_pow,
    lengthVariationalConstant_sq]
  ring

private theorem comparisonCoordinate_flow {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf₀ : f 0 = 0) (hf : AbsolutelyContinuousOnInterval f 0 T)
    (hDeriv : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      deriv f t = -variationalForce (f t)) :
    f T = variationalProfile T := by
  let G := comparisonCoordinate ∘ f
  have hG : AbsolutelyContinuousOnInterval G 0 T := ac_comp_of_contDiff hf comparisonCoordinate_contDiff
  have hGderiv : (deriv G) =ᵐ[volume.restrict (Ioc 0 T)] fun _ => variationalK^2 := by
    change ∀ᵐ t ∂volume.restrict (Ioc 0 T), deriv G t = variationalK^2
    rw [ae_restrict_iff' measurableSet_Ioc] at hDeriv ⊢
    filter_upwards [hDeriv, hf.ae_differentiableAt] with t hForce hd ht
    have hfd := (hd (by rw [uIcc_of_le hT]; exact Ioc_subset_Icc_self ht)).hasDerivAt
    have hgd := ((comparisonCoordinate_hasDerivAt (f t)).comp t hfd).deriv
    change deriv G t = variationalK^2
    rw [hgd, hForce ht, force_comparisonCoordinate, Real.exp_neg]
    field_simp [Real.exp_ne_zero, (comparisonCoordinate_pos _).ne']
  have hFTC := hG.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hT, integral_congr_ae hGderiv,
    setIntegral_const, Real.volume_real_Ioc_of_le hT, sub_zero, smul_eq_mul] at hFTC
  have hGend : comparisonCoordinate (f T) = lengthVariationalConstant/2 + variationalK^2*T := by
    change T * variationalK^2 = comparisonCoordinate (f T) - comparisonCoordinate (f 0) at hFTC
    rw [hf₀, comparisonCoordinate_zero] at hFTC
    linarith
  have hExp : Real.exp (-f T) = variationalPolynomial T := by
    have hSq := congrArg (fun x : ℝ => x^2) hGend
    change comparisonCoordinate (f T)^2 = _ at hSq
    rw [comparisonCoordinate_sq] at hSq
    apply mul_left_cancel₀ (pow_ne_zero 2 variationalK_pos.ne')
    unfold variationalPolynomial
    calc
      variationalK^2 * Real.exp (-f T) = (lengthVariationalConstant/2 + variationalK^2*T)^2 -
          Real.pi^2 := by linarith [hSq]
      _ = _ := by
        rw [add_sq, div_pow, lengthVariationalConstant_sq]
        ring
  apply Real.exp_injective
  rw [variationalProfile_exp hT, ← hExp, Real.exp_neg, inv_inv]

theorem halfLineMinimum : HalfLineMinimum := by
  refine ⟨halfLineMinimizer_competitor, halfLineMinimizer_energy, ?_⟩
  intro f hf
  let F : ℝ → ℝ := fun t => f ⟨max 0 t, le_max_left 0 t⟩
  obtain ⟨h₀,hAC,h₂,hArea,hTherm,hA⟩ := hf
  have hBound (T : ℝ) (hT : 0 ≤ T) :
      (∫ t in (0 : ℝ)..T, variationalDefect 1 F t) ≤ halfLineEnergy f - lengthVariationalConstant := by
    simpa only [halfLineEnergy, variationalEnergyDensity, one_mul, div_one] using
      halfLine_defect_bound h₀ hAC h₂ hArea hTherm hA hT
  have hLower := hBound 0 le_rfl
  rw [intervalIntegral.integral_same, sub_nonneg] at hLower
  refine ⟨hLower, ?_⟩
  constructor
  · intro hEq
    funext t
    let T := t.val
    have hT : 0 ≤ T := t.property
    have hS : IntervalIntegrable (fun t => deriv F t ^ 2) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
        (h₂.mono_set (Ioc_subset_Icc_self.trans Icc_subset_Ici_self))
    have hInt := (variationalCalibration zero_lt_one hT (hAC T hT) hS).1
    have hDEq : (∫ t in Ioc 0 T, variationalDefect 1 F t) = 0 := by
      apply le_antisymm
      · simpa only [hEq, sub_self, intervalIntegral.integral_of_le hT] using hBound T hT
      · exact integral_nonneg (variationalDefect_nonneg zero_le_one F)
    have hDzero := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ (variationalDefect_nonneg zero_le_one F)) hInt.1).mp hDEq
    have hD : ∀ᵐ t ∂volume.restrict (Ioc 0 T), deriv F t = -variationalForce (F t) := by
      filter_upwards [hDzero] with x hx
      change (1 * deriv F x + variationalForce (F x))^2 / (2 * 1) = 0 at hx
      rw [one_mul, mul_one, div_eq_zero_iff] at hx
      have hsq := hx.resolve_right two_ne_zero
      exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hsq)
    have hF := comparisonCoordinate_flow hT h₀ (hAC T hT) hD
    change f t = variationalProfile T
    have hFT : F T = f t := by
      unfold F
      rw [show (⟨max 0 T, le_max_left 0 T⟩ : Ici (0 : ℝ)) = t from
        Subtype.ext (max_eq_right hT)]
    exact hFT.symm.trans hF
  · intro h
    exact h.symm ▸ halfLineMinimizer_energy

end KPZJT.Geometry
