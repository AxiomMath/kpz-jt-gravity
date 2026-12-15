import KPZJT.Proofs.GeometryVariationalProfile

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace KPZJT.Geometry

def variationalForce (z : ℝ) : ℝ :=
  2*Real.exp (z/2) * Real.sqrt (variationalK^2 + Real.pi^2 * Real.exp z)

private def potentialInRoot (x : ℝ) : ℝ :=
  4 * ∫ r in (0 : ℝ)..x, Real.sqrt (variationalK^2 + Real.pi^2*r^2)

def variationalPotential (z : ℝ) : ℝ := potentialInRoot (Real.exp (z/2))

private theorem potentialInRoot_hasDerivAt (x : ℝ) :
    HasDerivAt potentialInRoot (4*Real.sqrt (variationalK^2 + Real.pi^2*x^2)) x := by
  have h : Continuous (fun r => Real.sqrt (variationalK^2 + Real.pi^2*r^2)) := by fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 x)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).const_mul 4

private theorem exp_half_sq (z : ℝ) : Real.exp (z/2)^2 = Real.exp z := by
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

private theorem variationalPotential_hasDerivAt (z : ℝ) :
    HasDerivAt variationalPotential (variationalForce z) z := by
  have he := ((hasDerivAt_id z).div_const 2).exp
  have h := (potentialInRoot_hasDerivAt (Real.exp (z/2))).comp z he
  convert h using 1
  · rfl
  · simp only [id_eq, variationalForce, exp_half_sq]
    ring

private theorem variationalPotential_contDiff : ContDiff ℝ 1 variationalPotential := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun z => (variationalPotential_hasDerivAt z).differentiableAt, ?_⟩
  rw [show deriv variationalPotential = variationalForce from
    funext fun z => (variationalPotential_hasDerivAt z).deriv]
  unfold variationalForce
  fun_prop

theorem ac_comp_of_contDiff {a b : ℝ} {f g : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : ContDiff ℝ 1 g) :
    AbsolutelyContinuousOnInterval (g ∘ f) a b := by
  obtain ⟨M,hM⟩ := hf.exists_bound
  obtain ⟨K,hK⟩ := (hg.contDiffOn (s := Icc (-M) M)).exists_lipschitzOnWith
    (by decide) (convex_Icc _ _) isCompact_Icc
  exact hK.comp_absolutelyContinuousOnInterval (fun t ht =>
    abs_le.mp (by simpa only [← Real.norm_eq_abs] using hM t ht)) hf

theorem variationalForce_pos (z : ℝ) : 0 < variationalForce z := by
  have := variationalK_pos
  unfold variationalForce
  positivity

theorem variationalForce_sq (z : ℝ) :
    variationalForce z ^ 2 =
      4*variationalK^2 * Real.exp z + 4*Real.pi^2 * Real.exp (2*z) := by
  rw [variationalForce, mul_pow, mul_pow, exp_half_sq, Real.sq_sqrt (by positivity)]
  rw [two_mul, Real.exp_add]
  ring

theorem variationalPotential_eventually_small (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ z, Real.exp z < δ → variationalPotential z < ε := by
  have hCont : ContinuousAt potentialInRoot 0 := (potentialInRoot_hasDerivAt 0).continuousAt
  have hzero : potentialInRoot 0 = 0 := by simp [potentialInRoot]
  obtain ⟨δ,hδ,hBound⟩ := Metric.continuousAt_iff.mp hCont ε hε
  refine ⟨δ^2, sq_pos_of_pos hδ, fun z hz => ?_⟩
  have hExp : Real.exp (z/2) < δ := by
    rw [← exp_half_sq z] at hz
    nlinarith [Real.exp_pos (z/2)]
  have hb := hBound (x := Real.exp (z/2)) (by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos (z/2))] using hExp)
  rw [hzero, Real.dist_eq, sub_zero] at hb
  exact (le_abs_self _).trans_lt hb

def variationalEnergyDensity (a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  a * deriv f t ^ 2 / 2 + (2*Real.pi^2/a) * Real.exp (2*f t)

def variationalDefect (a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (a * deriv f t + variationalForce (f t))^2 / (2*a)

private theorem variationalDefect_pointwise {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) (t : ℝ) :
    variationalDefect a f t = variationalEnergyDensity a f t +
      (2*variationalK^2/a) * Real.exp (f t) + variationalForce (f t) * deriv f t := by
  unfold variationalDefect variationalEnergyDensity
  rw [add_sq, variationalForce_sq]
  field_simp
  ring

theorem variationalCalibration {a T : ℝ} (ha : 0 < a) (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 T)
    (hf₂ : IntervalIntegrable (fun t => (deriv f t)^2) volume 0 T) :
    IntervalIntegrable (variationalDefect a f) volume 0 T ∧
    (∫ t in (0 : ℝ)..T, variationalDefect a f t) =
      (∫ t in (0 : ℝ)..T, variationalEnergyDensity a f t) +
        (2*variationalK^2/a) * (∫ t in (0 : ℝ)..T, Real.exp (f t)) +
        (variationalPotential (f T) - variationalPotential (f 0)) := by
  let E := variationalEnergyDensity a f
  let R := fun t => (2*variationalK^2/a) * Real.exp (f t)
  let F := variationalPotential ∘ f
  have hF : AbsolutelyContinuousOnInterval F 0 T := ac_comp_of_contDiff hf variationalPotential_contDiff
  have hE : IntervalIntegrable E volume 0 T := by
    have hc := Real.continuous_exp.continuousOn.comp
      (hf.continuousOn.const_mul 2) (mapsTo_univ _ _)
    exact ((hf₂.const_mul a).div_const 2).add (hc.intervalIntegrable.const_mul _)
  have hR : IntervalIntegrable R volume 0 T :=
    ((Real.continuous_exp.continuousOn.comp hf.continuousOn (mapsTo_univ _ _)).intervalIntegrable).const_mul _
  have hD : (fun t => E t + R t + deriv F t) =ᵐ[volume.restrict (uIoc 0 T)]
      variationalDefect a f := by
    rw [uIoc_of_le hT]
    apply (ae_restrict_iff' measurableSet_Ioc).2
    filter_upwards [hf.ae_differentiableAt] with t hd ht
    have hdf := (hd (by rw [uIcc_of_le hT]; exact Ioc_subset_Icc_self ht)).hasDerivAt
    have he : deriv F t = variationalForce (f t) * deriv f t :=
      ((variationalPotential_hasDerivAt (f t)).comp t hdf).deriv
    change E t + R t + deriv F t = variationalDefect a f t
    rw [he, variationalDefect_pointwise ha]
  refine ⟨((hE.add hR).add hF.intervalIntegrable_deriv).congr_ae hD, ?_⟩
  rw [← intervalIntegral.integral_congr_ae_restrict hD, intervalIntegral.integral_add
    (hE.add hR) hF.intervalIntegrable_deriv, intervalIntegral.integral_add hE hR,
    hF.integral_deriv_eq_sub]
  change _ + (∫ t in (0 : ℝ)..T, (2*variationalK^2/a) * Real.exp (f t)) + _ = _
  rw [intervalIntegral.integral_const_mul]
  rfl

theorem intervalIntegral_le_halfLineIntegral {f : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hi : IntegrableOn f (Ici 0)) (hn : ∀ t, 0 ≤ f t) :
    (∫ t in (0 : ℝ)..T, f t) ≤ ∫ t in Ici (0 : ℝ), f t := by
  rw [intervalIntegral.integral_of_le hT]
  exact setIntegral_mono_set hi (ae_of_all _ hn) (Eventually.of_forall
    fun t (ht : t ∈ Ioc 0 T) => ht.1.le)

theorem variationalEnergyDensity_nonneg {a : ℝ} (ha : 0 ≤ a) (f : ℝ → ℝ) (t : ℝ) :
    0 ≤ variationalEnergyDensity a f t := by
  unfold variationalEnergyDensity
  positivity

theorem variationalDefect_nonneg {a : ℝ} (ha : 0 ≤ a) (f : ℝ → ℝ) (t : ℝ) :
    0 ≤ variationalDefect a f t := by
  unfold variationalDefect
  positivity

private theorem candidateDefect_zero {t : ℝ} (ht : 0 ≤ t) :
    variationalDefect 1 variationalProfile t = 0 := by
  have hn : 0 ≤ -deriv variationalProfile t := by
    rw [(variationalProfile_hasDerivAt ht).deriv]
    exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (variationalSlope_pos ht).le)
      (variationalPolynomial_pos ht).le)
  have he : -(deriv variationalProfile t) = variationalForce (variationalProfile t) := by
    rw [← sq_eq_sq₀ hn (variationalForce_pos _).le,
      neg_sq, variationalProfile_deriv_sq ht, variationalForce_sq]
  unfold variationalDefect
  rw [one_mul, ← he, add_neg_cancel, zero_pow two_ne_zero, zero_div]

private theorem candidatePotential_tendsto :
    Tendsto (fun t => variationalPotential (variationalProfile t)) atTop (𝓝 0) := by
  have hExp : Tendsto (fun t => Real.exp (variationalProfile t / 2)) atTop (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp variationalProfile_exp_tendsto_zero
    rw [Real.sqrt_zero] at h
    apply h.congr
    intro t
    change Real.sqrt (Real.exp (variationalProfile t)) = Real.exp (variationalProfile t / 2)
    rw [← exp_half_sq, Real.sqrt_sq (Real.exp_pos _).le]
  have h := (potentialInRoot_hasDerivAt 0).continuousAt.tendsto.comp hExp
  rw [show potentialInRoot 0 = 0 by simp [potentialInRoot]] at h
  exact h

set_option maxHeartbeats 900000 in
theorem variationalPotential_zero :
    variationalPotential 0 = lengthVariationalConstant + 2*variationalK^2 := by
  let E := variationalEnergyDensity 1 variationalProfile
  have hEa : IntegrableOn E (Ici 0) :=
    ((variationalProfile_deriv_sq_integrable.const_mul 1).div_const 2).add
      (variationalProfile_exp_two_integrable.const_mul (2*Real.pi^2/1))
  have hEnergy : (∫ t in Ici (0 : ℝ), E t) = lengthVariationalConstant := by
    simpa only [E, variationalEnergyDensity, one_mul, div_one] using variationalProfile_energy
  have hLimit := intervalIntegral_tendsto_integral_Ioi 0 (hEa.mono_set Ioi_subset_Ici_self)
    (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
  rw [← integral_Ici_eq_integral_Ioi, hEnergy] at hLimit
  have hTotal := (hLimit.add (variationalProfile_area_tendsto.const_mul
    (2*variationalK^2/1))).add candidatePotential_tendsto
  have hConst : Tendsto (fun _ : ℝ => variationalPotential 0) atTop
      (𝓝 (lengthVariationalConstant + (2*variationalK^2/1)*1 + 0)) := by
    refine hTotal.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have hSubset : uIcc 0 T ⊆ Ici (0 : ℝ) := by
      rw [uIcc_of_le hT]
      exact Icc_subset_Ici_self
    have hAC := ((variationalProfile_contDiffOn 1).mono hSubset).absolutelyContinuousOnInterval
    have hS : IntervalIntegrable (fun t => deriv variationalProfile t ^ 2) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
        (variationalProfile_deriv_sq_integrable.mono_set (Ioc_subset_Icc_self.trans Icc_subset_Ici_self))
    have hCal := (variationalCalibration zero_lt_one hT hAC hS).2
    have hZero : (∫ t in (0 : ℝ)..T, variationalDefect 1 variationalProfile t) = 0 := by
      calc
        _ = ∫ _ in (0 : ℝ)..T, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le hT] at ht
          exact candidateDefect_zero ht.1
        _ = _ := intervalIntegral.integral_zero
    rw [hZero, variationalProfile_zero] at hCal
    change (∫ t in (0 : ℝ)..T, E t) + (2*variationalK^2/1) *
      (∫ t in (0 : ℝ)..T, Real.exp (variationalProfile t)) + variationalPotential (variationalProfile T) = _
    change 0 = (∫ t in (0 : ℝ)..T, E t) + (2*variationalK^2/1) *
      (∫ t in (0 : ℝ)..T, Real.exp (variationalProfile t)) +
      (variationalPotential (variationalProfile T) - variationalPotential 0) at hCal
    linarith
  simpa only [div_one, mul_one, add_zero] using tendsto_nhds_unique tendsto_const_nhds hConst

end KPZJT.Geometry
