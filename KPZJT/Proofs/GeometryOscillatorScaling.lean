import KPZJT.Proofs.GeometryOscillatorLaw

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace KPZJT.Geometry

/-- The oscillator joint density of the standard Brownian exponential area and endpoint. -/
def standardOscillatorDensity (time frequency : ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 < p.1 then
    frequency / Real.sinh (frequency * p.1) *
      Real.exp (-frequency / 2 * (Real.cosh (frequency * p.1) /
        Real.sinh (frequency * p.1)) * (1 + Real.exp (2 * p.2))) *
      hartmanWatson (frequency * Real.exp p.2 / Real.sinh (frequency * p.1)) time
  else 0

/-- The law of the standard Brownian area and endpoint with the quadratic oscillator weight. -/
def StandardOscillatorAreaEndpointLaw (time frequency : ℝ) : Prop :=
  ((wienerLaw time 1).withDensity (fun η => ENNReal.ofReal
    (Real.exp (-frequency^2 / 2 * quadraticArea time ((2 : ℝ) • η))))).map
    (fun η => (pathArea time ((2 : ℝ) • η), pathEnd η)) =
  (volume.prod volume).withDensity (fun p => ENNReal.ofReal (standardOscillatorDensity time frequency p))

private theorem measurable_standardOscillatorDensity (time frequency : ℝ) :
    Measurable (standardOscillatorDensity time frequency) := by
  have hH : Measurable (fun p : ℝ × ℝ => hartmanWatson
      (frequency * Real.exp p.2 / Real.sinh (frequency * p.1)) time) :=
    (measurable_hartmanWatson time).comp (by fun_prop)
  unfold standardOscillatorDensity
  exact (Measurable.mul (by fun_prop) hH).ite (measurableSet_lt measurable_const measurable_fst)
    measurable_const

theorem map_density_prod_scaling {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {f : ℝ × ℝ → ℝ}
    (hf : Measurable f) :
    ((volume.prod volume).withDensity (fun p => ENNReal.ofReal (f p))).map
      (fun p : ℝ × ℝ => (c * p.1, d * p.2)) =
    (volume.prod volume).withDensity (fun p => ENNReal.ofReal (f (p.1 / c, p.2 / d) / (c*d))) := by
  let S : ℝ × ℝ → ℝ × ℝ := fun p => (c * p.1, d * p.2)
  let R : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 / c, p.2 / d)
  let g : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (f (R p))
  have hS : Measurable S := by dsimp only [S]; fun_prop
  have hR : Measurable R := by dsimp only [R]; fun_prop
  have hg : Measurable g := (hf.comp hR).ennreal_ofReal
  have hSR (p : ℝ × ℝ) : R (S p) = p := by
    apply Prod.ext
    · exact mul_div_cancel_left₀ _ hc.ne'
    · exact mul_div_cancel_left₀ _ hd.ne'
  have hVol : (volume.prod volume).map S = ENNReal.ofReal ((c*d)⁻¹) • (volume.prod volume) := by
    have hm (k : ℝ) : Measurable (fun a : ℝ => k*a) := measurable_const.mul measurable_id
    change (volume.prod volume).map (Prod.map (fun a => c*a) (fun b => d*b)) = _
    rw [← Measure.map_prod_map _ _ (hm c) (hm d), Real.map_volume_mul_left hc.ne',
      Real.map_volume_mul_left hd.ne', abs_of_nonneg (inv_nonneg.mpr hc.le),
      abs_of_nonneg (inv_nonneg.mpr hd.le), Measure.prod_smul_left, Measure.prod_smul_right,
      smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), mul_inv]
  rw [map_withDensity_of_ae_eq hS hg (ae_of_all _ fun p => by simp only [g,hSR]),
    hVol, withDensity_smul_measure, ← withDensity_smul _ hg]
  congr 1
  funext p
  change ENNReal.ofReal (c*d)⁻¹ * ENNReal.ofReal (f (R p)) = _
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_nonneg hc.le hd.le))]
  congr 1
  exact mul_comm _ _

private theorem physicalOscillatorDensity_eq {L variance frequency : ℝ} (hv : 0 < variance)
    (p : ℝ × ℝ) :
    standardOscillatorDensity (lengthTau L variance) (4 * frequency / variance)
      (p.1 / (4 / variance), p.2 / 2) / ((4 / variance) * 2) =
    oscillatorAreaEndpointDensity L variance frequency p := by
  have hc : 0 < 4 / variance := div_pos (by norm_num) hv
  have hh : 0 < p.1 / (4 / variance) ↔ 0 < p.1 := div_pos_iff_of_pos_right hc
  by_cases hp : 0 < p.1
  · have harg : (4 * frequency / variance) * (p.1 / (4 / variance)) = frequency * p.1 := by
      field_simp [hv.ne']
    have hExp : 2 * (p.2 / 2) = p.2 := by ring
    have hC : -(4 * frequency / variance) / 2 * (Real.cosh (frequency*p.1) /
        Real.sinh (frequency*p.1)) = -2 * frequency * (Real.cosh (frequency*p.1) /
        Real.sinh (frequency*p.1)) / variance := by ring
    have hR : (4 * frequency / variance) * Real.exp (p.2 / 2) / Real.sinh (frequency * p.1) =
        4 * frequency * Real.exp (p.2 / 2) / (variance * Real.sinh (frequency * p.1)) := by ring
    simp only [standardOscillatorDensity, oscillatorAreaEndpointDensity,
      ite_eq_left (hh.mpr hp), ite_eq_left hp, harg,hExp,hC,hR]
    field_simp [hv.ne']
  · simp [standardOscillatorDensity, oscillatorAreaEndpointDensity, hp, hh]

set_option maxHeartbeats 850000 in
/-- Brownian scaling and the two-variable Lebesgue change of variables carry the standard
oscillator law to any interval length and variance. -/
theorem oscillatorAreaEndpointLaw_of_standard {L variance : ℝ} (hL : 0 < L)
    (hv : 0 < variance)
    (hStd : ∀ frequency > 0, StandardOscillatorAreaEndpointLaw (lengthTau L variance) frequency) :
    OscillatorAreaEndpointLaw L variance := by
  intro frequency hfrequency
  let t := lengthTau L variance
  let c := 4 / variance
  let ω := 4 * frequency / variance
  have hc : 0 < c := div_pos (by norm_num) hv
  have hω : 0 < ω := div_pos (mul_pos (by norm_num) hfrequency) hv
  have hLT : c * t = L := by
    dsimp only [c,t,lengthTau]
    field_simp [hv.ne']
  let T : Profile → Profile := fun η => (2 : ℝ) • η
  let P : Profile → ℝ × ℝ := fun η => (pathArea L η, pathEnd η)
  let Q : Profile → ℝ × ℝ := fun η => (pathArea t (T η), pathEnd η)
  let S : ℝ × ℝ → ℝ × ℝ := fun p => (c * p.1, 2 * p.2)
  let f : Profile → ℝ≥0∞ := fun η => ENNReal.ofReal (oscillatorPathWeight L variance frequency η)
  let g : Profile → ℝ≥0∞ := fun η => ENNReal.ofReal
    (Real.exp (-ω^2 / 2 * quadraticArea t (T η)))
  have hT : Measurable T := measurable_const_smul _
  have hP : Measurable P := (continuous_pathArea L).measurable.prodMk
    (continuous_eval_const 1).measurable
  have hQ : Measurable Q := ((continuous_pathArea t).measurable.comp hT).prodMk
    (continuous_eval_const 1).measurable
  have hS : Measurable S := by dsimp only [S]; fun_prop
  have hf : Measurable f := by
    have hB := continuous_quadraticArea L
    dsimp only [f,oscillatorPathWeight]
    fun_prop
  have hTw : (wienerLaw t 1).map T = wienerLaw L variance := by
    simp only [T,wienerLaw,wienerMeasure_map_smul]
    congr 2
    apply NNReal.eq
    simp only [NNReal.coe_mul, Real.coe_toNNReal _ (show 0 ≤ (2 : ℝ)^2 by positivity), one_mul]
    have ht : 0 ≤ t := by dsimp only [t,lengthTau]; positivity
    rw [Real.coe_toNNReal _ ht, Real.coe_toNNReal _ (mul_nonneg hv.le hL.le)]
    dsimp only [t,lengthTau]
    ring
  have hArea (η : Profile) : pathArea L η = c * pathArea t η := by
    rw [pathArea, pathArea, ← mul_assoc, hLT]
  have hQuad (η : Profile) : quadraticArea L η = c * quadraticArea t η := by
    simp only [quadraticArea, quadraticAreaAt, ← mul_assoc, hLT]
  have hObs : P ∘ T = S ∘ Q := by
    funext η
    exact Prod.ext (hArea (T η)) rfl
  have hTilt (η : Profile) : g η = f (T η) := by
    dsimp only [f,g,oscillatorPathWeight,ω]
    rw [hQuad]
    congr 2
    dsimp only [c]
    ring
  have hWeighted : (((wienerLaw t 1).withDensity g).map T) =
      (wienerLaw L variance).withDensity f := by
    rw [map_withDensity_of_ae_eq hT hf (ae_of_all _ hTilt), hTw]
  have hLaw := hStd ω hω
  change ((wienerLaw t 1).withDensity g).map Q = _ at hLaw
  change ((wienerLaw L variance).withDensity f).map P = _
  rw [← hWeighted, Measure.map_map hP hT, hObs, ← Measure.map_map hS hQ, hLaw,
    map_density_prod_scaling hc two_pos (measurable_standardOscillatorDensity t ω)]
  congr 1
  funext p
  exact congrArg ENNReal.ofReal (physicalOscillatorDensity_eq hv p)

end KPZJT.Geometry
