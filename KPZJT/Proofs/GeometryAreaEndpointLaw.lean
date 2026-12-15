import KPZJT.Proofs.GeometryOscillatorIdentification

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace KPZJT.Geometry

/-- The joint density of the standard Brownian exponential area and endpoint. -/
def standardAreaEndpointDensity (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 < p.1 then
    p.1⁻¹ * Real.exp (-(1+Real.exp (2*p.2))/(2*p.1)) *
      hartmanWatson (Real.exp p.2/p.1) t
  else 0

theorem measurable_standardAreaEndpointDensity (t : ℝ) : Measurable (standardAreaEndpointDensity t) := by
  have hHW := (measurable_hartmanWatson t).comp
    (show Measurable (fun p : ℝ × ℝ => Real.exp p.2/p.1) by fun_prop)
  unfold standardAreaEndpointDensity
  exact (Measurable.mul (by fun_prop) hHW).ite
    (measurableSet_lt measurable_const measurable_fst) measurable_const

private theorem tendsto_frequency_div_sinh {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ω : ℝ => ω / Real.sinh (ω*a)) (𝓝[>] 0) (𝓝 a⁻¹) := by
  have hD : HasDerivAt (fun ω : ℝ => Real.sinh (ω*a)) a 0 := by
    have h := (Real.hasDerivAt_sinh ((0 : ℝ)*a)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).mul_const a)
    simpa only [zero_mul,Real.cosh_zero,one_mul,Function.comp_def,id_eq] using h
  have hSlope : Tendsto (fun ω : ℝ => Real.sinh (ω*a)/ω) (𝓝[>] 0) (𝓝 a) := by
    simpa only [zero_add,zero_mul,Real.sinh_zero,sub_zero,smul_eq_mul,div_eq_inv_mul] using
      hD.tendsto_slope_zero_right
  simpa only [inv_div] using hSlope.inv₀ ha.ne'

set_option maxHeartbeats 750000 in
theorem tendsto_standardOscillatorDensity_zero {t : ℝ} (ht : 0 < t) (p : ℝ × ℝ) :
    Tendsto (fun ω => standardOscillatorDensity t ω p) (𝓝[>] 0) (𝓝 (standardAreaEndpointDensity t p)) := by
  by_cases hp : 0 < p.1
  · let A := fun ω : ℝ => ω / Real.sinh (ω*p.1)
    have hA := tendsto_frequency_div_sinh hp
    have hC : Tendsto (fun ω : ℝ => Real.cosh (ω*p.1)) (𝓝[>] 0) (𝓝 1) := by
      have h : Continuous (fun ω : ℝ => Real.cosh (ω*p.1)) := by fun_prop
      simpa only [zero_mul,Real.cosh_zero] using
        (h.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have hR : Tendsto (fun ω => A ω * Real.exp p.2) (𝓝[>] 0) (𝓝 (Real.exp p.2/p.1)) := by
      have h := hA.mul (tendsto_const_nhds (x := Real.exp p.2))
      simpa only [A,div_eq_inv_mul] using h
    have hHW : Tendsto (fun ω => hartmanWatson (A ω * Real.exp p.2) t) (𝓝[>] 0)
        (𝓝 (hartmanWatson (Real.exp p.2/p.1) t)) := by
      have hCont : ContinuousAt (fun r => hartmanWatson r t) (Real.exp p.2/p.1) :=
        (continuousOn_hartmanWatson ht).continuousAt (Ici_mem_nhds (div_pos (Real.exp_pos p.2) hp))
      exact hCont.tendsto.comp hR
    have hExp : Tendsto (fun ω => Real.exp (-(A ω*Real.cosh (ω*p.1)) * ((1+Real.exp (2*p.2))/2)))
        (𝓝[>] 0) (𝓝 (Real.exp (-(1+Real.exp (2*p.2))/(2*p.1)))) := by
      have h := ((hA.mul hC).neg.mul (tendsto_const_nhds (x := (1+Real.exp (2*p.2))/2))).rexp
      have hExpArg : -(p.1⁻¹ * 1) * ((1+Real.exp (2*p.2))/2) =
          -(1+Real.exp (2*p.2))/(2*p.1) := by ring
      rw [hExpArg] at h
      exact h
    rw [standardAreaEndpointDensity, if_pos hp]
    refine ((hA.mul hExp).mul hHW).congr' (Eventually.of_forall fun ω => ?_)
    have hArg : A ω*Real.exp p.2 = ω*Real.exp p.2/Real.sinh (ω*p.1) := by unfold A; ring
    have hE : -(A ω*Real.cosh (ω*p.1))*((1+Real.exp (2*p.2))/2) =
        -ω/2*(Real.cosh (ω*p.1)/Real.sinh (ω*p.1))*(1+Real.exp (2*p.2)) := by unfold A; ring
    change A ω * Real.exp (-(A ω*Real.cosh (ω*p.1))*((1+Real.exp (2*p.2))/2)) *
      hartmanWatson (A ω*Real.exp p.2) t = standardOscillatorDensity t ω p
    rw [standardOscillatorDensity, if_pos hp, hArg, hE]
  · simp only [standardOscillatorDensity, standardAreaEndpointDensity, if_neg hp]
    exact tendsto_const_nhds

private theorem standardOscillatorDensity_le_box {t C : ℝ} (ht : 0 < t) (hC : 0 ≤ C)
    (hHW : ∀ r ≥ 0, |hartmanWatson r t| ≤ C*r*Real.exp (-r)) (n : ℕ) {ω : ℝ} (hω : 0 < ω)
    {p : ℝ × ℝ} (hp : p ∈ areaEndpointBox n) :
    standardOscillatorDensity t ω p ≤ ((n : ℝ)+1)*C := by
  have hA : 0 < p.1 := (areaEndpointBox_subset n hp).1
  have hS := Real.sinh_pos_iff.mpr (mul_pos hω hA)
  let r := ω*Real.exp p.2/Real.sinh (ω*p.1)
  have hr : 0 ≤ r := div_nonneg (mul_nonneg hω.le (Real.exp_pos _).le) hS.le
  have hrE : r*Real.exp (-r) ≤ 1 := by
    have h : r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact h
  have hH : hartmanWatson r t ≤ C := calc
    _ ≤ |hartmanWatson r t| := le_abs_self _
    _ ≤ C*r*Real.exp (-r) := hHW r hr
    _ = C*(r*Real.exp (-r)) := by ring
    _ ≤ C := mul_le_of_le_one_right hC hrE
  have hPref : ω / Real.sinh (ω*p.1) ≤ (n : ℝ)+1 := by
    calc
      _ ≤ p.1⁻¹ := by
        rw [div_le_iff₀ hS, ← div_eq_inv_mul, le_div_iff₀ hA]
        exact Real.self_le_sinh_iff.mpr (mul_nonneg hω.le hA.le)
      _ ≤ _ := (inv_le_comm₀ hA (by positivity)).mpr hp.1.1
  have hExp (e : ℝ) (he : e ≤ 0) : Real.exp e ≤ 1 := Real.exp_le_one_iff.mpr he
  unfold standardOscillatorDensity
  rw [if_pos hA]
  have hE := hExp (-ω/2*(Real.cosh (ω*p.1)/Real.sinh (ω*p.1))*(1+Real.exp (2*p.2))) (by
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hω.le) two_pos.le)
        (div_nonneg (Real.cosh_pos _).le hS.le)) (by positivity))
  have hPrefNonneg : 0 ≤ ω / Real.sinh (ω*p.1) := div_nonneg hω.le hS.le
  exact mul_le_mul ((mul_le_of_le_one_right hPrefNonneg hE).trans hPref) hH
    (hartmanWatson_nonneg (div_pos (mul_pos hω (Real.exp_pos _)) hS) ht) (by positivity)

private theorem tendsto_standardOscillatorWeight_zero (t : ℝ) (η : Profile) :
    Tendsto (fun ω => standardOscillatorWeight t ω η) (𝓝[>] 0) (𝓝 1) := by
  have h : Continuous (fun ω => standardOscillatorWeight t ω η) := by
    unfold standardOscillatorWeight
    exact ENNReal.continuous_ofReal.comp (by fun_prop)
  simpa [standardOscillatorWeight] using
    (h.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

set_option maxHeartbeats 1100000 in
theorem standardAreaEndpointLaw (t : ℝ) (ht : 0 < t) :
    (wienerLaw t 1).map (fun η => (pathArea t ((2 : ℝ) • η), pathEnd η)) =
      (volume.prod volume).withDensity (fun p => ENNReal.ofReal (standardAreaEndpointDensity t p)) := by
  let P := standardAreaEndpointMap t
  let μ := (wienerLaw t 1).map P
  let ν : Measure (ℝ × ℝ) := volume.prod volume
  let D := ν.withDensity (fun p => ENNReal.ofReal (standardAreaEndpointDensity t p))
  let H := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)
  have hH : MeasurableSet H := measurableSet_Ioi.prod MeasurableSet.univ
  have hP : Measurable P := measurable_standardAreaEndpointMap t
  change μ = D
  ext S hS
  have hμ : μ S = μ (S ∩ H) := by
    have hPH : P ⁻¹' H = univ := eq_univ_of_forall fun η =>
      ⟨standardAreaEndpointMap_area_pos ht η, mem_univ _⟩
    unfold μ
    rw [Measure.map_apply hP hS, Measure.map_apply hP (hS.inter hH),
      preimage_inter, hPH, inter_univ]
  have hD : D S = D (S ∩ H) := by
    unfold D
    rw [withDensity_apply _ hS, withDensity_apply _ (hS.inter hH), inter_comm S H,
      ← Measure.restrict_restrict hH]
    symm
    apply setLIntegral_eq_of_support_subset
    intro p hp
    by_contra hn
    have hArea : ¬ 0 < p.1 := fun h => hn ⟨h, mem_univ _⟩
    exact hp (by simp [standardAreaEndpointDensity,hArea])
  rw [hμ,hD, show H = ⋃ n, areaEndpointBox n from iUnion_areaEndpointBox.symm, inter_iUnion]
  have hMono : Monotone (fun n => S ∩ areaEndpointBox n) :=
    fun _ _ h => inter_subset_inter_right S (areaEndpointBox_monotone h)
  rw [hMono.measure_iUnion, hMono.measure_iUnion]
  congr 1
  funext n
  let T := S ∩ areaEndpointBox n
  have hT : MeasurableSet T := hS.inter (areaEndpointBox_compact n).measurableSet
  have hTV : ν T < ∞ :=
    (measure_mono inter_subset_right).trans_lt (areaEndpointBox_compact n).measure_lt_top
  let F (ω : ℝ) (η : Profile) := standardOscillatorWeight t ω η
  let G (ω : ℝ) (p : ℝ × ℝ) := ENNReal.ofReal (standardOscillatorDensity t ω p)
  let G₀ (p : ℝ × ℝ) := ENNReal.ofReal (standardAreaEndpointDensity t p)
  have hLimF : Tendsto (fun ω => ∫⁻ η in P ⁻¹' T, F ω η ∂wienerLaw t 1) (𝓝[>] 0)
      (𝓝 (μ T)) := by
    have hApply : μ T = ∫⁻ η in P ⁻¹' T, (1 : ℝ≥0∞) ∂wienerLaw t 1 := by
      change (wienerLaw t 1).map P T = _
      rw [Measure.map_apply hP hT, lintegral_const, Measure.restrict_apply_univ, one_mul]
    rw [hApply]
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall (measurable_standardOscillatorWeight t)) ?_ ?_ ?_
    · exact Eventually.of_forall fun ω => ae_of_all _ (standardOscillatorWeight_le_one ht.le ω)
    · rw [lintegral_const, one_mul, Measure.restrict_apply_univ]
      exact measure_ne_top _ _
    · exact ae_of_all _ (tendsto_standardOscillatorWeight_zero t)
  obtain ⟨C,hC,hCW⟩ := hartmanWatson_radius_bound_uniform ht (le_rfl (a := t))
  have hLimG : Tendsto (fun ω => ∫⁻ p in T, G ω p ∂ν) (𝓝[>] 0) (𝓝 (D T)) := by
    change Tendsto _ _ (𝓝 (ν.withDensity G₀ T))
    rw [withDensity_apply _ hT]
    refine tendsto_lintegral_filter_of_dominated_convergence
      (fun _ => ENNReal.ofReal (((n : ℝ)+1)*C)) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun ω =>
        ((measurable_standardOscillatorDensity ω).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    · filter_upwards [self_mem_nhdsWithin] with ω hω
      exact ae_restrict_of_forall_mem hT fun p hp => ENNReal.ofReal_le_ofReal
        (standardOscillatorDensity_le_box ht hC (hCW t ⟨le_rfl,le_rfl⟩) n hω hp.2)
    · rw [lintegral_const,Measure.restrict_apply_univ]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hTV.ne
    · exact ae_of_all _ fun p => ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_standardOscillatorDensity_zero ht p)
  have hEq : (fun ω => ∫⁻ η in P ⁻¹' T, F ω η ∂wienerLaw t 1) =ᶠ[𝓝[>] 0]
      (fun ω => ∫⁻ p in T, G ω p ∂ν) := by
    filter_upwards [self_mem_nhdsWithin] with ω hω
    have h := congrArg (fun m : Measure (ℝ × ℝ) => m T) (standardOscillatorAreaEndpointLaw ht hω)
    change (((wienerLaw t 1).withDensity (F ω)).map P) T = (ν.withDensity (G ω)) T at h
    rwa [Measure.map_apply hP hT,withDensity_apply _ (hP hT),withDensity_apply _ hT] at h
  exact tendsto_nhds_unique (hLimF.congr' hEq) hLimG

/-- The unweighted area and endpoint density in the variance-two convention. -/
def areaEndpointDensity_variance_two (L : ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 < p.1 then
    (2*p.1)⁻¹ * Real.exp (-(1+Real.exp p.2)/p.1) *
      hartmanWatson (2*Real.exp (p.2/2)/p.1) (L/2)
  else 0

theorem areaEndpointLaw_variance_two (L : ℝ) (hL : 0 < L) :
    (wienerLaw L 2).map (fun η => (pathArea L η, pathEnd η)) =
      (volume.prod volume).withDensity (fun p => ENNReal.ofReal (areaEndpointDensity_variance_two L p)) := by
  let t := L/2
  let T : Profile → Profile := fun η => (2 : ℝ) • η
  let A : Profile → ℝ × ℝ := fun η => (pathArea L η, pathEnd η)
  let B := standardAreaEndpointMap t
  let S : ℝ × ℝ → ℝ × ℝ := fun p => (2*p.1,2*p.2)
  have hT : Measurable T := measurable_const_smul _
  have hA : Measurable A := (continuous_pathArea L).measurable.prodMk (continuous_eval_const 1).measurable
  have hB := measurable_standardAreaEndpointMap t
  have hS : Measurable S := by unfold S; fun_prop
  have ht : 0 < t := div_pos hL two_pos
  have hTw : (wienerLaw t 1).map T = wienerLaw L 2 := by
    simp only [T,wienerLaw,wienerMeasure_map_smul]
    congr 2
    apply NNReal.eq
    simp only [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg (2 : ℝ)), one_mul]
    rw [Real.coe_toNNReal _ ht.le, Real.coe_toNNReal _ (mul_nonneg two_pos.le hL.le)]
    unfold t
    ring
  have hObs : A ∘ T = S ∘ B := by
    funext η
    apply Prod.ext
    · change pathArea L (T η) = 2 * pathArea t (T η)
      simp only [pathArea, ← mul_assoc, show 2*t = L by unfold t; ring]
    · rfl
  have hLaw := standardAreaEndpointLaw t ht
  change (wienerLaw t 1).map B = _ at hLaw
  change (wienerLaw L 2).map A = _
  rw [← hTw,Measure.map_map hA hT,hObs,← Measure.map_map hS hB,hLaw,
    map_density_prod_scaling two_pos two_pos (measurable_standardAreaEndpointDensity t)]
  congr 1
  funext p
  congr 1
  have hp : 0 < p.1 / 2 ↔ 0 < p.1 := div_pos_iff_of_pos_right two_pos
  by_cases h : 0 < p.1
  · unfold standardAreaEndpointDensity areaEndpointDensity_variance_two
    rw [if_pos (hp.mpr h), if_pos h]
    simp only
    have h₁ : 2 * (p.2/2) = p.2 := by ring
    have h₂ : 2 * (p.1/2) = p.1 := by ring
    have h₃ : Real.exp (p.2/2)/(p.1/2) = 2*Real.exp (p.2/2)/p.1 := by ring
    rw [h₁,h₂,h₃]
    unfold t
    ring
  · simp [standardAreaEndpointDensity,areaEndpointDensity_variance_two,h,hp]

end KPZJT.Geometry
