import KPZJT.Proofs.GeometryOscillatorComparison
import KPZJT.Proofs.GeometryLengthLaw
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace KPZJT.Geometry

private def areaCoordinate (p : ℝ × ℝ) : ℝ≥0 := p.1.toNNReal

private theorem measurable_areaCoordinate : Measurable areaCoordinate :=
  measurable_real_toNNReal.comp measurable_fst

private def areaLaplaceWeight (lam : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-lam * (areaCoordinate p : ℝ)))

private theorem measurable_areaLaplaceWeight (lam : ℝ) : Measurable (areaLaplaceWeight lam) := by
  unfold areaLaplaceWeight
  exact ((measurable_coe_nnreal_real.comp measurable_areaCoordinate).const_mul (-lam)).exp.ennreal_ofReal

private theorem integral_laplaceAreaSlice (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ]
    {S : Set ℝ} (hS : MeasurableSet S) {lam : ℝ} (hLam : 0 ≤ lam) :
    (∫ a, Real.exp (-lam * (a : ℝ)) ∂(ρ.restrict (Prod.snd ⁻¹' S)).map areaCoordinate) =
      ((ρ.withDensity (areaLaplaceWeight lam)).map Prod.snd).real S := by
  let e (a : ℝ≥0) := Real.exp (-lam * (a : ℝ))
  have he : Measurable e := (measurable_coe_nnreal_real.const_mul (-lam)).exp
  let τ := ρ.restrict (Prod.snd ⁻¹' S)
  have hI : Integrable (e ∘ areaCoordinate) τ := Integrable.of_bound
    (he.comp measurable_areaCoordinate).aestronglyMeasurable 1 (ae_of_all _ fun p => by
      change ‖Real.exp (-lam * (areaCoordinate p : ℝ))‖ ≤ 1
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hLam) (NNReal.coe_nonneg _))
  have hN : ∀ᵐ p ∂τ, 0 ≤ (e ∘ areaCoordinate) p := ae_of_all _ fun _ => (Real.exp_pos _).le
  change (∫ a, e a ∂τ.map areaCoordinate) = _
  rw [integral_map measurable_areaCoordinate.aemeasurable he.aestronglyMeasurable,
    Measure.real_def, Measure.map_apply measurable_snd hS, withDensity_apply _ (measurable_snd hS)]
  change (∫ p, (e ∘ areaCoordinate) p ∂τ) =
    (∫⁻ p, ENNReal.ofReal ((e ∘ areaCoordinate) p) ∂τ).toReal
  rw [← ofReal_integral_eq_lintegral_ofReal hI hN, ENNReal.toReal_ofReal (integral_nonneg_of_ae hN)]

private theorem measure_rectangle_eq_areaSlice (ρ : Measure (ℝ × ℝ))
    (hρ : ∀ᵐ p ∂ρ, 0 ≤ p.1) {A S : Set ℝ} (hA : MeasurableSet A) (_hS : MeasurableSet S) :
    ρ (A ×ˢ S) = ((ρ.restrict (Prod.snd ⁻¹' S)).map areaCoordinate) (NNReal.toReal ⁻¹' A) := by
  rw [Measure.map_apply measurable_areaCoordinate (measurable_coe_nnreal_real hA),
    Measure.restrict_apply (measurable_areaCoordinate (measurable_coe_nnreal_real hA))]
  apply measure_congr
  filter_upwards [hρ] with p hp
  change (p.1 ∈ A ∧ p.2 ∈ S) ↔ ((areaCoordinate p : ℝ) ∈ A ∧ p.2 ∈ S)
  rw [show (areaCoordinate p : ℝ) = p.1 from Real.coe_toNNReal _ hp]

private theorem eq_of_areaLaplace_endpoint_eq {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ p ∂μ, 0 ≤ p.1) (hν : ∀ᵐ p ∂ν, 0 ≤ p.1)
    (hLaplace : ∀ lam ≥ 0,
      (μ.withDensity (areaLaplaceWeight lam)).map Prod.snd =
        (ν.withDensity (areaLaplaceWeight lam)).map Prod.snd) : μ = ν := by
  apply Measure.ext_prod
  intro A S hA hS
  rw [measure_rectangle_eq_areaSlice μ hμ hA hS, measure_rectangle_eq_areaSlice ν hν hA hS]
  congr 1
  apply TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq
  intro lam hLam
  rw [integral_laplaceAreaSlice μ hS hLam, integral_laplaceAreaSlice ν hS hLam, hLaplace lam hLam]

def standardAreaEndpointMap (t : ℝ) (η : Profile) : ℝ × ℝ :=
  (pathArea t ((2 : ℝ) • η), pathEnd η)

theorem measurable_standardAreaEndpointMap (t : ℝ) : Measurable (standardAreaEndpointMap t) :=
  ((continuous_pathArea t).measurable.comp (measurable_const_smul _)).prodMk
    (continuous_eval_const 1).measurable

theorem standardAreaEndpointMap_area_pos {t : ℝ} (ht : 0 < t) (η : Profile) :
    0 < (standardAreaEndpointMap t η).1 := by
  change 0 < pathArea t ((2 : ℝ) • η)
  rw [pathArea_eq_physical_unitArea]
  exact mul_pos ht (exponentialUnitArea_pos _)

def standardOscillatorWeight (t ω : ℝ) (η : Profile) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-ω^2/2*quadraticArea t ((2 : ℝ) • η)))

theorem measurable_standardOscillatorWeight (t ω : ℝ) :
    Measurable (standardOscillatorWeight t ω) := by
  unfold standardOscillatorWeight
  exact ((((continuous_quadraticArea t).measurable.comp (measurable_const_smul _)).const_mul
    (-ω^2/2)).exp).ennreal_ofReal

theorem standardOscillatorWeight_le_one {t : ℝ} (ht : 0 ≤ t) (ω : ℝ) (η : Profile) :
    standardOscillatorWeight t ω η ≤ 1 := by
  unfold standardOscillatorWeight
  apply ENNReal.ofReal_le_one.mpr
  apply Real.exp_le_one_iff.mpr
  have hQ : 0 ≤ quadraticArea t ((2 : ℝ) • η) := by
    unfold quadraticArea quadraticAreaAt
    exact mul_nonneg ht (intervalIntegral.integral_nonneg zero_le_one fun _ _ => (Real.exp_pos _).le)
  exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg ω)) (by norm_num)) hQ

private theorem laplace_standardOscillatorPathJoint {t ω lam : ℝ} (ht : 0 < t) :
    ((((wienerLaw t 1).withDensity (standardOscillatorWeight t ω)).map
       (standardAreaEndpointMap t)).withDensity (areaLaplaceWeight lam)).map Prod.snd =
      standardOscillatorPathLaplaceMeasure t ω lam := by
  let P := standardAreaEndpointMap t
  let W := standardOscillatorWeight t ω
  let L := areaLaplaceWeight lam
  let μ := wienerLaw t 1
  have hP := measurable_standardAreaEndpointMap t
  have hW := measurable_standardOscillatorWeight t ω
  have hL := measurable_areaLaplaceWeight lam
  have hWeight : W * (L ∘ P) = fun η => ENNReal.ofReal (Real.exp (-oscillatorCumulativePotential t ω lam η t)) := by
    funext η
    change ENNReal.ofReal (Real.exp (-ω^2/2*quadraticArea t ((2 : ℝ) • η))) *
      ENNReal.ofReal (Real.exp (-lam * (areaCoordinate (P η) : ℝ))) = _
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      oscillatorCumulativePotential_terminal ht,
      show (areaCoordinate (P η) : ℝ) = pathArea t ((2 : ℝ) • η) from
        Real.coe_toNNReal _ (standardAreaEndpointMap_area_pos ht η).le]
    congr 2
    ring
  change (((μ.withDensity W).map P).withDensity L).map Prod.snd = _
  rw [← map_withDensity_of_ae_eq hP hL (ae_of_all _ fun _ => rfl)]
  change (((μ.withDensity W).withDensity (L ∘ P)).map P).map Prod.snd = _
  rw [← withDensity_mul μ (show Measurable W from hW) (show Measurable (L ∘ P) from hL.comp hP),
    hWeight, Measure.map_map measurable_snd hP]
  rfl

set_option maxHeartbeats 650000 in
theorem standardOscillatorAreaEndpointLaw {t ω : ℝ} (ht : 0 < t) (hω : 0 < ω) :
    StandardOscillatorAreaEndpointLaw t ω := by
  let P := standardAreaEndpointMap t
  let W := standardOscillatorWeight t ω
  let μ := (wienerLaw t 1).withDensity W
  let D := standardOscillatorDensityMeasure t ω
  letI : IsFiniteMeasure μ := isFiniteMeasure_of_le (wienerLaw t 1) (by
    have h := withDensity_mono (μ := wienerLaw t 1) (g := 1)
      (ae_of_all _ fun η => standardOscillatorWeight_le_one ht.le ω η)
    simpa only [withDensity_one] using h)
  letI : IsFiniteMeasure (μ.map P) := Measure.isFiniteMeasure_map μ P
  letI : IsFiniteMeasure D :=
    ⟨(standardOscillatorDensityMeasure_mass_le ht hω).trans_lt ENNReal.one_lt_top⟩
  change μ.map P = D
  apply eq_of_areaLaplace_endpoint_eq
  · rw [ae_map_iff (measurable_standardAreaEndpointMap t).aemeasurable
      (measurableSet_le measurable_const measurable_fst)]
    exact ae_of_all _ fun η => (standardAreaEndpointMap_area_pos ht η).le
  · rw [ae_iff]
    change D {p | ¬ 0 ≤ p.1} = 0
    have hSet : MeasurableSet {p : ℝ × ℝ | ¬ 0 ≤ p.1} :=
      (measurableSet_le measurable_const measurable_fst).compl
    unfold D standardOscillatorDensityMeasure
    rw [withDensity_apply _ hSet]
    refine setLIntegral_eq_zero hSet fun p hp => ?_
    simp [standardOscillatorDensity, show ¬ 0 < p.1 from fun h => hp h.le]
  · intro lam hLam
    change ((((wienerLaw t 1).withDensity W).map P).withDensity (areaLaplaceWeight lam)).map Prod.snd = _
    rw [laplace_standardOscillatorPathJoint ht, ← standardOscillatorLaplaceMeasure_eq_path ht hω hLam]
    have hW' : areaLaplaceWeight lam = fun p => ENNReal.ofReal (Real.exp (-lam * max 0 p.1)) := by
      funext p
      simp only [areaLaplaceWeight, areaCoordinate, Real.coe_toNNReal', max_comm p.1 0]
    rw [standardOscillatorLaplaceMeasure, hW']

theorem oscillatorAreaEndpointLaw {L variance : ℝ} (hL : 0 < L) (hv : 0 < variance) :
    OscillatorAreaEndpointLaw L variance :=
  oscillatorAreaEndpointLaw_of_standard hL hv
    (fun _ hω => standardOscillatorAreaEndpointLaw (div_pos (mul_pos hv hL) (by norm_num)) hω)

theorem intervalGeometry {L variance : ℝ} (hL : 0 < L) (hv : 0 < variance) (u v : ℝ) :
    IntervalGeometry L variance u v :=
  intervalGeometry_of_oscillator hL hv u v (oscillatorAreaEndpointLaw hL hv)

end KPZJT.Geometry
