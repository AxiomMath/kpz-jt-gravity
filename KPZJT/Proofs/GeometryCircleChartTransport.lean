import KPZJT.Proofs.GeometryCircleWeakBalance
import KPZJT.Proofs.GeometryCircleCoordinateFlow

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal

namespace KPZJT.Geometry

def circleChartMap (p : ℝ × Profile) : CircleDiffeomorphism :=
  ((p.1 : UnitCircle),pinProfile p.2)

theorem continuous_circleChartMap : Continuous circleChartMap :=
  ((AddCircle.continuous_mk' 1).comp continuous_fst).prodMk
    (continuous_pinProfile.comp continuous_snd)

theorem circleChartBase_endpoints (sig : ℝ) :
    ∀ᵐ p ∂circleChartBase sig, p.2 0 = 0 ∧ p.2 1 = 0 := by
  let := bridgeLaw_one_prob sig
  unfold circleChartBase
  exact Measure.quasiMeasurePreserving_snd.tendsto_ae (bridgeLaw_endpoints 1 sig 0)

theorem circleChartMap_energy (p : ℝ × Profile) (h₀ : p.2 0 = 0) (h₁ : p.2 1 = 0) :
    circleEnergy (circleChartMap p) = clockProfileEnergy p.2 := by
  change intervalDerivativeEnergy 1 (intervalClock (pinProfile p.2).val) = _
  rw [pinProfile_of_pinned _ h₀ h₁]
  simp only [intervalDerivativeEnergy,intervalDerivative,div_one,one_mul]
  rfl

theorem circleChartBase_map (sig : ℝ) :
    (circleChartBase sig).map circleChartMap =
      ((bridgeLaw 1 sig 0).prod uniformRotation).map circleClock := by
  let : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
  let := bridgeLaw_one_prob sig
  let f : ℝ → UnitCircle := (↑)
  have hf : Measurable f := (AddCircle.continuous_mk' 1).measurable
  have hvol : (volume.restrict (Ioc 0 1)).map f = uniformRotation := by
    have h := (AddCircle.measurePreserving_mk 1 0).map_eq
    rw [AddCircle.volume_eq_smul_haarAddCircle] at h
    simpa [uniformRotation,f] using h
  have hclock : Measurable circleClock :=
    (continuous_snd.prodMk (continuous_pinProfile.comp continuous_fst)).measurable
  have hmap : Measurable (Prod.map id f : Profile × ℝ → Profile × UnitCircle) :=
    measurable_fst.prodMk (hf.comp measurable_snd)
  change (circleChartBase sig).map (circleClock ∘ Prod.map id f ∘ Prod.swap) = _
  rw [← Measure.map_map hclock (hmap.comp measurable_swap), ← Measure.map_map hmap measurable_swap,
    circleChartBase, Measure.prod_swap, ← Measure.map_prod_map _ _ measurable_id hf,
    Measure.map_id,hvol]

theorem unquotientedSchwarzian_eq_chartMap (sig : ℝ) :
    unquotientedSchwarzian sig =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi * sig))⁻¹) •
        (circleChartEnhanced sig).map circleChartMap := by
  let W := fun φ : CircleDiffeomorphism => ENNReal.ofReal
    (Real.exp (thermalCoefficient sig * circleEnergy φ))
  have hW : Measurable W := (Real.continuous_exp.comp
    (continuous_circleEnergy.const_mul _)).measurable.ennreal_ofReal
  have hclock : Measurable circleClock :=
    (continuous_snd.prodMk (continuous_pinProfile.comp continuous_fst)).measurable
  unfold unquotientedSchwarzian circleChartEnhanced
  rw [map_withDensity_of_ae_eq hclock hW (ae_of_all _ fun p => rfl),
    map_withDensity_of_ae_eq continuous_circleChartMap.measurable hW _, circleChartBase_map]
  filter_upwards [circleChartBase_endpoints sig] with p hp
  simp only [W,circleChartMap_energy p hp.1 hp.2]


theorem measurable_circleChartMap : Measurable circleChartMap :=
  continuous_circleChartMap.measurable

theorem circleChartMap_derivative (p : ℝ × Profile) (h₀ : p.2 0 = 0) (h₁ : p.2 1 = 0)
    (t : unitInterval) :
    circleDerivative (circleChartMap p) t = clockVelocityProfile p.2 t := by
  change (intervalClock (pinProfile p.2).val).val t / 1 = _
  rw [pinProfile_of_pinned _ h₀ h₁,div_one]
  rfl

theorem circleChartMap_value (p : ℝ × Profile) (h₀ : p.2 0 = 0) (h₁ : p.2 1 = 0)
    (t : unitInterval) :
    circleValue (circleChartMap p) t = ((circleLiftProfile p.1 p.2 t : ℝ) : UnitCircle) := by
  change (p.1 : UnitCircle) + (intervalValue (intervalClock (pinProfile p.2).val) t : UnitCircle) =
    ((p.1 + clockPrimitiveProfile p.2 t : ℝ) : UnitCircle)
  rw [pinProfile_of_pinned _ h₀ h₁,AddCircle.coe_add]
  rfl

private theorem eq_of_derivatives {φ ψ : CircleDiffeomorphism}
    (hStart : φ.1 = ψ.1) (hDeriv : ∀ t, circleDerivative φ t = circleDerivative ψ t) : φ = ψ := by
  apply Prod.ext hStart
  apply Subtype.ext
  ext t
  have h := hDeriv t
  have hz := hDeriv 0
  simp only [circleDerivative,intervalClock_derivative,φ.2.property.1,ψ.2.property.1,
    Real.exp_zero] at h hz
  rw [one_div,one_div,inv_inj] at hz
  rw [hz, div_left_inj₀] at h
  · exact Real.exp_injective h
  · rw [pathArea_eq_physical_unitArea,one_mul]
    exact (exponentialUnitArea_pos _).ne'

theorem circleChartMap_coordinateFlow_ae (sig : ℝ) (g : ProjectiveGroup) :
    circleChartMap ∘ circleCoordinateFlow g =ᵐ[circleChartEnhanced sig]
      projectivePostcompose g ∘ circleChartMap := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [circleChartBase_endpoints sig] with p hp
  apply eq_of_derivatives (projectiveLift_coe g p.1)
  intro t
  obtain ⟨h₀,h₁⟩ := circleCoordinateFlow_endpoints g p
  simp only [Function.comp_apply,projectivePostcompose_derivative,
    circleChartMap_value p hp.1 hp.2,circleChartMap_derivative p hp.1 hp.2,
    circleChartMap_derivative _ (h₀.trans hp.1) (h₁.trans hp.2)]
  exact (circleCoordinateFlow_clock_data g p).2 t

theorem unquotientedSchwarzian_invariant_of_chart (sig : ℝ)
    (h : ∀ s, (circleChartEnhanced sig).map (circleCoordinateFlow (circleDilation s)) =
      circleChartEnhanced sig) :
    ProjectivelyInvariant (unquotientedSchwarzian sig) := by
  apply unquotientedSchwarzian_invariant_of_dilations
  intro c hc
  have hd : projectiveDilation c hc = circleDilation (Real.log c) := by
    unfold circleDilation
    congr 1
    exact (Real.exp_log hc).symm
  let g := circleDilation (Real.log c)
  have hm : Measurable (projectivePostcompose g) :=
    (continuous_projectivePostcompose.comp (continuous_const.prodMk continuous_id)).measurable
  rw [hd,unquotientedSchwarzian_eq_chartMap,Measure.map_smul _ hm.aemeasurable,
    Measure.map_map hm measurable_circleChartMap,
    ← Measure.map_congr (circleChartMap_coordinateFlow_ae sig g),
    ← Measure.map_map measurable_circleChartMap (contDiff_circleCoordinateFlow g).continuous.measurable,
    h]

end KPZJT.Geometry
