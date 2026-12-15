module

public import KPZJT.Defs.Brownian
public import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Process.FiniteDimensionalLaws
import TauCeti.MeasureTheory.Constructions.BorelSpace.ContinuousMap

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace KPZJT

instance wienerLaw_prob (L variance : ℝ) : IsProbabilityMeasure (wienerLaw L variance) :=
  (wienerMeasure (variance * L).toNNReal).property

instance layerLaw_prob (L : ℝ) : IsProbabilityMeasure (layerLaw L) := by
  unfold layerLaw
  infer_instance

private def evaluations (p : Profile × Profile) (t : unitInterval) : ℝ × ℝ :=
  (p.1 t, p.2 t)

private theorem measurable_evaluations : Measurable evaluations :=
  Measurable.of_eval fun t =>
    ((ContinuousMap.measurable_eval t).comp measurable_fst).prodMk
      ((ContinuousMap.measurable_eval t).comp measurable_snd)

-- Specialize the product evaluation argument of PaperLib's ContinuousGaussianMoments
-- to the centered Wiener law, whose finite-dimensional measures are given explicitly.
private theorem evaluations_comap :
    (inferInstance : MeasurableSpace (unitInterval → ℝ × ℝ)).comap evaluations =
      (inferInstance : MeasurableSpace (Profile × Profile)) := by
  change (⨆ t : unitInterval, (inferInstance : MeasurableSpace (ℝ × ℝ)).comap
      (fun q : unitInterval → ℝ × ℝ => q t)).comap evaluations =
    (ContinuousMap.measurableSpace.comap Prod.fst) ⊔
      (ContinuousMap.measurableSpace.comap Prod.snd)
  rw [MeasurableSpace.comap_iSup]
  simp_rw [MeasurableSpace.comap_comp, Function.comp_def, evaluations]
  have hterm (t : unitInterval) :
      (inferInstance : MeasurableSpace (ℝ × ℝ)).comap
          (fun p : Profile × Profile => (p.1 t, p.2 t)) =
        ((inferInstance : MeasurableSpace ℝ).comap (fun p : Profile × Profile => p.1 t)) ⊔
        ((inferInstance : MeasurableSpace ℝ).comap (fun p : Profile × Profile => p.2 t)) := by
    change (((inferInstance : MeasurableSpace ℝ).comap Prod.fst) ⊔
        ((inferInstance : MeasurableSpace ℝ).comap Prod.snd)).comap
        (fun p : Profile × Profile => (p.1 t, p.2 t)) = _
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    rfl
  simp_rw [hterm, iSup_sup_eq]
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_iSup]
  simp_rw [MeasurableSpace.comap_comp, Function.comp_def]

private theorem ext_evaluations {μ ν : Measure (Profile × Profile)}
    (h : μ.map evaluations = ν.map evaluations) : μ = ν := by
  ext s hs
  have hs' : MeasurableSet[(inferInstance : MeasurableSpace (unitInterval → ℝ × ℝ)).comap
      evaluations] s := by rwa [evaluations_comap]
  obtain ⟨t, ht, rfl⟩ := hs'
  rw [← Measure.map_apply measurable_evaluations ht,
    ← Measure.map_apply measurable_evaluations ht, h]

theorem wiener_rotation (L variance θ : ℝ) :
    ((wienerLaw L variance).prod (wienerLaw L variance)).map (ContinuousLinearMap.rotation θ) =
      (wienerLaw L variance).prod (wienerLaw L variance) := by
  let P := wienerLaw L variance
  let rot := (ContinuousLinearMap.rotation θ : Profile × Profile →L[ℝ] Profile × Profile)
  have hr : Measurable rot := rot.continuous.measurable
  apply ext_evaluations
  rw [Measure.map_map measurable_evaluations hr]
  let X : unitInterval → Profile × Profile → ℝ × ℝ := fun t p => evaluations (rot p) t
  let Y : unitInterval → Profile × Profile → ℝ × ℝ := fun t p => evaluations p t
  have hX : AEMeasurable (fun p => (X · p)) (P.prod P) :=
    (measurable_evaluations.comp hr).aemeasurable
  have hY : AEMeasurable (fun p => (Y · p)) (P.prod P) := measurable_evaluations.aemeasurable
  apply (map_eq_iff_forall_finset_map_restrict_eq hX hY).mpr
  intro J
  let r : Profile → J → ℝ := fun f i => f i.val
  have hm : Measurable r := Measurable.of_eval fun i => ContinuousMap.measurable_eval i.val
  let ν := wienerFDD (variance * L).toNNReal J
  have hp : (P.prod P).map (Prod.map r r) = ν.prod ν := by
    rw [← Measure.map_prod_map P P hm hm]
    rw [show r = ContinuousMap.evalFinset J from (funext (ContinuousMap.evalFinset_def J)).symm]
    simp only [P, wienerLaw, map_evalFinset_wienerMeasure, ν]
  let e : (J → ℝ) × (J → ℝ) → J → ℝ × ℝ := fun p i => (p.1 i, p.2 i)
  have he : Measurable e := Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have hrot : (ν.prod ν).map (ContinuousLinearMap.rotation θ) = ν.prod ν :=
    IsGaussian.map_rotation_eq_self (integral_id_wienerFDD _ J) θ
  have hr' : Measurable (ContinuousLinearMap.rotation θ :
      (J → ℝ) × (J → ℝ) → (J → ℝ) × (J → ℝ)) :=
    (ContinuousLinearMap.rotation θ).continuous.measurable
  have hL : (fun p => J.restrict (X · p)) =
      e ∘ (ContinuousLinearMap.rotation θ) ∘ Prod.map r r := by
    ext p i <;> rfl
  have hR : (fun p => J.restrict (Y · p)) = e ∘ Prod.map r r := rfl
  rw [hL, hR, ← Measure.map_map he (hr'.comp (hm.prodMap hm)),
    ← Measure.map_map hr' (hm.prodMap hm), hp, hrot, ← Measure.map_map he (hm.prodMap hm), hp]

theorem wiener_exp_norm (L variance c : ℝ) :
    Integrable (fun f : Profile => Real.exp (c * ‖f‖)) (wienerLaw L variance) := by
  obtain ⟨C, hC, hi⟩ := exists_integrable_exp_sq_of_map_rotation_eq_self
    (wiener_rotation L variance _)
  apply (hi.const_mul (Real.exp (c^2 / (4 * C)))).mono'
    (by fun_prop)
  filter_upwards with f
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp]
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity : 0 < 4 * C)]
  nlinarith [sq_nonneg (c - 2 * C * ‖f‖)]

end KPZJT
