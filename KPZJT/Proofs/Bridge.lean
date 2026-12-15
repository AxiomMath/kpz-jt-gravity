import KPZJT.Proofs.Kernel
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory
namespace KPZJT

theorem gaussian_wiener (L σ : ℝ) :
    IsGaussianProcess (fun t (f : Profile) => f t) (wienerLaw L σ) := by
  constructor
  intro I
  exact ((isWienerMeasure_wienerMeasure (σ * L).toNNReal).hasGaussianLaw_evalFinset I).congr
    (ae_of_all _ fun f => ContinuousMap.evalFinset_def I f)

theorem profile_comap {Ω : Type*} (X : Ω → Profile) :
    MeasurableSpace.comap X inferInstance =
      MeasurableSpace.comap (fun ω (t : unitInterval) => X ω t) inferInstance := by
  change MeasurableSpace.comap X ContinuousMap.measurableSpace =
    MeasurableSpace.comap (fun ω (t : unitInterval) => X ω t)
      (⨆ t : unitInterval, MeasurableSpace.comap (fun f : unitInterval → ℝ => f t) inferInstance)
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_iSup]
  simp_rw [MeasurableSpace.comap_comp, Function.comp_def]

theorem endpoint_bridge_independent (L σ : ℝ) :
    IndepFun pathEnd (bridgeChart 0) (wienerLaw L σ) := by
  classical
  let X : Unit → Profile → ℝ := fun _ f => f 1
  let Y : unitInterval → Profile → ℝ := fun t f => f t - (t : ℝ) * f 1
  have hgp : IsGaussianProcess (Sum.elim X Y) (wienerLaw L σ) := by
    apply (gaussian_wiener L σ).of_isGaussianProcess
    rintro (_ | t)
    · exact ⟨{1}, { toFun := fun x => x ⟨1, by simp⟩
                    map_add' := by simp
                    map_smul' := by simp }, fun _ => rfl⟩
    · refine ⟨{t,1}, { toFun := fun x => x ⟨t, by simp⟩ - (t : ℝ) * x ⟨1, by simp⟩
                       map_add' := by intros; simp; ring
                       map_smul' := by intros; simp; ring }, fun _ => rfl⟩
  have hw := isWienerMeasure_wienerMeasure (σ * L).toNNReal
  have hind : IndepFun (fun f t => X t f) (fun f t => Y t f) (wienerLaw L σ) := by
    apply hgp.indepFun_of_covariance_eq_zero
    · intro t; exact (continuous_eval_const (1 : unitInterval)).aemeasurable
    · intro t; unfold Y; fun_prop
    intro u t
    unfold X Y wienerLaw
    rw [covariance_fun_sub_right (hw.hasGaussianLaw_eval 1).memLp_two
      (hw.hasGaussianLaw_eval t).memLp_two ((hw.hasGaussianLaw_eval 1).memLp_two.const_mul _),
      covariance_const_mul_right, hw.covariance_eval, hw.covariance_eval]
    simp [min_eq_right t.property.2, mul_comm]
  have h := hind.comp (measurable_pi_apply ()) measurable_id
  have hy : (fun f t => Y t f) = fun f t => bridgeChart 0 f t := by
    ext f t
    simp [Y, bridgeChart]
  rw [hy] at h
  unfold IndepFun Kernel.IndepFun
  rw [profile_comap (bridgeChart 0)]
  exact h

theorem endpoint_wiener_law (L σ : ℝ) :
    (wienerLaw L σ).map pathEnd = gaussianReal 0 (σ * L).toNNReal := by
  change (wienerMeasure (σ * L).toNNReal : Measure Profile).map (fun f => f 1) = _
  rw [map_eval_wienerMeasure]
  exact congrArg (gaussianReal 0) (mul_one (σ * L).toNNReal)

theorem bridge_disintegration (L σ : ℝ) :
    ((gaussianReal 0 (σ * L).toNNReal).prod (bridgeLaw L σ 0)).map
      (fun p => bridgeChart p.1 p.2) = wienerLaw L σ := by
  have he : Measurable pathEnd := (continuous_eval_const _).measurable
  have hb := (bridgeChart_continuous 0).measurable
  have h := (endpoint_bridge_independent L σ).map_prod_eq_prod_map_map
    he.aemeasurable hb.aemeasurable
  rw [← endpoint_wiener_law, bridgeLaw, ← h, Measure.map_map bridgeChart_joint.measurable
    (he.prodMk hb)]
  convert Measure.map_id (μ := wienerLaw L σ) using 2
  ext f t
  simp [bridgeChart, pathEnd]

theorem bridgeLaw_map_chart (L σ z : ℝ) :
    (bridgeLaw L σ 0).map (bridgeChart z) = bridgeLaw L σ z := by
  rw [bridgeLaw, bridgeLaw, Measure.map_map (bridgeChart_continuous _).measurable
    (bridgeChart_continuous _).measurable]
  congr 1
  ext f t
  simp [bridgeChart]

instance bridgeLaw_prob (L σ z : ℝ) : IsProbabilityMeasure (bridgeLaw L σ z) := by
  rw [bridgeLaw, Measure.isProbabilityMeasure_map_iff (bridgeChart_continuous _).aemeasurable]
  infer_instance

end KPZJT
