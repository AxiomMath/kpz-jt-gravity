import KPZJT.Proofs.StationTest
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}


variable {p : Point} {μ : Measure AnchoredProfile} [IsProbabilityMeasure μ]

theorem map_observation (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (μ : Measure AnchoredProfile)
    [IsProbabilityMeasure μ] (hp : inside p) :
    (∫ h, observation p h ∂(μ.prod (noiseLaw T)).map (Function.uncurry (next hL a b hT))) =
      ∫ ω, functional μ (advance hL a b T p ω) ∂noiseLaw T := by
  obtain ⟨C,hC,hp'⟩ := compare_exists hp.1 hp.2
  have hv : valid C p := ⟨hp,hp'⟩
  let F (z : AnchoredProfile × Ω) := observation p (next hL a b hT z.1 z.2)
  let G (z : AnchoredProfile × Ω) := observation (advance hL a b T p z.2) z.1
  have hm : Measurable F := (observation_meas p).comp (next_joint hL a b hT)
  have hn : Measurable G := meas_joint observation_joint
    ((advance_meas hL a b T p).comp measurable_snd) measurable_fst
  have hi : Integrable F (μ.prod (noiseLaw T)) :=
    (integrable_const (Real.log C)).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun _ => ratio_bound hC hv (expInitial_strict _))
  have hj : Integrable G (μ.prod (noiseLaw T)) := by
    apply (integrable_const (Real.log C)).mono' hn.aestronglyMeasurable
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ)).ae
      (orbit_sound hL a b hT hC hv)] with z hz
    exact ratio_bound hC (hz 1) (expInitial_strict _)
  rw [integral_map (next_joint hL a b hT).aemeasurable (observation_meas p).aestronglyMeasurable]
  change (∫ z, F z ∂μ.prod (noiseLaw T)) = ∫ ω, ∫ h, G (h,ω) ∂μ ∂noiseLaw T
  rw [integral_prod _ hi,← integral_prod_symm _ hj,integral_prod _ hj]
  exact integral_congr_ae (ae_of_all _ (observation_next hL a b hT hp))

theorem invariant (hL : 0 < L) (hT : 0 < T) (hh : Flat hL a b (functional μ)) :
    (μ.prod (noiseLaw T)).map (Function.uncurry (next hL a b hT)) = μ := by
  haveI := (Measure.isProbabilityMeasure_map_iff (μ := μ.prod (noiseLaw T))
    (next_joint hL a b hT).aemeasurable).mpr inferInstance
  apply ext_observation
  intro p hp
  rw [map_observation hL a b hT μ hp]
  exact harmonic (functional_test μ) hL a b hh hp hT

def DriftIdentity : Prop := ∀ {L : ℝ} (hL : 0 < L) (u v : ℝ),
  Flat hL (u-1/2) (v-1/2) (functional (anchoredLaw L u v))

theorem stationarity_of_drift (h : DriftIdentity) : StationarityClaim := by
  intro L hL u v
  haveI := anchoredLaw_probability hL u v
  refine ⟨flow_unique hL u v,robin_flow hL u v,this,fun t => ?_⟩
  rcases (show 0 ≤ t from bot_le).eq_or_lt with ht|ht
  · rw [← ht,(robin_flow hL u v).2.1]
    exact Measure.bind_dirac
  rw [robin_bind hL u v ht]
  have he : -(robinSlopes u v).2 = v-1/2 := by simp only [robinSlopes];ring
  rw [he]
  exact invariant hL (show 0 < (t:ℝ) from ht) (h hL u v)

end Station
end KPZJT.Robin
