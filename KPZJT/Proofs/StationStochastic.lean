import KPZJT.Proofs.StationEstimate
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}


variable {μ : Measure Point} [IsProbabilityMeasure μ] {p : Point} {f : Profile}

def Moment (μ : Measure Point) := Integrable (fun z => Real.exp (4*‖z.1‖)) μ

theorem cost_meas (L : ℝ) (f : Profile) : Measurable (costAt L f) := by
  have h : costAt L f = fun w => overlapSpace (w*f) (w*f) / (L * overlapSpace f w ^2) := by
    ext w
    simp [costAt,overlapSpace,sq]
  rw [h]
  exact (overlap_cont.measurable.comp ((measurable_id.mul_const f).prodMk
    (measurable_id.mul_const f))).div
    (measurable_const.mul ((overlap_cont.measurable.comp
      (measurable_const.prodMk measurable_id)).pow_const 2))

theorem cost_int (hL : 0 < L) (hm : Moment μ) (hf : Strict f) :
    Integrable (fun z : Point => costAt L f (expo z.1) / 2) μ := by
  obtain ⟨R,hr,hf'⟩ := ((eventually_ge_atTop (1:ℝ)).and (strict_fence hf)).exists
  obtain ⟨A,_,ha⟩ := spread_bound hL 0 0 hr
  apply Integrable.div_const
  apply (Integrable.const_mul hm A).mono' (((cost_meas L f).comp
    (expo_cont.measurable.comp measurable_fst)).aestronglyMeasurable)
  filter_upwards with z
  refine le_of_tendsto (spread_limit hL 0 0 hf (expo_strict z.1)).norm ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with T ht
  exact ha T ht _ hf'.self_of_nhds _

theorem change_prod (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (hp : inside p) :
    Integrable (fun z : Point × Ω => changeLog hL a b T p (expo z.1.1) z.2)
      (μ.prod (noiseLaw T)) := by
  obtain ⟨C,hc,h⟩ := compare_exists hp.1 hp.2
  apply (integrable_const (Real.log C + Real.log C)).mono'
    ((meas_joint (change_meas hL a b T p) (expo_cont.measurable.comp measurable_fst.fst)
      measurable_snd).aestronglyMeasurable)
  filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae
    (orbit_sound hL a b hT hc (p := p) ⟨hp,h⟩)] with z hz
  exact (abs_sub ..).trans (add_le_add (ratio_bound hc (hz 1) (expo_strict _))
    (ratio_bound hc (valid_warms hL a b T (p := p) ⟨hp,h⟩) (expo_strict _)))

theorem randStep_eq (hL : 0 < L) (a b : ℝ) (μ : Measure Point) [IsProbabilityMeasure μ]
    (hT : 0 < T) (hp : inside p) :
    randStep hL a b μ p T = ∫ z, noiseRate hL a b p (expo z.1) T ∂μ := by
  have hi := change_prod (μ := μ) hL a b hT hp
  unfold noiseRate randStep
  rw [integral_const_mul,integral_integral_swap hi]
  congr 1
  have he : (fun ω => ∫ z, changeLog hL a b T p (expo z.1) ω ∂μ) =ᵐ[noiseLaw T]
      fun ω => averaging μ (advance hL a b T p ω) - averaging μ (warms hL a b T p) := by
    obtain ⟨C,hc,h⟩ := compare_exists hp.1 hp.2
    filter_upwards [orbit_sound hL a b hT hc (p := p) ⟨hp,h⟩] with ω hω
    exact integral_sub (ratio_int (μ := μ) (p := advance hL a b T p ω) (hω 1).1)
      (ratio_int (hp.warms hL a b T))
  have hj : Integrable (fun ω => averaging μ (advance hL a b T p ω)) (noiseLaw T) := by
    have hk := (hi.integral_prod_right.congr he).add (integrable_const (averaging μ (warms hL a b T p)))
    simpa only [Pi.add_def,sub_add_cancel] using hk
  rw [integral_congr_ae he,integral_sub hj (integrable_const _)]
  simp

theorem noise_meas (hL : 0 < L) (a b T : ℝ) (p : Point) :
    Measurable (fun z : Point => noiseRate hL a b p (expo z.1) T) :=
  measurable_const.mul (((change_meas hL a b T p).stronglyMeasurable.integral_prod_right'
    (ν := noiseLaw T)).measurable.comp (expo_cont.measurable.comp measurable_fst))

theorem stochastic (hL : 0 < L) (a b : ℝ) (hm : Moment μ) : Stochastic hL a b μ where
  limit p hp := by
    obtain ⟨R,hr,hp'⟩ := inside_box hp
    obtain ⟨A,_,ha⟩ := noise_bound hL a b hr
    rw [penalty,penalty,← integral_sub (cost_int hL hm hp.2) (cost_int hL hm hp.1)]
    have he : Tendsto (fun t => ∫ z, noiseRate hL a b p (expo z.1) t ∂μ)
        (𝓝[>] 0) (𝓝 (∫ z, costAt L p.2 (expo z.1) / 2 - costAt L p.1 (expo z.1) / 2 ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun z : Point => A * Real.exp (4*‖z.1‖))
        (Eventually.of_forall fun T => (noise_meas hL a b T p).aestronglyMeasurable)
        ?_ (Integrable.const_mul hm A) (ae_of_all _ fun z => noise_limit hL a b hp (expo_strict z.1))
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
      exact ae_of_all _ fun z => ha t ht p hp'.self_of_nhds z.1
    refine he.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (randStep_eq hL a b μ ht hp).symm
  bound R hr := by
    obtain ⟨A,hA,ha⟩ := noise_bound hL a b hr
    refine ⟨∫ z, A * Real.exp (4*‖z.1‖) ∂μ,integral_nonneg (fun _ => by positivity),?_⟩
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    intro p hp
    rw [randStep_eq hL a b μ ht.1 (box_valid hr hp).1]
    exact norm_integral_le_of_norm_le (Integrable.const_mul hm A)
      (ae_of_all _ fun z => ha t ht p hp z.1)

end Station
end KPZJT.Robin
