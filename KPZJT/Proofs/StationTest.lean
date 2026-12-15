import KPZJT.Proofs.StationIdentify
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}


variable {p : Point} {f : Profile} {μ : Measure AnchoredProfile} [IsProbabilityMeasure μ]

def functional (μ : Measure AnchoredProfile) (p : Point) := ∫ h, observation p h ∂μ

theorem observation_joint : Measurable (Function.uncurry observation) :=
  meas_joint (F := ratio) (X := fun z : Point × AnchoredProfile => z.1)
    (Y := fun z => expInitial z.2) ratio_meas measurable_fst (expInitial_meas.comp measurable_snd)

theorem observation_cont (hp : inside p) (h : AnchoredProfile) :
    ContinuousAt (fun p => observation p h) p := by
  have he := expInitial_strict h
  have hc : Continuous (fun f => overlapSpace f (expInitial h)) :=
    overlap_cont.comp (continuous_id.prodMk continuous_const)
  exact ((hc.comp continuous_fst).continuousAt.log (overlap_pos hp.1 he).ne').sub
    ((hc.comp continuous_snd).continuousAt.log (overlap_pos hp.2 he).ne')

theorem strict_fence (hf : Strict f) : ∀ᶠ R : ℝ in atTop, ∀ᶠ g in 𝓝 f, Fence R g := by
  obtain ⟨c,hc,h⟩ := hf.lower
  filter_upwards [eventually_gt_atTop ‖f‖,eventually_gt_atTop c⁻¹] with R hr hr'
  have h1 : R⁻¹ < c := (inv_lt_comm₀ (by exact (inv_pos.mpr hc).trans hr') hc).mpr hr'
  have h2 : IsOpen {g : Profile | ∀ x, R⁻¹ < g x} := by
    simpa [MapsTo] using ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_univ (X := U))
      (isOpen_Ioi (a := R⁻¹))
  filter_upwards [h2.eventually_mem (x := f) (fun x => h1.trans_le (h x)),
    (continuous_norm (E := Profile)).continuousAt.eventually (gt_mem_nhds hr)] with g hg hn
  exact ⟨le_of_lt hn,fun x => (hg x).le⟩

theorem inside_box (hp : inside p) : ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ q in 𝓝 p, inBox R q := by
  obtain ⟨R,h1,h2,h3⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((strict_fence hp.1).and (strict_fence hp.2))).exists
  exact ⟨R,h1,(continuous_fst.continuousAt.eventually h2).and
    (continuous_snd.continuousAt.eventually h3)⟩

theorem box_valid (hr : 1 ≤ R) (hp : inBox R p) : valid (R^2) p := by
  have hr' : 0 < R := by linarith
  exact ⟨⟨hp.1.strict hr',hp.2.strict hr'⟩,hp.1.compare hp.2 hr'⟩

theorem functional_test (μ : Measure AnchoredProfile) [IsProbabilityMeasure μ] :
    Test (functional μ) where
  meas := observation_joint.stronglyMeasurable.integral_prod_right'.measurable
  cont p hp := by
    obtain ⟨R,hr,he⟩ := inside_box hp
    apply continuousAt_of_dominated (bound := fun _ => Real.log (R^2))
      (Eventually.of_forall fun q => (observation_meas q).aestronglyMeasurable)
      _ (integrable_const _) (ae_of_all _ (observation_cont hp))
    filter_upwards [he] with q hq
    exact ae_of_all _ fun h => ratio_bound (one_le_pow₀ hr) (box_valid hr hq) (expInitial_strict h)
  bound C hc := by
    refine ⟨Real.log C,Real.log_nonneg hc,fun p hp => ?_⟩
    simpa only [functional,probReal_univ,mul_one,Real.norm_eq_abs] using
      norm_integral_le_of_norm_le_const (μ := μ) (f := observation p)
        (ae_of_all _ fun h => ratio_bound hc hp (expInitial_strict h))
  antisym p hp := by
    rw [functional,functional,← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun h => (neg_sub ..).symm)

theorem observation_next (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (hp : inside p)
    (h : AnchoredProfile) :
    (∫ ω, observation p (next hL a b hT h ω) ∂noiseLaw T) =
      ∫ ω, observation (advance hL a b T p ω) h ∂noiseLaw T := by
  have hm : Measurable (fun ω => observation p (next hL a b hT h ω)) :=
    (observation_meas p).comp (next_meas ..)
  rw [law_integral (backward_preserving hT) _ hm]
  apply integral_congr_ae
  have hs := (backward_preserving hT).quasiMeasurePreserving.ae
    (process_pos hL a b hT (expInitial_strict h))
  filter_upwards [hs,duality hL a b hT (expInitial h) p.1,
    duality hL a b hT (expInitial h) p.2] with ω hw h1 h2
  rw [observation,next,log_exp (hw 1),ratio_scale hp (hw 1) (inv_pos.mpr (hw 1 0))]
  simp only [observation,advance,atPos,orbit,dite_eq_left hT,ratio,h1,h2,
    overlap_swap (expInitial h)]

end Station
end KPZJT.Robin
