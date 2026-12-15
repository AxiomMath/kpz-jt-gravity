import KPZJT.Proofs.StationNice
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}

variable {H J : Scene} {f : Profile} {d e : ℝ}

namespace Nice

theorem uniform (h : Nice H) (hr : 1 ≤ R) (L : ℝ) :
    ∃ g : Point → ℝ, Integrable g (layerLaw L) ∧
      ∀ f, Fence R f → ∀ x z, ‖H f x z‖ ≤ g z := by
  obtain ⟨g,hg,hg'⟩ := (h.growth (F := fun p : {f // Fence R f} × U => p.1.val)
    Prod.snd hr (fun p => p.1.property)).dom L
  exact ⟨g,hg,fun f hf x => hg' (⟨f,hf⟩,x)⟩

theorem grows (h : Nice H) (hf : Strict f) : Grows (H f) := by
  obtain ⟨R,hr,he⟩ := ((eventually_ge_atTop (1:ℝ)).and (strict_fence hf)).exists
  exact h.growth (F := fun _ => f) id hr (fun _ => he.self_of_nhds)

theorem joint (h : Nice H) (hf : Strict f) : Continuous (Function.uncurry (H f)) :=
  h.cont continuous_const continuous_fst continuous_snd (fun _ => hf)

theorem int (h : Nice H) (hf : Strict f) (L : ℝ) (x : U) : Integrable (H f x) (layerLaw L) :=
  (h.grows hf).int L x (((h.joint hf).comp (continuous_const.prodMk continuous_id)).measurable)

theorem int_prod (h : Nice H) (hf : Strict f) (L : ℝ) :
    Integrable (Function.uncurry (H f)) (volume.prod (layerLaw L)) := by
  obtain ⟨g,hg,hg'⟩ := (h.grows hf).dom L
  exact (hg.comp_snd volume).mono' (h.joint hf).aestronglyMeasurable
    (ae_of_all _ fun p => hg' p.1 p.2)

theorem avg_cont (h : Nice H) (hf : Strict f) (L : ℝ) :
    Continuous (fun x => ∫ z, H f x z ∂layerLaw L) := by
  obtain ⟨g,hg,hg'⟩ := (h.grows hf).dom L
  rw [continuous_iff_continuousAt]
  intro x
  exact continuousAt_of_dominated (F := H f)
    (Eventually.of_forall fun y => (h.int hf L y).aestronglyMeasurable)
    (Eventually.of_forall fun y => ae_of_all _ (hg' y)) hg
    (ae_of_all _ fun z => ((h.joint hf).comp (continuous_id.prodMk continuous_const)).continuousAt)

open Classical in
def chart (h : Nice H) (L : ℝ) (f : Profile) : Profile :=
  if hf : Strict f then ⟨_,h.avg_cont hf L⟩ else 0

theorem apply_chart (h : Nice H) (hf : Strict f) (L : ℝ) (x : U) :
    h.chart L f x = ∫ z, H f x z ∂layerLaw L := by simp [chart,hf]

theorem chart_cont (h : Nice H) (hf : Strict f) (L : ℝ) : ContinuousAt (h.chart L) f := by
  obtain ⟨R,hr,he⟩ := ((eventually_ge_atTop (1:ℝ)).and (strict_fence hf)).exists
  let S := {g | Fence R g}
  have hp (i : S) : Strict i.val := i.property.strict (zero_lt_one.trans_le hr)
  have hc : Continuous (S.domRestrict (h.chart L)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : S × U => h.chart L p.1.val p.2)
    simp_rw [h.apply_chart (hp _)]
    obtain ⟨g,hg,hg'⟩ := h.uniform hr L
    rw [continuous_iff_continuousAt]
    intro p
    exact continuousAt_of_dominated (F := fun p : S × U => H p.1.val p.2)
      (Eventually.of_forall fun q => (h.int (hp q.1) L _).aestronglyMeasurable)
      (Eventually.of_forall fun q => ae_of_all _ (hg' _ q.1.property _)) hg
      (ae_of_all _ fun z => (h.cont (continuous_subtype_val.comp continuous_fst)
        continuous_snd (continuous_const (y := z)) (fun q => hp q.1)).continuousAt)
  exact ((continuousWithinAt_iff_continuousAt_domRestrict _ (show f ∈ S from he.self_of_nhds)).mpr
    hc.continuousAt).continuousAt he

theorem chart_bound (h : Nice H) (hr : 1 ≤ R) (L : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ f, Fence R f → ‖h.chart L f‖ ≤ B := by
  obtain ⟨g,hg,hg'⟩ := h.uniform hr L
  refine ⟨|∫ z, g z ∂layerLaw L| + 1,by positivity,fun f hf => ?_⟩
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  rw [h.apply_chart (hf.strict (zero_lt_one.trans_le hr))]
  exact (norm_integral_le_of_norm_le hg (ae_of_all _ (hg' f hf x))).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

theorem chart_pair (h : Nice H) (hf : Strict f) (L : ℝ) (g : Profile) :
    overlapSpace (h.chart L f) g = ∫ z, ∫ x, H f x z * g x ∂volume ∂layerLaw L := by
  have hi : Integrable (fun p : U × Point => H f p.1 p.2 * g p.1) (volume.prod (layerLaw L)) := by
    have hc := (h.joint hf).mul (g.continuous.comp continuous_fst)
    refine ((h.int_prod hf L).norm.mul_const ‖g‖).mono' hc.aestronglyMeasurable ?_
    filter_upwards with p
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (norm_nonneg _)
  simp only [overlapSpace,h.apply_chart hf,← integral_mul_const]
  exact integral_integral_swap hi

end Nice

end Station
end KPZJT.Robin
