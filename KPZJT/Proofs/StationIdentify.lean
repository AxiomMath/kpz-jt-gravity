import KPZJT.Proofs.StationPhase
import KPZJT.Proofs.StationObserve
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}

open TopologicalSpace

theorem overlap_ext {f g : Profile} (h : ∀ w, overlapSpace w f = overlapSpace w g) : f = g := by
  have he (u v : Profile) : bil (liftReal u) (liftReal v) = ↑(overlapSpace v u) := by
    rw [overlap_swap v u]
    simp only [bil,overlapSpace,liftReal_apply,← Complex.ofReal_mul,integral_complex_ofReal]
  have hh : liftReal f = liftReal g := bil_ext (by intro w;rw [he,he,h])
  exact ContinuousMap.ext fun x => Complex.ofReal_injective (DFunLike.congr_fun hh x)

def density (h : AnchoredProfile) := (overlapSpace 1 (expInitial h))⁻¹ • expInitial h

theorem average_density (h : AnchoredProfile) (f : Profile) :
    average h f = overlapSpace f (density h) := by
  rw [density,overlap_swap,overlap_scale,overlap_swap (expInitial h),← div_eq_inv_mul]
  rfl

theorem density_log (h : AnchoredProfile) : anchoredLog (density h) = h := by
  rw [density,log_scale (expInitial_strict h) (inv_pos.mpr (overlap_pos strict_one (expInitial_strict h)))]
  ext x
  rw [log_anchor (expInitial_strict h)]
  simp [expInitial,h.property]

def readings (h : AnchoredProfile) (n : ℕ) := average h (denseSeq Profile n)

theorem readings_emb : MeasurableEmbedding readings := by
  have hm : Measurable readings := Measurable.of_eval fun _ => average_meas _
  have hc : IsClosed {f : Profile | f 0 = 0} := isClosed_eq (continuous_eval_const _) continuous_const
  letI : PolishSpace AnchoredProfile := hc.polishSpace
  apply hm.measurableEmbedding
  intro f g he
  have hh := (denseRange_denseSeq Profile).equalizer (average f).continuous (average g).continuous he
  rw [← density_log f,← density_log g]
  exact congrArg anchoredLog (overlap_ext fun w => by
    rw [← average_density,← average_density]; exact congrFun hh w)

theorem represent_average {ι : Type*} [Fintype ι] (u : ι → Profile)
    (l : (ι → ℝ) →L[ℝ] ℝ) : ∃ f : Profile, ∀ h, l (fun i => average h (u i)) = average h f := by
  classical
  let c (i : ι) := l (Pi.single i 1)
  refine ⟨∑ i, c i • u i,fun h => ?_⟩
  rw [map_sum]
  have he (i : ι) : average h (c i • u i) = l (Pi.single i (average h (u i))) := by
    rw [map_smul,smul_eq_mul,mul_comm,← smul_eq_mul,show c i = l (Pi.single i 1) from rfl,← map_smul]
    congr 1
    ext j
    by_cases h : j = i <;> simp [h]
  simp only [he,← map_sum,Finset.univ_sum_single]

theorem ext_observation {μ ν : Measure AnchoredProfile} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ p, inside p →
      (∫ w, observation p w ∂μ) = ∫ w, observation p w ∂ν) : μ = ν := by
  apply readings_emb.map_injective
  let P (S : Finset ℕ) := (ν.map readings).map (S.restrict (π := fun _ => ℝ))
  have (S : Finset ℕ) : IsFiniteMeasure (P S) := by unfold P;infer_instance
  refine IsProjectiveLimit.unique (P := P) ?_ (fun _ => rfl)
  intro S
  unfold P
  rw [Measure.map_map S.measurable_restrict readings_emb.measurable,
    Measure.map_map S.measurable_restrict readings_emb.measurable]
  apply Measure.ext_of_charFunDual
  funext l
  have hm := S.measurable_restrict (X := fun _ => ℝ) |>.comp readings_emb.measurable
  have hg : Measurable (fun z => Complex.exp ((l z : ℂ)*Complex.I)) := by fun_prop
  rw [charFunDual_apply,charFunDual_apply,integral_map hm.aemeasurable hg.aestronglyMeasurable,
    integral_map hm.aemeasurable hg.aestronglyMeasurable]
  obtain ⟨f,hf⟩ := represent_average (fun i : S => denseSeq Profile i.val) l
  have he (w : AnchoredProfile) : Complex.exp ((l (S.restrict (readings w)):ℂ)*Complex.I) =
      phase (average w f) := by rw [mul_comm,phase,← hf]; rfl
  simp only [Function.comp_apply,he]
  apply phase_eq_of_logs (average_meas f) (fun w => average_bound w f)
  intro t ht
  simpa only [log_average ht] using h _ (perturb_inside ht)

end Station
end KPZJT.Robin
