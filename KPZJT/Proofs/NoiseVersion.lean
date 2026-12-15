import KPZJT.Proofs.NoiseNet
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


namespace Net
variable {f : Box → ℝ} {T : ℝ}

def finish (f : Box → ℝ) (p : Box) := limUnder atTop fun n => f (snap n p)

theorem self_step (hf : Summable (moves f)) (p : Box) (n : ℕ) :
    dist (f (snap n p)) (f (snap (n+1) p)) ≤ budget f * (1/2:ℝ)^n :=
  cross hf n p p (by rw [dist_self];exact (mesh_pos _).le)

theorem finish_limit (hf : Summable (moves f)) (p : Box) :
    Tendsto (fun n => f (snap n p)) atTop (𝓝 (finish f p)) := by
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/2) _ (by norm_num) (self_step hf p))
  rw [finish,hx.limUnder_eq]
  exact hx

theorem finish_dist (hf : Summable (moves f)) (p : Box) (n : ℕ) :
    dist (f (snap n p)) (finish f p) ≤ 2 * (budget f * (1/2:ℝ)^n) := by
  apply (dist_le_of_le_geometric_of_tendsto _ _ (by norm_num) (self_step hf p)
    (finish_limit hf p) n).trans_eq
  ring

theorem finish_cont (hf : Summable (moves f)) : Continuous (finish f) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  have h : Tendsto (fun n : ℕ => 4 * budget f * (1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul (4*budget f)
  obtain ⟨n,hn⟩ := (h.eventually_lt_const hε).exists
  refine ⟨mesh n,mesh_pos n,fun q hq => ?_⟩
  have hv := finish_dist hf p (n+1)
  rw [pow_succ] at hv
  have hu := finish_dist hf q n
  rw [dist_comm] at hu
  linarith [dist_triangle (finish f q) (f (snap n q)) (finish f p),
    dist_triangle (f (snap n q)) (f (snap (n+1) p)) (finish f p),cross hf n q p hq.le]

theorem finish_bound (hf : Summable (moves f)) (h0 : f (0,0) = 0) (p : Box) :
    ‖finish f p‖ ≤ 2 * budget f := by
  simpa only [snap_zero,h0,dist_zero_left,pow_zero,mul_one] using finish_dist hf p 0

def read (X : Box → H T) (ω : Ω) (p : Box) := X p ω

theorem version_exists (X : Box → H T) (hc : Continuous X) (h0 : X (0,0) = 0)
    (hs : ∀ᵐ ω ∂noiseLaw T, Summable (moves (read X ω))) :
    ∃ Y : Ω → C(Box,ℝ), Measurable Y ∧ (∀ p, (fun ω => Y ω p) =ᵐ[noiseLaw T] X p) ∧
      ∀ᵐ ω ∂noiseLaw T, ‖Y ω‖ ≤ 2 * budget (read X ω) := by
  classical
  obtain ⟨S,hsub,hS,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hs)
  have good : ∀ ω ∉ S, Summable (moves (read X ω)) := fun _ h =>
    by_contradiction (fun h' => h (hsub h'))
  let Y (ω : Ω) : C(Box,ℝ) := if h : ω ∈ S then 0 else
    ⟨finish (read X ω),finish_cont (good ω h)⟩
  have hy (ω : Ω) (h : ω ∉ S) (p : Box) : Y ω p = finish (read X ω) p := by simp [Y,h]
  have ho : ∀ᵐ ω ∂noiseLaw T, ω ∉ S := by simpa [ae_iff] using hnull
  refine ⟨Y,ContinuousMap.measurable_iff_eval.mpr (fun p => ?_),fun p => ?_,?_⟩
  · apply measurable_of_tendsto_metrizable (f := fun n => Sᶜ.indicator (X (snap n p)))
      (fun n => (Lp.stronglyMeasurable _).measurable.indicator hS.compl)
    rw [tendsto_pi_nhds]
    intro ω
    by_cases h : ω ∈ S
    · simp [Y,h]
    simp only [indicator_of_mem (mem_compl h),hy ω h]
    exact finish_limit (good ω h) p
  · apply tendstoInMeasure_ae_unique _ (tendstoInMeasure_of_tendsto_Lp
      ((hc.tendsto p).comp (snap_limit p)))
    apply tendstoInMeasure_of_tendsto_ae (fun n => (Lp.stronglyMeasurable _).aestronglyMeasurable)
    filter_upwards [ho] with ω h
    rw [hy ω h]
    exact finish_limit (good ω h) p
  · have h0' : X (0,0) =ᵐ[noiseLaw T] (fun _ => (0:ℝ)) := by rw [h0];exact Lp.coeFn_zero ..
    filter_upwards [ho,h0'] with ω h hz
    apply ((Y ω).norm_le (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (budget_nn _))).mpr
    intro p
    rw [hy ω h]
    exact finish_bound (good ω h) hz _

end Net
end KPZJT.Robin
