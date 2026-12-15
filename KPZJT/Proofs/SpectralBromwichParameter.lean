import KPZJT.Proofs.SpectralBromwichBounds
import KPZJT.Proofs.SpectralHolomorphicIntegral

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace KPZJT

/-- A fixed separator yields a holomorphic integral when its slices have a common Gaussian
tail bound and the kernels are jointly continuous on compact parts of the contour. -/
theorem differentiableAt_bromwichParameter_of_gaussian {γ : ℝ → ℂ} {l r : Set ℂ}
    (hγ : IsBromwichSeparator γ l r) {f : ℂ → ℂ → ℂ} {w : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hCont : ContinuousOn (fun x : ℂ × ℝ => f x.1 (γ x.2)) (Metric.ball w δ ×ˢ (univ : Set ℝ)))
    (hDif : ∀ t : ℝ, DifferentiableOn ℂ (fun u => f u (γ t)) (Metric.ball w δ))
    {B a R : ℝ} (hB : 0 ≤ B) (ha : 0 < a)
    (hTail : ∀ u ∈ Metric.ball w δ, ∀ t, R ≤ |t| → ‖f u (γ t)‖ ≤ B * Real.exp (-a*t^2)) :
    DifferentiableAt ℂ (fun u => ∫ t : ℝ, deriv γ t • f u (γ t)) w := by
  classical
  let ε := δ/2
  have hε : 0 < ε := half_pos hδ
  have hSub : Metric.closedBall w ε ⊆ Metric.ball w δ :=
    Metric.closedBall_subset_ball (half_lt_self hδ)
  let K := Icc (-R) R
  have hK : IsCompact (Metric.closedBall w ε ×ˢ K) := (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (hCont.mono (Set.prod_mono hSub (subset_univ _)))
  obtain ⟨D,hD,hJac⟩ := hγ.deriv_bounded
  let g := fun t => (D*abs M) * K.indicator (fun _ => (1 : ℝ)) t + (D*B)*Real.exp (-a*t^2)
  have hg : Integrable g := by
    have hI : Integrable (K.indicator (fun _ => (1 : ℝ))) := by
      rw [integrable_indicator_iff measurableSet_Icc]
      exact integrableOn_const (isCompact_Icc.measure_lt_top (μ := volume)).ne
    exact (hI.const_mul _).add ((integrable_exp_neg_mul_sq ha).const_mul _)
  let F := fun u t => deriv γ t • f u (γ t)
  let F' := fun u t => if u ∈ Metric.ball w δ then F u t else 0
  have hEq : ∀ᶠ u in 𝓝 w, F' u = F u := by
    filter_upwards [Metric.ball_mem_nhds w hδ] with u hu
    exact funext fun t => if_pos hu
  have hm (u : ℂ) : Measurable (F' u) := by
    by_cases hu : u ∈ Metric.ball w δ
    · have hs : Continuous (fun t : ℝ => f u (γ t)) := by
        have hm : MapsTo (fun t : ℝ => (u,t)) univ (Metric.ball w δ ×ˢ (univ : Set ℝ)) :=
          fun t ht => ⟨hu,ht⟩
        exact continuousOn_univ.mp (hCont.comp (continuous_const.prodMk continuous_id).continuousOn hm)
      have h' : F' u = F u := funext fun t => if_pos hu
      rw [h']
      exact (measurable_deriv γ).smul hs.measurable
    · have h' : F' u = 0 := funext fun t => if_neg hu
      rw [h']
      exact measurable_const
  have hRes : DifferentiableAt ℂ (fun u => ∫ t, F' u t) w := by
    apply differentiableAt_integral_of_complex_disk_bound hε hm hg
    · intro t
      have h := ((hDif t).mono (Metric.ball_subset_ball (half_le_self hδ.le))).const_smul (deriv γ t)
      exact h.congr fun u hu => if_pos (hSub (Metric.ball_subset_closedBall hu))
    · intro u hu t
      have hU := hSub (Metric.ball_subset_closedBall hu)
      change ‖(if u ∈ Metric.ball w δ then F u t else 0)‖ ≤ g t
      rw [if_pos hU,norm_smul]
      dsimp only [g]
      by_cases ht : t ∈ K
      · rw [Set.indicator_of_mem ht, mul_one]
        refine (mul_le_mul (hJac _) ?_ (norm_nonneg _) hD).trans (le_add_of_nonneg_right (by positivity))
        exact (hM (u,t) ⟨Metric.ball_subset_closedBall hu,ht⟩).trans (le_abs_self _)
      · rw [Set.indicator_of_notMem ht,mul_zero, zero_add,mul_assoc]
        have hR : R ≤ |t| := by
          by_contra! h
          exact ht ⟨(neg_lt_of_abs_lt h).le,(lt_of_abs_lt h).le⟩
        exact mul_le_mul (hJac _) (hTail _ hU _ hR) (norm_nonneg _) hD
  apply hRes.congr_of_eventuallyEq
  filter_upwards [hEq] with u hu
  exact congrArg (fun h : ℝ → ℂ => ∫ t, h t) hu.symm

end KPZJT
