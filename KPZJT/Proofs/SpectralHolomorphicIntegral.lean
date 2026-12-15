import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

noncomputable section

open Filter Metric MeasureTheory Set
open scoped Topology

namespace KPZJT

private theorem measurable_parameter_deriv {A : Type*} [MeasurableSpace A]
    {f : ℂ → A → ℂ} (hm : ∀ z, Measurable (f z)) (z₀ : ℂ)
    (hd : ∀ a, DifferentiableAt ℂ (fun z => f z a) z₀) :
    Measurable (fun a => deriv (fun z => f z a) z₀) := by
  let r (n : ℕ) : ℂ := 1 / ((n : ℂ) + 1)
  have hr : Tendsto r atTop (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall ?_⟩
    intro n
    change r n ≠ 0
    exact one_div_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
  let slope (n : ℕ) (a : A) := (r n)⁻¹ • (f (z₀+r n) a-f z₀ a)
  apply measurable_of_tendsto_metrizable (f := slope)
  · intro n
    change Measurable ((r n)⁻¹ • (f (z₀+r n) - f z₀))
    exact ((hm (z₀+r n)).sub (hm z₀)).const_smul _
  · exact tendsto_pi_nhds.mpr fun a => (hd a).hasDerivAt.tendsto_slope_zero.comp hr

/-- Holomorphic parameter integrals on a disk allow differentiation under a single
integrable majorant for the integrand. Cauchy's estimate controls the derivatives
on the concentric disk of half the radius. -/
theorem differentiableAt_integral_of_complex_disk_bound {A : Type*} [MeasurableSpace A]
    {μ : Measure A} {f : ℂ → A → ℂ} {g : A → ℝ} {z₀ : ℂ} {r : ℝ}
    (hr : 0 < r) (hm : ∀ z, Measurable (f z)) (hg : Integrable g μ)
    (hd : ∀ a, DifferentiableOn ℂ (fun z => f z a) (ball z₀ r))
    (hb : ∀ z ∈ ball z₀ r, ∀ a, ‖f z a‖ ≤ g a) :
    DifferentiableAt ℂ (fun z => ∫ a, f z a ∂μ) z₀ := by
  have hr' := half_pos hr
  have hdiff (z : ℂ) (hz : z ∈ ball z₀ r) (a : A) :
      HasDerivAt (fun w => f w a) (deriv (fun w => f w a) z) z :=
    ((hd a) z hz).differentiableAt (isOpen_ball.mem_nhds hz) |>.hasDerivAt
  have hm' : AEStronglyMeasurable (fun a => deriv (fun z => f z a) z₀) μ :=
    (measurable_parameter_deriv hm z₀ (fun a => (hdiff z₀ (mem_ball_self hr) a).differentiableAt)).aestronglyMeasurable
  have hderiv (z : ℂ) (hz : z ∈ ball z₀ (r/2)) (a : A) :
      ‖deriv (fun w => f w a) z‖ ≤ (4/r)*g a := by
    have hsub : ball z (r/2) ⊆ ball z₀ r := by
      intro w hw
      have h₁ : dist w z < r/2 := hw
      have h₂ : dist z z₀ < r/2 := hz
      exact (dist_triangle w z z₀).trans_lt (by linarith)
    have hz' : z ∈ ball z₀ r := ball_subset_ball (half_le_self hr.le) hz
    have hball : MapsTo (fun w => f w a) (ball z (r/2)) (closedBall (f z a) (2*g a)) := by
      intro w hw
      rw [mem_closedBall,dist_eq_norm,two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hb w (hsub hw) a) (hb z hz' a))
    refine (Complex.norm_deriv_le_div_of_mapsTo_ball ((hd a).mono hsub) hball hr').trans_eq ?_
    field_simp [hr.ne']
    ring
  have hfi : Integrable (f z₀) μ := hg.mono' (hm z₀).aestronglyMeasurable
    (ae_of_all _ (hb z₀ (mem_ball_self hr)))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds z₀ hr')
    (Eventually.of_forall fun z => (hm z).aestronglyMeasurable) hfi hm'
    (ae_of_all _ fun a z hz => hderiv z hz a) (hg.const_mul (4/r))
    (ae_of_all _ fun a z hz => hdiff z (ball_subset_ball (half_le_self hr.le) hz) a)).2.differentiableAt

end KPZJT
