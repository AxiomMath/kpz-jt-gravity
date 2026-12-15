import KPZJT.Proofs.StationPower
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}

variable {f g w : Profile}

theorem spread_eq (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (f w : Profile) :
    spread hL a b f w T = (∫ s, ∫ y, power hL a b f w T s y) /
      (overlapSpace (evolve hL a b T f) w)^2 := by
  simp only [spread,dite_eq_left hT,varField,power_eq hL a b hT]

theorem spread_limit (hL : 0 < L) (a b : ℝ) (hf : Strict f) (hw : Strict w) :
    Tendsto (spread hL a b f w) (𝓝[>] 0) (𝓝 (costAt L f w)) := by
  obtain ⟨A,hA,ha⟩ := power_bound hL a b
  let B := A * ‖w‖^2 * ‖f‖^2
  have hi (s : U) : Tendsto (fun t => ∫ y, power hL a b f w t s y) (𝓝[>] 0)
      (𝓝 (∫ y, (w y*f y)^2/L)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
      (integrable_const _) (ae_of_all _ (power_limit hL a b f w s))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact ((power_cont hL a b ht f w).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    exact ae_of_all _ (ha t ht f w s)
  have hj : Tendsto (fun t => ∫ s, ∫ y, power hL a b f w t s y) (𝓝[>] 0)
      (𝓝 (∫ _ : U, ∫ y, (w y*f y)^2/L)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
      (integrable_const _) (ae_of_all _ hi)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (cint (power_cont hL a b ht f w)).aestronglyMeasurable
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    exact ae_of_all _ fun s => norm_intU (ha t ht f w s)
  have hc : Continuous (fun g => overlapSpace g w) := overlap_cont.comp
    (continuous_id.prodMk continuous_const)
  have hd := hj.div (((hc.tendsto f).comp (evolve_near hL a b f)).pow 2)
    (pow_ne_zero _ (overlap_pos hf hw).ne')
  simp only [integral_const,probReal_univ,one_smul,integral_div,div_div] at hd
  unfold costAt
  refine hd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (spread_eq hL a b ht _ _).symm

theorem expo_norm (w : Profile) : ‖expo w‖ ≤ Real.exp ‖w‖ := by
  apply (ContinuousMap.norm_le _ (Real.exp_pos _).le).mpr
  intro x
  rw [expo_apply,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
  exact (le_abs_self _).trans (w.norm_coe_le_norm x)

theorem expo_low (w : Profile) (x : U) : Real.exp (-‖w‖) ≤ expo w x :=
  Real.exp_le_exp.mpr (abs_le.mp (w.norm_coe_le_norm x)).1

theorem overlap_low (hr : 0 < R) (hf : Fence R f) (w : Profile) :
    R⁻¹ * Real.exp (-‖w‖) ≤ overlapSpace f (expo w) := by
  have h := integral_mono (μ := (volume : Measure U))
    (integrable_const (R⁻¹ * Real.exp (-‖w‖))) (intU (f.continuous.mul (expo w).continuous))
    (fun x => mul_le_mul (hf.lower x) (expo_low w x) (Real.exp_pos _).le (hf.strict hr x).le)
  simpa [overlapSpace] using h

theorem spread_bound (hL : 0 < L) (a b : ℝ) (hr : 1 ≤ R) :
    ∃ A : ℝ, 0 < A ∧ ∀ T ∈ Ioc (0:ℝ) 1, ∀ f, Fence R f → ∀ w,
      ‖spread hL a b f (expo w) T‖ ≤ A * Real.exp (4*‖w‖) := by
  obtain ⟨A,hA,ha⟩ := power_bound hL a b
  obtain ⟨B,hB,hb⟩ := evolve_fence hL a b hr
  have hB' : 0 < B := by linarith
  have hR : 0 < R := by linarith
  refine ⟨A*R^2*B^2,by positivity,fun T ht f hf w => ?_⟩
  rw [spread_eq hL a b ht.1,norm_div,Real.norm_of_nonneg (sq_nonneg _)]
  have hp := overlap_low hB' (hb T ht f hf) w
  have hu := norm_intU (fun s => norm_intU (ha T ht f (expo w) s))
  refine le_trans (div_le_div₀ (by positivity) (hu.trans (show A * ‖expo w‖^2 * ‖f‖^2 ≤
    A * (Real.exp ‖w‖)^2 * R^2 by gcongr; exact expo_norm _; exact hf.norm)) (by positivity)
    (pow_le_pow_left₀ (by positivity) hp 2)) ?_
  rw [Real.exp_neg,show Real.exp (4*‖w‖) = Real.exp ‖w‖ ^ 4 by
    simpa using Real.exp_nat_mul ‖w‖ 4]
  exact le_of_eq (by field_simp)

end Station
end KPZJT.Robin
