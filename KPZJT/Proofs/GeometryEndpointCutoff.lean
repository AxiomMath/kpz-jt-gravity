import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Support

noncomputable section

open Set Filter
open scoped Topology

namespace KPZJT.Geometry

private def endpointCutoffBase (x : ℝ) : ℝ :=
  Real.smoothTransition (2+x) * Real.smoothTransition (2-x)

/-- A smooth cutoff equal to one on `[-R,R]` and supported on `[-2R,2R]`. -/
def endpointCutoff (R x : ℝ) : ℝ := endpointCutoffBase (x/R)

private theorem endpointCutoffBase_contDiff {n : ℕ∞} : ContDiff ℝ n endpointCutoffBase := by
  unfold endpointCutoffBase
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem endpointCutoff_contDiff {n : ℕ∞} (R : ℝ) : ContDiff ℝ n (endpointCutoff R) :=
  endpointCutoffBase_contDiff.comp (contDiff_id.div_const R)

theorem endpointCutoff_eq_one {R x : ℝ} (hR : 0 < R) (hx : x ∈ Icc (-R) R) : endpointCutoff R x = 1 := by
  have h₁ : -(1 : ℝ) ≤ x/R := by apply (le_div_iff₀ hR).mpr; linarith [hx.1]
  have h₂ : x/R ≤ 1 := (div_le_one hR).mpr hx.2
  unfold endpointCutoff endpointCutoffBase
  rw [Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 2+x/R),
    Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 2-x/R), one_mul]

theorem endpointCutoff_norm_le_one (R x : ℝ) : ‖endpointCutoff R x‖ ≤ 1 := by
  unfold endpointCutoff endpointCutoffBase
  rw [norm_mul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _),
    Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
    (Real.smoothTransition.le_one _)

theorem endpointCutoff_hasCompactSupport {R : ℝ} (hR : 0 < R) : HasCompactSupport (endpointCutoff R) := by
  apply HasCompactSupport.intro (K := Icc (-2*R) (2*R)) isCompact_Icc
  intro x hx
  have h : x < -2*R ∨ 2*R < x := by
    by_contra! h
    exact hx ⟨h.1,h.2⟩
  unfold endpointCutoff endpointCutoffBase
  rcases h with h | h
  · have hh : x/R ≤ -2 := (div_le_iff₀ hR).mpr h.le
    rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2+x/R ≤ 0), zero_mul]
  · have hh : 2 ≤ x/R := (le_div_iff₀ hR).mpr h.le
    rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2-x/R ≤ 0), mul_zero]

private theorem endpointCutoff_deriv (R x : ℝ) :
    deriv (endpointCutoff R) x = deriv endpointCutoffBase (x/R)/R := by
  have hbase := (endpointCutoffBase_contDiff (n := 1)).differentiable_one (x/R)
  change deriv (fun y => endpointCutoffBase (y/R)) x = _
  simpa only [Function.comp_def, id_eq, div_eq_mul_inv, one_mul] using
    (hbase.hasDerivAt.comp x ((hasDerivAt_id x).div_const R)).deriv

private theorem endpointCutoff_deriv2 (R x : ℝ) :
    deriv (deriv (endpointCutoff R)) x = deriv (deriv endpointCutoffBase) (x/R)/R/R := by
  have hbase := (endpointCutoffBase_contDiff (n := 2)).differentiable_deriv_two (x/R)
  have h := ((hbase.hasDerivAt.comp x ((hasDerivAt_id x).div_const R)).div_const R).deriv
  rw [show deriv (endpointCutoff R) = (fun x => deriv endpointCutoffBase (x/R)/R) from funext (endpointCutoff_deriv R)]
  simpa only [Function.comp_def, id_eq, div_eq_mul_inv, one_mul] using h

theorem endpointCutoff_derivatives_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R ≥ 1, ∀ x,
      ‖deriv (endpointCutoff R) x‖ ≤ C ∧ ‖deriv (deriv (endpointCutoff R)) x‖ ≤ C := by
  have hSupp : HasCompactSupport endpointCutoffBase := by
    have hEq : endpointCutoff 1 = endpointCutoffBase := funext fun x => by
      change endpointCutoffBase (x/1) = endpointCutoffBase x
      rw [div_one]
    exact hEq ▸ endpointCutoff_hasCompactSupport zero_lt_one
  have hC' : ContDiff ℝ 1 (deriv endpointCutoffBase) := (endpointCutoffBase_contDiff (n := 2)).deriv'
  obtain ⟨C₁,hC₁⟩ := hC'.continuous.bounded_above_of_compact_support hSupp.deriv
  obtain ⟨C₂,hC₂⟩ := hC'.continuous_deriv_one.bounded_above_of_compact_support hSupp.deriv.deriv
  refine ⟨max 0 (max C₁ C₂), le_max_left _ _, fun R hR x => ⟨?_,?_⟩⟩
  · rw [endpointCutoff_deriv,norm_div,Real.norm_of_nonneg (zero_le_one.trans hR)]
    exact (div_le_self (norm_nonneg _) hR).trans ((hC₁ _).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
  · rw [endpointCutoff_deriv2,norm_div,norm_div,Real.norm_of_nonneg (zero_le_one.trans hR)]
    exact (div_le_self (div_nonneg (norm_nonneg _) (zero_le_one.trans hR)) hR).trans
      ((div_le_self (norm_nonneg _) hR).trans ((hC₂ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))

theorem endpointCutoff_mul_eventuallyEq {f : ℝ → ℝ} (x : ℝ) :
    ∀ᶠ R : ℝ in atTop, (fun y => endpointCutoff R y * f y) =ᶠ[𝓝 x] f := by
  filter_upwards [eventually_gt_atTop (|x|+1)] with R hR
  have hR₀ : 0 < R := by linarith [abs_nonneg x]
  have hx : x ∈ Ioo (-R) R := abs_lt.mp (lt_trans (by linarith) hR)
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rw [endpointCutoff_eq_one hR₀ (Ioo_subset_Icc_self hy),one_mul]

end KPZJT.Geometry
