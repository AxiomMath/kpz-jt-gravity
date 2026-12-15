import KPZJT.Proofs.FlowMoments

noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal

namespace KPZJT.FK.Frame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [FiniteDimensional ℝ E]
    (F : Frame E)

def potential (f : Test E) : SpectralL2 E := (f.times (V F.ℓ) (smoothV F.ℓ)).vec

def rem (k : ℝ) (f : Test E) (r : ℝ) (b : Sample) : SpectralL2 E :=
  Real.exp (r * slope k b) • moveRemainder F.ℓ f r (scaledArea r b) (F.shift b)

theorem rem_limit (k : ℝ) (f : Test E) (b : Sample) :
    Tendsto (fun r => F.rem k f r b) (𝓝 0)
      (𝓝 ((1/2 : ℝ) • F.d2 f b - F.potential f)) := by
  have ha := (continuous_scaledArea b).tendsto 0
  rw [scaledArea_zero] at ha
  have h : Tendsto (fun r => Real.exp (r * slope k b)) (𝓝 0) (𝓝 1) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mul_const (slope k b)).rexp
  have hh := h.smul (moveRemainder_limit F.ℓ f ha (F.shift b))
  rw [one_smul] at hh
  exact hh

theorem rem_expansion (k : ℝ) (f : Test E) (r : ℝ) (b : Sample) :
    F.scaledAction k r b f.vec = Real.exp (r * slope k b) • f.vec +
      r • (Real.exp (r*slope k b) • F.d1 f b) + r^2 • F.rem k f r b := by
  rw [scaledAction, (sub_eq_iff_eq_add.mp
    (move_expansion F.ℓ f r _ (scaledArea_pos r b).le (F.shift b)))]
  unfold rem d1
  module

theorem rem_continuous (k : ℝ) (f : Test E) {r : ℝ} (hr : r ≠ 0) :
    Continuous (F.rem k f r) := by
  have he (b : Sample) : F.rem k f r b = (r^2)⁻¹ • (F.scaledAction k r b f.vec -
      (Real.exp (r*slope k b) • f.vec + r • (Real.exp (r*slope k b) • F.d1 f b))) := by
    rw [rem_expansion,add_sub_cancel_left, inv_smul_smul₀ (pow_ne_zero _ hr)]
  rw [funext he]
  have ha := F.scaledAction_measurable k r f.vec
  unfold slope pathEnd at *
  fun_prop

theorem rem_bound (k : ℝ) (f : Test E) {r : ℝ} (hr : |r| ≤ 1) (b : Sample) :
    ‖F.rem k f r b‖ ≤ Real.exp ((|k|+2) * bothSize b) *
      (F.secondSize f + ‖F.potential f‖) := by
  let R := bothSize b
  have hR : 0 ≤ R := bothSize_nonneg b
  have hex : Real.exp (r * slope k b) ≤ Real.exp (|k| * R) :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_mul _ _).trans_le
      ((mul_le_of_le_one_left (abs_nonneg _) hr).trans (slope_bound _ _))))
  have hx : Real.exp (F.ℓ (r • F.shift b)) ≤ Real.exp R := by
    rw [map_smul, smul_eq_mul, F.shift_proj, Real.exp_le_exp]
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le
      ((mul_le_of_le_one_left (abs_nonneg _) hr).trans (size_end b).1))
  have h₂ : ‖F.d2 f b‖ ≤ Real.exp (2*R) * F.secondSize f := by
    refine (F.d2_bound f b).trans (mul_le_mul_of_nonneg_right ?_ (by
      unfold secondSize firstSize; positivity))
    rw [two_mul, Real.exp_add, sq]
    exact mul_self_le_mul_self hR (by linarith [Real.add_one_le_exp R])
  have hy : scaledArea r b * Real.exp (F.ℓ (r • F.shift b)) ≤ Real.exp (2*R) := by
    rw [two_mul, Real.exp_add]
    exact mul_le_mul (scaledArea_bound hr b) hx (Real.exp_pos _).le (Real.exp_pos _).le
  rw [rem, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, add_mul, Real.exp_add, mul_assoc]
  apply mul_le_mul hex _ (norm_nonneg _) (Real.exp_pos _).le
  rw [moveRemainder,mul_add]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · apply remainder₂_norm
    intro t
    rw [LinearIsometry.norm_map]
    exact h₂
  rw [norm_smul,Real.norm_of_nonneg (mul_nonneg (scaledArea_pos r b).le (Real.exp_pos _).le)]
  exact mul_le_mul hy (meanKill_norm ..) (norm_nonneg _) (Real.exp_pos _).le

theorem rem_integrable (k : ℝ) (f : Test E) {r : ℝ} (hr : |r| ≤ 1) (hr0 : r ≠ 0) :
    Integrable (F.rem k f r) (law 1) :=
  ((size_exp 1 (|k|+2)).mul_const _).mono' (F.rem_continuous k f hr0).aestronglyMeasurable
    (ae_of_all _ (F.rem_bound k f hr))

def laplace (f : Test E) := ((f.D F.e).D F.e).vec + ((f.D F.d).D F.d).vec

theorem integral_rem_limit (k : ℝ) (f : Test E) :
    Tendsto (fun r => ∫ b, F.rem k f r b ∂law 1) (𝓝[>] 0)
      (𝓝 (F.laplace f - F.potential f)) := by
  have he : (∫ b, (1/2 : ℝ) • F.d2 f b - F.potential f ∂law 1) =
      F.laplace f - F.potential f := by
    have hi : Integrable (fun b => (1/2 : ℝ) • F.d2 f b) (law 1) := (F.integral_d2 f).1.smul (1/2 : ℝ)
    rw [integral_sub hi (integrable_const _), integral_smul,
      (F.integral_d2 f).2, smul_smul]
    simp [laplace]
  rw [← he]
  apply tendsto_integral_filter_of_dominated_convergence _ _ _
    ((size_exp 1 (|k|+2)).mul_const (F.secondSize f + ‖F.potential f‖))
  · exact ae_of_all _ fun b => (F.rem_limit k f b).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (F.rem_continuous k f (show 0 < r from hr).ne').aestronglyMeasurable
  · filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one)] with r hr
    exact ae_of_all _ (F.rem_bound k f (by simpa [Real.dist_eq] using hr))

end KPZJT.FK.Frame
