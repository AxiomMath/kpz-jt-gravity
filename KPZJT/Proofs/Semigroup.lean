import KPZJT.Proofs.Flow

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TauCeti.Semigroups
open scoped NNReal Topology

namespace KPZJT.FK

def scaledArea (r : ℝ) (b : Sample) := pathArea 1 (-(r • b.1))

@[fun_prop] theorem continuous_scaledArea (b : Sample) : Continuous (fun r => scaledArea r b) :=
  (Geometry.continuous_pathArea _).comp (continuous_id.smul continuous_const).neg

theorem scaledArea_zero (b : Sample) : scaledArea 0 b = 1 := by
  simp [scaledArea, Geometry.pathArea_eq_physical_unitArea, Geometry.unitPrimitive,
    Geometry.exponentialVelocity]

theorem scaledArea_pos (r : ℝ) (b : Sample) : 0 < scaledArea r b := area_pos one_pos _

theorem scaledArea_bound {r : ℝ} (hr : |r| ≤ 1) (b : Sample) :
    scaledArea r b ≤ Real.exp (bothSize b) := by
  rw [← Real.log_le_iff_le_exp (scaledArea_pos r b)]
  have h := abs_log_area_le (L := 1) one_pos (-(r • b.1))
  rw [Real.log_one, abs_zero, zero_add, norm_neg, norm_smul, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans (h.trans ((mul_le_of_le_one_left (norm_nonneg _) hr).trans
    (le_add_of_nonneg_right (norm_nonneg b.2))))

theorem slope_scale (k r : ℝ) (b : Sample) : slope k (r • b) = r*slope k b := by
  simp [slope, pathEnd]
  ring

namespace Frame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Frame E)
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [FiniteDimensional ℝ E]

def scaledAction (k r : ℝ) (b : Sample) (f : SpectralL2 E) :=
  Real.exp (r*slope k b) • move F.ℓ (r^2*scaledArea r b) (r • F.shift b) f

theorem average_scaled (k : ℝ) (t : ℝ) (ht : 0 ≤ t) (f : SpectralL2 E) :
    F.average k t f = ∫ b, F.scaledAction k (Real.sqrt t) b f ∂law 1 := by
  unfold average
  have he (b : Sample) : pathArea t (-(Real.sqrt t • b.1)) =
      Real.sqrt t ^ 2 * scaledArea (Real.sqrt t) b := by
    rw [Real.sq_sqrt ht, scaledArea, pathArea, pathArea, one_mul]
  rw [← (law_scale ht).map_eq, integral_map (law_scale ht).measurable.aemeasurable
    (F.action_continuous k ht f).aestronglyMeasurable]
  simp only [action, smul_apply, Prod.smul_fst, shift_scale, slope_scale, he, scaledAction]

@[simp] theorem scaledAction_zero (k : ℝ) (b : Sample) (f : SpectralL2 E) :
    F.scaledAction k 0 b f = f := by simp [scaledAction,move_zero,translate_zero]

theorem scaledAction_measurable (k r : ℝ) (f : SpectralL2 E) :
    Continuous (fun b => F.scaledAction k r b f) := by
  have ha : Continuous (fun b : Sample => r^2 * scaledArea r b) :=
    continuous_const.mul ((Geometry.continuous_pathArea _).comp ((continuous_const (y := r)).smul continuous_fst).neg)
  have hm := F.continuous_shift
  have hc := continuous_move_of_nonneg F.ℓ f ha ((continuous_const (y := r)).smul hm)
    (fun b => mul_nonneg (sq_nonneg _) (scaledArea_pos _ b).le)
  unfold scaledAction
  have hb : Continuous (fun b : Sample => Real.exp (r*slope k b)) := by unfold slope pathEnd; fun_prop
  exact hb.smul hc

theorem scaledAction_continuous (k : ℝ) (b : Sample) (f : SpectralL2 E) :
    Continuous (fun r => F.scaledAction k r b f) := by
  have ha : Continuous (fun r => r^2 * scaledArea r b) := by fun_prop
  exact (show Continuous (fun r => Real.exp (r*slope k b)) by fun_prop).smul
    (continuous_move_of_nonneg F.ℓ f ha (continuous_id.smul continuous_const)
      (fun _ => mul_nonneg (sq_nonneg _) (scaledArea_pos _ b).le))

theorem scaledAction_bound (k : ℝ) {r : ℝ} (hr : |r| ≤ 1) (b : Sample) (f : SpectralL2 E) :
    ‖F.scaledAction k r b f‖ ≤ Real.exp (|k| * bothSize b) * ‖f‖ := by
  rw [scaledAction, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) (move_norm ..) (norm_nonneg _) (Real.exp_pos _).le
  exact (le_abs_self _).trans ((abs_mul _ _).trans_le
    ((mul_le_of_le_one_left (abs_nonneg _) hr).trans (slope_bound _ _)))

theorem average_zero (k : ℝ) (f : SpectralL2 E) : F.average k 0 f = f := by
  rw [F.average_scaled k 0 le_rfl]
  simp

theorem continuousAt_average_zero (k : ℝ) (f : SpectralL2 E) :
    ContinuousAt (fun t : ℝ≥0 => F.average k t f) 0 := by
  have hc : ContinuousAt (fun r : ℝ => ∫ b, F.scaledAction k r b f ∂law 1) 0 := by
    apply continuousAt_of_dominated (bound := fun b => Real.exp (|k| * bothSize b) * ‖f‖)
    · exact Eventually.of_forall fun r => (F.scaledAction_measurable k r f).aestronglyMeasurable
    · filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with r hr
      exact ae_of_all _ fun b => F.scaledAction_bound k (by simpa [Real.dist_eq] using hr) b f
    · exact (size_exp _ _).mul_const _
    · exact ae_of_all _ fun b => (F.scaledAction_continuous k b f).continuousAt
  have h : Continuous (fun t : ℝ≥0 => Real.sqrt t) := by fun_prop
  have he : (fun t : ℝ≥0 => F.average k t f) = (fun r => ∫ b, F.scaledAction k r b f ∂law 1)
      ∘ (fun t : ℝ≥0 => Real.sqrt t) := funext fun t => F.average_scaled k t t.property f
  rw [he]
  apply ContinuousAt.comp _ h.continuousAt
  simpa using hc

def semigroup (k : ℝ) : StronglyContinuousSemigroup (SpectralL2 E) where
  toFun t := (F.operator k t).restrictScalars ℝ
  map_zero' := ContinuousLinearMap.ext (fun f => F.average_zero k f)
  map_add' s t := by
    apply ContinuousLinearMap.ext
    intro f
    change F.average k (↑(s+t)) f = F.average k s (F.average k t f)
    rcases eq_or_lt_of_le (show 0 ≤ s from bot_le) with rfl|hs
    · simp [average_zero]
    rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with rfl|ht
    · simp [average_zero]
    exact F.avg_add k hs ht f
  continuousAt_zero' := F.continuousAt_average_zero k

theorem complexLinear (k : ℝ) : (F.semigroup k).IsComplexLinear := by
  intro t c f
  exact (F.operator k t).map_smul c f

theorem semigroup_apply (k : ℝ) (t : ℝ≥0) (f : SpectralL2 E) :
    F.semigroup k t f = F.average k t f := rfl

end Frame
end KPZJT.FK
