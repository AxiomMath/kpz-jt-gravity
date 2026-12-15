module

public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace KPZJT

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {μ : Measure Ω}

/-- A random linear form dominated by a random variable with all exponential moments. -/
structure LaplaceData (μ : Measure Ω) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  form : Ω → E →ₗ[ℂ] ℂ
  measurable : ∀ z, Measurable fun ω => form ω z
  bound : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ bound ω
  estimate : ∀ ω z, ‖form ω z‖ ≤ ‖z‖ * bound ω
  moments : ∀ c : ℝ, Integrable (fun ω => Real.exp (c * bound ω)) μ

namespace LaplaceData

variable (D : LaplaceData μ E)

theorem integrable (z : E) : Integrable (fun ω => Complex.exp (D.form ω z)) μ := by
  apply (D.moments ‖z‖).mono' (D.measurable z).cexp.aestronglyMeasurable
  filter_upwards with ω
  rw [Complex.norm_exp, Real.exp_le_exp]
  exact (Complex.re_le_norm _).trans (D.estimate ω z)

private def coeff {n : ℕ} (v : Fin n → E) (ω : Ω) : ℂ :=
  (∏ i, D.form ω (v i)) / (n.factorial : ℂ)

private theorem coeff_bound {n : ℕ} (v : Fin n → E) (ω : Ω) :
    ‖D.coeff v ω‖ ≤ (D.bound ω ^ n / (n.factorial : ℝ)) * ∏ i, ‖v i‖ := by
  rw [coeff, norm_div, norm_prod, Complex.norm_natCast]
  have hb := D.nonneg ω
  calc
    _ ≤ (∏ i, (‖v i‖ * D.bound ω)) / (n.factorial : ℝ) := by
      gcongr with i
      exact D.estimate ω (v i)
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
                    Fintype.card_fin]; ring

private theorem coeff_integrable {n : ℕ} (v : Fin n → E) : Integrable (D.coeff v) μ := by
  have hm : Measurable (D.coeff v) := by
    unfold coeff
    exact (Finset.measurable_prod _ fun i _ => D.measurable (v i)).div_const _
  apply ((D.moments 1).mul_const (∏ i, ‖v i‖)).mono' hm.aestronglyMeasurable
  filter_upwards with ω
  rw [one_mul]
  exact (D.coeff_bound v ω).trans (mul_le_mul_of_nonneg_right
    (Real.pow_div_factorial_le_exp _ (D.nonneg ω) n) (by positivity))

private def series (n : ℕ) : ContinuousMultilinearMap ℂ (fun _ : Fin n => E) ℂ :=
  MultilinearMap.mkContinuous
    { toFun := fun v => ∫ ω, D.coeff v ω ∂μ
      map_update_add' := fun {hdec} m i a b => by
        rw [← integral_add (D.coeff_integrable _) (D.coeff_integrable _)]
        apply integral_congr_ae
        filter_upwards with ω
        let M := (MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compLinearMap fun _ => D.form ω
        change M (Function.update m i (a+b)) / _ =
          M (Function.update m i a) / _ + M (Function.update m i b) / _
        rw [M.map_update_add, add_div]
      map_update_smul' := fun {hdec} m i c a => by
        rw [← integral_smul]
        apply integral_congr_ae
        filter_upwards with ω
        let M := (MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compLinearMap fun _ => D.form ω
        change M (Function.update m i (c • a)) / _ = c • (M (Function.update m i a) / _)
        rw [M.map_update_smul, smul_eq_mul, smul_eq_mul, mul_div_assoc, RingHom.id_apply] }
    (∫ ω, Real.exp (1 * D.bound ω) ∂μ)
    (fun v => by
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_mul_const]
      apply integral_mono (D.coeff_integrable v).norm ((D.moments 1).mul_const _)
      intro ω
      simp only [one_mul]
      exact (D.coeff_bound v ω).trans (mul_le_mul_of_nonneg_right
        (Real.pow_div_factorial_le_exp _ (D.nonneg ω) n) (by positivity)))

private theorem series_bound (r : ℝ≥0) (n : ℕ) :
    ‖D.series n‖ * (r : ℝ)^n ≤ ∫ ω, Real.exp ((r : ℝ) * D.bound ω) ∂μ := by
  by_cases hr : r = 0
  · subst r
    cases n with
    | zero =>
      simp only [pow_zero, mul_one]
      refine ContinuousMultilinearMap.opNorm_le_bound (integral_nonneg fun _ => (Real.exp_pos _).le)
        fun v => ?_
      change ‖∫ ω, D.coeff v ω ∂μ‖ ≤ _
      simp [coeff, abs_of_nonneg measureReal_nonneg]
    | succ n =>
      simpa only [NNReal.coe_zero, zero_pow (Nat.succ_ne_zero n), mul_zero] using
        (integral_nonneg (μ := μ) (f := fun ω => Real.exp (((0 : ℝ≥0) : ℝ) * D.bound ω))
          fun _ => (Real.exp_pos _).le)
  have hr' : 0 < (r : ℝ)^n := pow_pos (NNReal.coe_pos.mpr (pos_of_ne_zero hr)) _
  rw [← le_div_iff₀ hr']
  apply ContinuousMultilinearMap.opNorm_le_bound
    (div_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le) hr'.le)
  intro v
  change ‖∫ ω, D.coeff v ω ∂μ‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_div, ← integral_mul_const]
  apply integral_mono (D.coeff_integrable v).norm (((D.moments r).div_const _).mul_const _)
  intro ω
  refine (D.coeff_bound v ω).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [le_div_iff₀ hr', div_mul_eq_mul_div, mul_comm, ← mul_pow]
  exact Real.pow_div_factorial_le_exp _ (mul_nonneg r.coe_nonneg (D.nonneg ω)) n

theorem analytic : AnalyticOnNhd ℂ (fun z => ∫ ω, Complex.exp (D.form ω z) ∂μ) Set.univ := by
  let p : FormalMultilinearSeries ℂ E ℂ := D.series
  have hs : HasFPowerSeriesOnBall (fun z => ∫ ω, Complex.exp (D.form ω z) ∂μ) p 0 ∞ := by
    refine ⟨?_, ENNReal.zero_lt_top, ?_⟩
    · rw [top_le_iff]
      apply ENNReal.eq_top_of_forall_nnreal_le
      intro r
      exact p.le_radius_of_bound _ (D.series_bound r)
    intro y _
    rw [zero_add]
    let B (n : ℕ) (ω : Ω) := (‖y‖ * D.bound ω)^n / (n.factorial : ℝ)
    have sumB (ω : Ω) : HasSum (fun n => B n ω) (Real.exp (‖y‖ * D.bound ω)) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      exact (NormedSpace.expSeries_div_summable _).hasSum
    change HasSum (fun n => ∫ ω, D.coeff (fun _ : Fin n => y) ω ∂μ) _
    refine hasSum_integral_of_dominated_convergence B
      (fun n => (D.coeff_integrable _).aestronglyMeasurable) ?_
      (ae_of_all _ fun ω => (sumB ω).summable) ?_ ?_
    · intro n
      filter_upwards with ω
      refine (D.coeff_bound _ ω).trans_eq ?_
      simp [B, mul_pow]
      ring
    · simp_rw [fun ω => (sumB ω).tsum_eq]
      exact D.moments ‖y‖
    · filter_upwards with ω
      simp only [coeff, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
      exact (NormedSpace.expSeries_div_summable _).hasSum
  exact fun z _ => hs.analyticAt_of_mem (by simp)

end LaplaceData
end KPZJT
