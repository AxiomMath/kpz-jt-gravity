import KPZJT.Proofs.StationMoments
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}


open Complex (I)

variable {A : Type*} [MeasurableSpace A] {μ ν : Measure A} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {X : A → ℝ} {B : ℝ}

theorem exp_phase_series (hx : Measurable X) (hb : ∀ ω, |X ω| ≤ B) :
    HasSum (fun n : ℕ => Complex.I ^ n * (↑(∫ ω, X ω ^ n ∂μ) : ℂ) / n.factorial)
      (∫ ω, phase (X ω) ∂μ) := by
  let P (n : ℕ) (ω : A) := (I*(X ω:ℂ))^n / n.factorial
  have he (n : ℕ) : (∫ ω, P n ω ∂μ) = Complex.I ^ n * (↑(∫ ω, X ω ^ n ∂μ) : ℂ) / n.factorial := by
    simp only [P,mul_pow,integral_div,integral_const_mul,← Complex.ofReal_pow,integral_complex_ofReal]
  simp_rw [← he]
  refine hasSum_integral_of_dominated_convergence (μ := μ) (F := P) (f := fun ω => phase (X ω))
    (fun (n : ℕ) _ => B^n / (n.factorial:ℝ))
    (fun _ => by unfold P;fun_prop) ?_ (ae_of_all _ fun _ => NormedSpace.expSeries_div_summable B)
    (integrable_const _) ?_
  · intro n
    filter_upwards with ω
    simp only [P,norm_div,norm_pow,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hb ω) _) (by positivity)
  filter_upwards with ω
  rw [phase,Complex.exp_eq_exp_ℂ,NormedSpace.exp_eq_tsum_div]
  exact (NormedSpace.expSeries_div_summable (Complex.I * (X ω:ℂ))).hasSum

theorem phase_eq_of_logs (hx : Measurable X) (hb : ∀ ω, |X ω| ≤ B)
    (h : ∀ t ∈ logBall B, (∫ ω, Real.log (1+t*X ω) ∂μ) = ∫ ω, Real.log (1+t*X ω) ∂ν) :
    (∫ ω, phase (X ω) ∂μ) = ∫ ω, phase (X ω) ∂ν := by
  have hh := exp_phase_series (μ := μ) hx hb
  simp_rw [log_moments hx hb h] at hh
  exact hh.unique (exp_phase_series hx hb)

end Station
end KPZJT.Robin
