import KPZJT.Proofs.CircleDamp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Complex.LocallyUniformLimit
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Real
namespace KPZJT.Geometry.PartitionMass

variable {σ a r t : ℝ}

def sine (z : ℂ) := ∑' n : ℕ, (-1:ℂ)^n * z^n / (Nat.factorial (2*n+1) : ℂ)

theorem sine_diff : DifferentiableOn ℂ sine (Metric.ball 0 (π^2)) := by
  refine Complex.differentiableOn_tsum_of_summable_norm
    (NormedSpace.expSeries_div_summable (π^2))
    (F := fun n : ℕ => fun z : ℂ => (-1:ℂ)^n * z^n / (Nat.factorial (2*n+1) : ℂ))
    (fun n => by fun_prop) Metric.isOpen_ball ?_
  intro n w hw
  rw [Metric.mem_ball,dist_zero_right] at hw
  simp only [norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_natCast]
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hw.le n)
    (by positivity) (by exact_mod_cast Nat.factorial_le (show n ≤ 2*n+1 by omega))

theorem sine_sq (w : ℂ) : sine (w^2) * w = Complex.sin w := by
  rw [sine,← tsum_mul_right,Complex.sin_eq_tsum]
  apply tsum_congr
  intro n
  rw [pow_succ w (2*n),pow_mul]
  ring

theorem sine_zero : sine 0 = 1 := by
  rw [sine,tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
  norm_num

theorem sine_ne {z : ℂ} (hz : z ∈ Metric.ball (0:ℂ) (π^2)) : sine z ≠ 0 := by
  obtain ⟨w,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)
  intro he
  have hs : Complex.sin w = 0 := by rw [← sine_sq,he,zero_mul]
  obtain ⟨k,hk⟩ := Complex.sin_eq_zero_iff.mp hs
  by_cases h : k = 0
  · simp [hk,h,sine_zero] at he
  have hl : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs h
  rw [Metric.mem_ball,dist_zero_right,norm_pow,hk,norm_mul,Complex.norm_intCast,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos] at hz
  exact (not_lt.mpr (pow_le_pow_left₀ Real.pi_pos.le (le_mul_of_one_le_left Real.pi_pos.le hl) 2)) hz

def generating (σ : ℝ) (z : ℂ) := Complex.exp (2*z/σ) / sine z

theorem generating_diff (σ : ℝ) : DifferentiableOn ℂ (generating σ) (Metric.ball 0 (π^2)) :=
  DifferentiableOn.div (by fun_prop) sine_diff (fun _ hz => sine_ne hz)

theorem generating_neg (σ : ℝ) (ha : 0 < a) :
    generating σ (-(a:ℂ)^2) = ((a / Real.sinh a * Real.exp (-2*a^2/σ) : ℝ) : ℂ) := by
  have he := sine_sq ((a:ℂ)*Complex.I)
  rw [mul_pow,Complex.I_sq,mul_neg_one,Complex.sin_mul_I,← Complex.ofReal_sinh,
    ← mul_assoc] at he
  have h := mul_right_cancel₀ Complex.I_ne_zero he
  have hn : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hs : (Real.sinh a:ℂ) ≠ 0 := by exact_mod_cast (sinh_pos ha).ne'
  unfold generating
  push_cast
  rw [← Complex.ofReal_sinh,(eq_div_iff hn).mpr h,show 2 * (-(a:ℂ)^2) / σ = -2*(a:ℂ)^2/σ by ring]
  field_simp

theorem generating_pos (σ : ℝ) (ha : 0 < a) :
    generating σ ((a:ℂ)^2) = ((a / Real.sin a * Real.exp (2*a^2/σ) : ℝ) : ℂ) := by
  have hn : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have he := sine_sq (a:ℂ)
  unfold generating
  push_cast
  rw [(eq_div_iff hn).mpr he,div_div_eq_mul_div]
  ring

end KPZJT.Geometry.PartitionMass
