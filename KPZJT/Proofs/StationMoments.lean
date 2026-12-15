import KPZJT.Proofs.StationHarmonic
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}


variable {A : Type*} [MeasurableSpace A] {μ ν : Measure A} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {X : A → ℝ} {B t x : ℝ}

def logJet : ℕ → ℝ → ℝ → ℝ
  | 0,t,x => Real.log (1+t*x)
  | n+1,t,x => (x/(1+t*x))^(n+1)

def logFactor : ℕ → ℝ
  | 0 => 1
  | n+1 => -(n+1:ℝ)

def logBall (B : ℝ) := {t : ℝ | |t| * B < 1/2}

theorem logBall_open (B : ℝ) : IsOpen (logBall B) :=
  isOpen_lt (continuous_abs.mul continuous_const) continuous_const

theorem logBall_mem (B : ℝ) : (0:ℝ) ∈ logBall B := by simp [logBall]

theorem logBall_bounds (ht : t ∈ logBall B) (hx : |x| ≤ B) :
    1/2 < 1+t*x ∧ 1+t*x < 2 := by
  have h := abs_lt.mp (show |t*x| < 1/2 from (abs_mul ..).trans_lt
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) ht))
  constructor <;> linarith

theorem jet_meas (hx : Measurable X) (n : ℕ) (t : ℝ) :
    Measurable (fun ω => logJet n t (X ω)) := by
  cases n <;> simp only [logJet] <;> fun_prop

theorem jet_bound (ht : t ∈ logBall B) (hx : |x| ≤ B) (n : ℕ) :
    ‖logJet n t x‖ ≤ 2 + (2*B)^n := by
  obtain ⟨hl,hr⟩ := logBall_bounds ht hx
  have hp : 0 < 1+t*x := by linarith
  cases n with
  | zero =>
    rw [logJet,Real.norm_eq_abs,pow_zero,abs_le]
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at h1
    have h2 : (1+t*x)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hp).mpr (by linarith)
    constructor <;> linarith [Real.log_le_sub_one_of_pos hp]
  | succ n =>
    rw [logJet,norm_pow,Real.norm_eq_abs,abs_div,abs_of_pos hp]
    refine (pow_le_pow_left₀ (by positivity) ?_ _).trans (le_add_of_nonneg_left (by norm_num))
    rw [div_le_iff₀ hp]
    nlinarith [abs_nonneg x]

theorem jet_deriv (ht : t ∈ logBall B) (hx : |x| ≤ B) (n : ℕ) :
    HasDerivAt (fun t => logJet n t x) (logFactor n * logJet (n+1) t x) t := by
  have he : 1+t*x ≠ 0 := ne_of_gt (by linarith [(logBall_bounds ht hx).1])
  have hd : HasDerivAt (fun t => 1+t*x) x t := by
    simpa using (((hasDerivAt_id' t).mul_const x).const_add 1)
  cases n with
  | zero => simpa only [logFactor,logJet,Nat.zero_add,pow_one,one_mul] using hd.log he
  | succ n =>
    have h : HasDerivAt (fun t => x/(1+t*x)) (-(x/(1+t*x))^2) t := by
      convert (hasDerivAt_const t x).div hd he using 1
      simp [div_pow]
      <;> ring
    convert h.pow (n+1) using 1
    · funext t; rfl
    simp only [logFactor,logJet,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    ring

theorem jet_integral_deriv (hx : Measurable X) (hb : ∀ ω, |X ω| ≤ B) (n : ℕ)
    (ht : t ∈ logBall B) :
    HasDerivAt (fun t => ∫ ω, logJet n t (X ω) ∂μ)
      (logFactor n * ∫ ω, logJet (n+1) t (X ω) ∂μ) t := by
  rw [← integral_const_mul]
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s ω => logJet n s (X ω)) (F' := fun s ω => logFactor n * logJet (n+1) s (X ω))
    (bound := fun _ => ‖logFactor n‖*(2+(2*B)^(n+1))) ((logBall_open B).mem_nhds ht)
    (Eventually.of_forall fun s => (jet_meas hx n s).aestronglyMeasurable)
    ((integrable_const (2+(2*B)^n)).mono' (jet_meas hx n t).aestronglyMeasurable
      (ae_of_all _ fun ω => jet_bound ht (hb ω) n))
    (measurable_const.mul (jet_meas hx _ t)).aestronglyMeasurable ?_
    (integrable_const _) (ae_of_all _ fun ω _ hs => jet_deriv hs (hb ω) n)).2
  filter_upwards with ω
  intro s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (jet_bound hs (hb ω) _) (norm_nonneg _)

theorem log_moments (hx : Measurable X) (hb : ∀ ω, |X ω| ≤ B)
    (h : ∀ t ∈ logBall B, (∫ ω, Real.log (1+t*X ω) ∂μ) = ∫ ω, Real.log (1+t*X ω) ∂ν)
    (n : ℕ) : (∫ ω, X ω ^ n ∂μ) = ∫ ω, X ω ^ n ∂ν := by
  have he (k : ℕ) : ∀ t ∈ logBall B, (∫ ω, logJet k t (X ω) ∂μ) =
      ∫ ω, logJet k t (X ω) ∂ν := by
    induction k with
    | zero => exact h
    | succ k ih =>
      intro t ht
      have h' := (jet_integral_deriv (μ := μ) hx hb k ht).unique
        ((jet_integral_deriv (μ := ν) hx hb k ht).congr_of_eventuallyEq
          (eventually_of_mem ((logBall_open B).mem_nhds ht) ih))
      exact mul_left_cancel₀ (by cases k with
        | zero => exact one_ne_zero
        | succ k => exact neg_ne_zero.mpr (by positivity : (k:ℝ)+1 ≠ 0) : logFactor k ≠ 0) h'
  cases n with
  | zero => simp
  | succ n => simpa [logJet] using he (n+1) 0 (logBall_mem B)

end Station
end KPZJT.Robin
