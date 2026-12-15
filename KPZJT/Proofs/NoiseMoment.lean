import KPZJT.Proofs.NoisePast
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

variable {Λ : Type*} [MeasurableSpace Λ] {P : Measure Λ} {X Y : Λ → ℝ} {n : ℕ}

theorem mem_pow_iff {E : Type*} [NormedAddCommGroup E] {X : Λ → E}
    (hn : n ≠ 0) (hx : AEStronglyMeasurable X P) :
    MemLp X (n:ℝ≥0∞) P ↔ Integrable (fun ω => ‖X ω‖^n) P := by
  simpa only [ENNReal.toReal_natCast,Real.rpow_natCast] using
    (integrable_norm_rpow_iff (p := n) hx (by positivity) (by simp)).symm

theorem lp_pow {E : Type*} [NormedAddCommGroup E] {X : Λ → E}
    (hn : n ≠ 0) (hx : AEStronglyMeasurable X P) :
    lpNorm X (n:ℝ≥0∞) P ^ n = ∫ ω, ‖X ω‖^n ∂P := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp) hx]
  simp only [ENNReal.toReal_natCast,Real.rpow_natCast]
  exact Real.rpow_inv_natCast_pow (by positivity) hn

theorem lp_even (hn : n ≠ 0) (he : Even n) (hx : AEStronglyMeasurable X P) :
    lpNorm X (n:ℝ≥0∞) P ^ n = ∫ ω, X ω ^ n ∂P := by
  simp only [lp_pow hn hx,Real.norm_eq_abs,he.pow_abs]

theorem even_int (hn : n ≠ 0) (he : Even n) (hx : MemLp X (n:ℝ≥0∞) P) :
    Integrable (fun ω => X ω ^ n) P := by
  simpa only [Real.norm_eq_abs,he.pow_abs] using hx.integrable_norm_pow hn

theorem indep_mem (hn : n ≠ 0) (hx : MemLp X (n:ℝ≥0∞) P) (hy : MemLp Y (n:ℝ≥0∞) P)
    (hind : IndepFun X Y P) : MemLp (fun ω => X ω * Y ω) (n:ℝ≥0∞) P := by
  rw [mem_pow_iff (X := fun ω => X ω * Y ω) hn (hx.aestronglyMeasurable.mul hy.aestronglyMeasurable)]
  simp_rw [norm_mul,mul_pow]
  exact (hind.comp (by fun_prop : Measurable (fun x : ℝ => ‖x‖^n))
    (by fun_prop : Measurable (fun x : ℝ => ‖x‖^n))).integrable_mul
    (hx.integrable_norm_pow hn) (hy.integrable_norm_pow hn)

theorem indep_norm (hn : n ≠ 0) (hx : MemLp X (n:ℝ≥0∞) P) (hy : MemLp Y (n:ℝ≥0∞) P)
    (hind : IndepFun X Y P) : lpNorm (fun ω => X ω * Y ω) (n:ℝ≥0∞) P =
      lpNorm X n P * lpNorm Y n P := by
  apply (pow_left_inj₀ lpNorm_nonneg (mul_nonneg lpNorm_nonneg lpNorm_nonneg) hn).mp
  rw [lp_pow (X := fun ω => X ω * Y ω) hn (hx.aestronglyMeasurable.mul hy.aestronglyMeasurable),mul_pow,lp_pow hn hx.aestronglyMeasurable,lp_pow hn hy.aestronglyMeasurable]
  simp_rw [norm_mul,mul_pow]
  exact (hind.comp (by fun_prop : Measurable (fun x : ℝ => ‖x‖^n))
    (by fun_prop : Measurable (fun x : ℝ => ‖x‖^n))).integral_fun_mul_eq_mul_integral
    (hx.integrable_norm_pow hn).1 (hy.integrable_norm_pow hn).1

theorem lp_sq (hx : AEStronglyMeasurable X P) : lpNorm X 2 P ^ 2 = ∫ ω, X ω ^ 2 ∂P := by
  simpa using lp_even (by decide : 2 ≠ 0) even_two hx

theorem indep_mem_two (hx : MemLp X 2 P) (hy : MemLp Y 2 P) (hind : IndepFun X Y P) :
    MemLp (fun ω => X ω * Y ω) 2 P := by
  simpa using indep_mem (by decide : 2 ≠ 0) (by simpa using hx) (by simpa using hy) hind

theorem indep_norm_two (hx : MemLp X 2 P) (hy : MemLp Y 2 P) (hind : IndepFun X Y P) :
    lpNorm (fun ω => X ω * Y ω) 2 P = lpNorm X 2 P * lpNorm Y 2 P := by
  simpa using indep_norm (by decide : 2 ≠ 0) (by simpa using hx) (by simpa using hy) hind

theorem sym_power (m : ℕ) (x y : ℝ) :
    (x+y)^(2*2^m) + (x-y)^(2*2^m) ≤ 2 * (x^2 + (2*(2:ℝ)^m-1)*y^2)^(2^m) := by
  induction m generalizing x y with
  | zero => norm_num; linarith
  | succ m ih =>
    have hc : 1 ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
    have he : (x^2+y^2)^2 + (2*(2:ℝ)^m-1)*(2*x*y)^2 ≤
        (x^2+(2*(2:ℝ)^(m+1)-1)*y^2)^2 := by
      rw [pow_succ (2:ℝ) m]
      nlinarith only [mul_nonneg (show 0 ≤ 8 * (2:ℝ)^m * (2*(2:ℝ)^m-1) by
        exact mul_nonneg (by positivity) (by linarith)) (show 0 ≤ y^4 by positivity)]
    have h := ih (x^2+y^2) (2*x*y)
    rw [show x^2+y^2+2*x*y=(x+y)^2 by ring,show x^2+y^2-2*x*y=(x-y)^2 by ring,
      ← pow_mul,← pow_mul] at h
    rw [show 2*2^(m+1) = 2*(2*2^m) by ring]
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [show (2:ℕ)^(m+1) = 2*2^m by ring,pow_mul]
    exact pow_le_pow_left₀ (add_nonneg (by positivity) (mul_nonneg (by linarith) (by positivity))) he _

theorem sym32 (x y : ℝ) : (x+y)^32 + (x-y)^32 ≤ 2 * (x^2 + 31*y^2)^16 := by
  have h := sym_power 4 x y
  norm_num at h
  exact h

end KPZJT.Robin
