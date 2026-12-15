/-
Adapted from PaperLib.Analysis.QCalculus.QGamma in the pinned FormalPapers
revision 73c76b4ba5589d4214cc55baeacc7d3984d29c86, under Apache-2.0.
The product and finite-sum definitions are local to this development.
-/
module

public import KPZJT.Proofs.SpectralPairing
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

open Filter Finset
open scoped BigOperators Topology

namespace KPZJT
namespace QGammaProducts

def qPochhammer (a q : ℂ) (n : ℕ) : ℂ :=
  ∏ k ∈ range n, (1 - a * q^k)

theorem qPochhammer_def (a q : ℂ) (n : ℕ) :
    qPochhammer a q n = ∏ k ∈ range n, (1 - a * q^k) := rfl

theorem qPochhammer_succ_left (a q : ℂ) (n : ℕ) :
    qPochhammer a q (n+1) = (1-a) * qPochhammer (a*q) q n := by
  rw [qPochhammer_def, qPochhammer_def, Finset.prod_range_succ', pow_zero, mul_one, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [pow_succ', ← mul_assoc]

theorem qPochhammer_ne_zero_iff {a q : ℂ} {n : ℕ} :
    qPochhammer a q n ≠ 0 ↔ ∀ k < n, a * q^k ≠ 1 := by
  simp only [qPochhammer, Finset.prod_ne_zero_iff, Finset.mem_range, sub_ne_zero]
  exact forall₂_congr fun k _ => ne_comm

theorem qPochhammer_self_ne_zero_of_norm_lt_one {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    qPochhammer q q n ≠ 0 := by
  refine qPochhammer_ne_zero_iff.2 fun j _ h => ?_
  have hp : ‖q * q^j‖ < 1 := by
    rw [← pow_succ', norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero _)
  rwa [h, norm_one, lt_self_iff_false] at hp

noncomputable def qPochhammerInf (a q : ℂ) : ℂ :=
  ∏' n : ℕ, (1 - a * q^n)

theorem qPochhammerInf_real (a : ℂ) (q : ℝ) :
    qPochhammerInf a (q : ℂ) = KPZJT.qPochhammer q a := rfl

private theorem norm_summable {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) :
    Summable fun n : ℕ => ‖a * q^n‖ := by
  simpa only [norm_mul] using (summable_geometric_of_norm_lt_one hq).norm.mul_left ‖a‖

theorem qPochhammerInf_ne_zero_of_norm_lt_one {a q : ℂ} (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) :
    qPochhammerInf a q ≠ 0 := by
  apply tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => -(a * q^n))
  · intro n hn
    have hh : ‖a * q^n‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)).trans_lt ha
    rw [← sub_eq_add_neg, sub_eq_zero] at hn
    simp [← hn] at hh
  · simpa only [norm_neg] using norm_summable hq a

theorem qPochhammerInf_eq_mul_shift {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) :
    qPochhammerInf a q = (1-a) * qPochhammerInf (a*q) q := by
  have hs : Summable fun n : ℕ => ‖a * q^(n+1)‖ := by
    simpa only [Function.comp_def, Nat.succ_eq_add_one] using
      (norm_summable hq a).comp_injective Nat.succ_injective
  unfold qPochhammerInf
  rw [tprod_eq_zero_mul' (f := fun n : ℕ => 1-a*q^n) (multipliable_one_sub_of_summable hs),
    pow_zero, mul_one]
  apply congrArg ((1-a) * ·)
  apply tprod_congr
  intro n
  rw [pow_succ']
  ring

theorem tendsto_qPochhammer {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) :
    Tendsto (qPochhammer a q) atTop (𝓝 (qPochhammerInf a q)) :=
  (multipliable_one_sub_of_summable (norm_summable hq a)).hasProd.tendsto_prod_nat

end QGammaProducts

private def qNat (q : ℝ) (n : ℕ) : ℝ := ∑ j ∈ range n, q^j

private theorem one_sub_mul_qNat (q : ℝ) (n : ℕ) :
    (1-q) * qNat q n = 1-q^n := by
  rw [mul_comm]
  exact geom_sum_mul_neg q n

private theorem qNat_pos {q : ℝ} (hq : 0 ≤ q) {n : ℕ} (hn : 0 < n) :
    0 < qNat q n := by
  unfold qNat
  exact Finset.sum_pos' (fun i _ => pow_nonneg hq i)
    ⟨0, Finset.mem_range.mpr hn, by simp⟩

private theorem qNat_succ (q : ℝ) (n : ℕ) :
    qNat q (n+1) = 1 + q * qNat q n := by
  rw [qNat, Finset.sum_range_succ', pow_zero, add_comm, qNat, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => pow_succ' q j

/-! ### Definition and basic properties of the complex $q$-Gamma function -/

section Basic

/-- Jackson's complex $q$-Gamma function
$\Gamma_q(z) = (1 - q)^{1 - z} \frac{(q; q)_\infty}{(q^z; q)_\infty}$ for $q \in \mathbb{R}$
and $z \in \mathbb{C}$. -/
noncomputable def complexQGamma (q : ℝ) (z : ℂ) : ℂ :=
  ((1 - q : ℝ) : ℂ) ^ (1 - z) * QGammaProducts.qPochhammerInf (q : ℂ) (q : ℂ) /
    QGammaProducts.qPochhammerInf ((q : ℂ) ^ z) (q : ℂ)

/-- Defining quotient formula for `QCalculus.complexQGamma`. -/
theorem qGamma_def (q : ℝ) (z : ℂ) :
    complexQGamma q z =
      ((1 - q : ℝ) : ℂ) ^ (1 - z) * QGammaProducts.qPochhammerInf (q : ℂ) (q : ℂ) /
        QGammaProducts.qPochhammerInf ((q : ℂ) ^ z) (q : ℂ) := rfl

private lemma norm_ofReal_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ‖(q : ℂ)‖ < 1 := by
  rw [Complex.norm_of_nonneg hq0.le]; exact hq1

private lemma norm_cpow_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : 0 < z.re) :
    ‖(q : ℂ) ^ z‖ < 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]
  exact Real.rpow_lt_one hq0.le hq1 hz

private lemma qPochhammerInf_cpow_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : 0 < z.re) : QGammaProducts.qPochhammerInf ((q : ℂ) ^ z) (q : ℂ) ≠ 0 :=
  QGammaProducts.qPochhammerInf_ne_zero_of_norm_lt_one (norm_ofReal_lt_one hq0 hq1)
    (norm_cpow_lt_one hq0 hq1 hz)

/-- Unit evaluation $\Gamma_q(1) = 1$ for $0 < q < 1$. -/
@[simp, grind =]
theorem qGamma_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : complexQGamma q 1 = 1 := by
  have hq : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one hq0 hq1
  rw [qGamma_def, sub_self, Complex.cpow_zero, one_mul, Complex.cpow_one]
  exact div_self (QGammaProducts.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)

/-- Functional equation $\Gamma_q(z + 1) = \frac{1 - q^z}{1 - q}\,\Gamma_q(z)$ for $0 < q < 1$
and $\mathrm{Re}(z) > 0$. -/
theorem qGamma_add_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : 0 < z.re) :
    complexQGamma q (z + 1) = ((1 - (q : ℂ) ^ z) / (1 - (q : ℂ))) * complexQGamma q z := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one hq0 hq1
  have h1q_ne : ((1 - q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hq1).ne'
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hpow : ((1 - q : ℝ) : ℂ) ^ (1 - (z + 1)) = ((1 - q : ℝ) : ℂ) ^ (1 - z) / (1 - (q : ℂ)) := by
    rw [show (1 : ℂ) - (z + 1) = (1 - z) - 1 by ring, Complex.cpow_sub _ _ h1q_ne, Complex.cpow_one]
    push_cast; rfl
  have hqz : (q : ℂ) ^ (z + 1) = (q : ℂ) ^ z * (q : ℂ) := by
    rw [Complex.cpow_add _ _ hq_ne, Complex.cpow_one]
  have hshift := QGammaProducts.qPochhammerInf_eq_mul_shift hq_norm ((q : ℂ) ^ z)
  have h1qz_ne : 1 - (q : ℂ) ^ z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hlt := norm_cpow_lt_one hq0 hq1 hz
    rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hpoch_z1 : QGammaProducts.qPochhammerInf ((q : ℂ) ^ z * (q : ℂ)) (q : ℂ) ≠ 0 := by
    rw [← hqz]; exact qPochhammerInf_cpow_ne_zero hq0 hq1 (by simp; linarith)
  have h1q_ne' : (1 : ℂ) - (q : ℂ) ≠ 0 := by simpa using h1q_ne
  rw [qGamma_def, qGamma_def, hpow, hqz, hshift]
  field_simp [h1q_ne', h1qz_ne, hpoch_z1]

/-- Nonvanishing of $\Gamma_q(z)$ on the right half-plane $\mathrm{Re}(z) > 0$ for $0 < q < 1$. -/
theorem qGamma_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : 0 < z.re) :
    complexQGamma q z ≠ 0 := by
  have hq : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one hq0 hq1
  have h1q_ne : ((1 - q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hq1).ne'
  rw [qGamma_def]
  refine div_ne_zero (mul_ne_zero ?_ (QGammaProducts.qPochhammerInf_ne_zero_of_norm_lt_one hq hq))
    (qPochhammerInf_cpow_ne_zero hq0 hq1 hz)
  rw [Complex.cpow_def_of_ne_zero h1q_ne]
  exact Complex.exp_ne_zero _

/-- Continuity of $z \mapsto \Gamma_q(z)$ on the right half-plane $\{z \in \mathbb{C} :
\mathrm{Re}(z) > 0\}$ for $0 < q < 1$. -/
theorem continuousOn_qGamma {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ContinuousOn (complexQGamma q) {z : ℂ | 0 < z.re} := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have h1q_ne : ((1 - q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hq1).ne'
  have hpow1 : Continuous fun z : ℂ ↦ ((1 - q : ℝ) : ℂ) ^ (1 - z) :=
    Continuous.congr (by fun_prop) fun z ↦ (Complex.cpow_def_of_ne_zero h1q_ne (1 - z)).symm
  have hpowq : Continuous fun z : ℂ ↦ (q : ℂ) ^ z :=
    Continuous.congr (by fun_prop) fun z ↦ (Complex.cpow_def_of_ne_zero hq_ne z).symm
  have hden : Continuous fun z : ℂ ↦ QGammaProducts.qPochhammerInf ((q : ℂ) ^ z) (q : ℂ) :=
    ((continuous_iff_continuousAt.2 fun w =>
      (KPZJT.qPochhammer_analyticOnNhd hq0.le hq1 w (Set.mem_univ w)).continuousAt : Continuous (KPZJT.qPochhammer q))).comp hpowq
  have hnum : Continuous fun z : ℂ ↦
      ((1 - q : ℝ) : ℂ) ^ (1 - z) * QGammaProducts.qPochhammerInf (q : ℂ) (q : ℂ) :=
    hpow1.mul continuous_const
  exact (hnum.continuousOn.div hden.continuousOn
    fun z hz ↦ qPochhammerInf_cpow_ne_zero hq0 hq1 hz).congr fun _ _ ↦ rfl

end Basic

/-! ### Euler infinite-product representations of $\Gamma_q$ and $\Gamma$ -/

section EulerProducts

private noncomputable def eulerWeight (q : ℝ) (k : ℕ) : ℝ :=
  q ^ k * (1 - q) / (1 - q ^ k)

noncomputable def qBracket (q : ℝ) (z : ℂ) : ℂ :=
  (1 - (q : ℂ) ^ z) / (1 - (q : ℂ))

private noncomputable def qGammaLogTerm (q : ℝ) (z : ℂ) (k : ℕ) : ℂ :=
  z * Complex.log (1 + (eulerWeight q (k + 1) : ℂ)) -
    Complex.log (1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z)

private noncomputable def gammaLogTerm (z : ℂ) (k : ℕ) : ℂ :=
  z * Complex.log (1 + 1 / ((k + 1 : ℕ) : ℂ)) -
    Complex.log (1 + z / ((k + 1 : ℕ) : ℂ))

private lemma eulerWeight_eq_div_qInt {q : ℝ} (hq1 : q < 1) (k : ℕ) :
    eulerWeight q k = q ^ k / qNat q k := by
  have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  rw [eulerWeight, ← one_sub_mul_qNat, mul_comm (1 - q), mul_div_mul_right _ _ h1q]

private lemma eulerWeight_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k : ℕ} (hk : 0 < k) :
    0 < eulerWeight q k := by
  rw [eulerWeight_eq_div_qInt hq1]
  exact div_pos (pow_pos hq0 k) (qNat_pos hq0.le hk)

private lemma eulerWeight_lt_inv {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k : ℕ} (hk : 0 < k) :
    eulerWeight q k < 1 / (k : ℝ) := by
  rw [eulerWeight_eq_div_qInt hq1, div_lt_div_iff₀ (qNat_pos hq0.le hk) (by positivity), one_mul]
  have hlt : (k : ℝ) * q ^ k < qNat q k := by
    rw [qNat]
    calc (k : ℝ) * q ^ k = ∑ _j ∈ range k, q ^ k := by simp [sum_const]
      _ < ∑ j ∈ range k, q ^ j :=
        sum_lt_sum (fun j hj ↦ pow_le_pow_of_le_one hq0.le hq1.le (mem_range.mp hj).le)
          ⟨0, mem_range.mpr hk, by rw [pow_zero]; exact pow_lt_one₀ hq0.le hq1 hk.ne'⟩
  linarith

private lemma eulerWeight_le_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    eulerWeight q (k + 1) ≤ q ^ (k + 1) := by
  rw [eulerWeight_eq_div_qInt hq1]
  have hge1 : (1 : ℝ) ≤ qNat q (k + 1) := by
    rw [qNat_succ]
    have hnn : 0 ≤ qNat q k := by
      rw [qNat]; exact sum_nonneg fun _ _ ↦ pow_nonneg hq0.le _
    linarith [mul_nonneg hq0.le hnn]
  exact div_le_self (pow_nonneg hq0.le _) hge1

private lemma summable_eulerWeight {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable fun k : ℕ ↦ eulerWeight q (k + 1) := by
  have hgeom : Summable fun k : ℕ ↦ q ^ (k + 1) := by
    simpa only [pow_succ'] using (summable_geometric_of_lt_one hq0.le hq1).mul_left q
  exact hgeom.of_nonneg_of_le (fun k ↦ (eulerWeight_pos hq0 hq1 (Nat.succ_pos k)).le)
    (eulerWeight_le_pow hq0 hq1)

private lemma one_add_eulerWeight {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    1 + eulerWeight q (k + 1) = (1 - q ^ (k + 2)) / (1 - q ^ (k + 1)) := by
  have hden : 1 - q ^ (k + 1) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k))).ne'
  rw [eulerWeight]; field_simp [hden]; ring

private lemma one_add_eulerWeight_mul_qBracket {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ)
    (k : ℕ) :
    1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z =
      (1 - (q : ℂ) ^ z * (q : ℂ) ^ (k + 1)) / (1 - (q : ℂ) ^ (k + 1)) := by
  have h1q : (1 : ℂ) - (q : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hq1.ne).symm
  have h1qk : (1 : ℂ) - (q : ℂ) ^ (k + 1) ≠ 0 := by
    have hpos : 0 < 1 - q ^ (k + 1) := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k))
    exact_mod_cast hpos.ne'
  rw [eulerWeight, qBracket]; push_cast; field_simp [h1q, h1qk]; ring

private lemma one_add_eulerWeight_mul_qBracket_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : 0 < z.re) (k : ℕ) :
    1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z ≠ 0 := by
  rw [one_add_eulerWeight_mul_qBracket hq0 hq1 z k]
  have h1qk : (1 : ℂ) - (q : ℂ) ^ (k + 1) ≠ 0 := by
    have hpos : 0 < 1 - q ^ (k + 1) := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k))
    exact_mod_cast hpos.ne'
  refine div_ne_zero (sub_ne_zero.mpr fun h ↦ ?_) h1qk
  have hlt : ‖(q : ℂ) ^ z * (q : ℂ) ^ (k + 1)‖ < 1 := by
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg hq0.le]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ hq0.le hq1.le)).trans_lt (norm_cpow_lt_one hq0 hq1 hz)
  rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt

private lemma cexp_qGammaLogTerm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : 0 < z.re)
    (k : ℕ) :
    Complex.exp (qGammaLogTerm q z k) =
      (1 + (eulerWeight q (k + 1) : ℂ)) ^ z /
        (1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z) := by
  have h1w : (1 : ℂ) + (eulerWeight q (k + 1) : ℂ) ≠ 0 := by
    have hpos : 0 < 1 + eulerWeight q (k + 1) :=
      add_pos zero_lt_one (eulerWeight_pos hq0 hq1 (Nat.succ_pos k))
    exact_mod_cast hpos.ne'
  rw [qGammaLogTerm, Complex.exp_sub, Complex.exp_log
    (one_add_eulerWeight_mul_qBracket_ne_zero hq0 hq1 hz k),
    Complex.cpow_def_of_ne_zero h1w, mul_comm z]

private lemma summable_qGammaLogTerm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    Summable (qGammaLogTerm q z) := by
  have hw : Summable fun k : ℕ ↦ (eulerWeight q (k + 1) : ℂ) :=
    Complex.summable_ofReal.mpr (summable_eulerWeight hq0 hq1)
  exact ((Complex.summable_log_one_add_of_summable hw).mul_left z).sub
    (Complex.summable_log_one_add_of_summable (hw.mul_right (qBracket q z)))

private lemma hasProd_qGamma_euler {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : 0 < z.re) :
    HasProd
      (fun k : ℕ ↦ (1 + (eulerWeight q (k + 1) : ℂ)) ^ z /
        (1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z))
      (Complex.exp (∑' k : ℕ, qGammaLogTerm q z k)) :=
  (summable_qGammaLogTerm hq0 hq1 z).hasSum.cexp.congr fun _ ↦
    prod_congr rfl fun k _ ↦ cexp_qGammaLogTerm hq0 hq1 hz k

private lemma prod_one_add_eulerWeight_cpow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) (N : ℕ) :
    ∏ k ∈ range N, (1 + (eulerWeight q (k + 1) : ℂ)) ^ z =
      (((1 - q ^ (N + 1)) / (1 - q) : ℝ) : ℂ) ^ z := by
  induction N with
  | zero =>
    have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
    simp [div_self h1q]
  | succ N ih =>
    rw [prod_range_succ, ih]
    have hstep : (1 : ℂ) + (eulerWeight q (N + 1) : ℂ) =
        (((1 - q ^ (N + 2)) / (1 - q ^ (N + 1)) : ℝ) : ℂ) := by
      exact_mod_cast one_add_eulerWeight hq0 hq1 N
    rw [hstep]
    have hpos1 : 0 < (1 - q ^ (N + 1)) / (1 - q) :=
      div_pos (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero N))) (sub_pos.mpr hq1)
    have hpos2 : 0 < (1 - q ^ (N + 2)) / (1 - q ^ (N + 1)) :=
      div_pos (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero (N + 1))))
        (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero N)))
    rw [← Complex.mul_cpow_ofReal_nonneg hpos1.le hpos2.le, ← Complex.ofReal_mul]
    congr 2
    have hden : 1 - q ^ (N + 1) ≠ 0 :=
      (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero N))).ne'
    field_simp [hden]

private lemma partial_euler_prod_qGamma {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : 0 < z.re) (N : ℕ) :
    (qBracket q z)⁻¹ *
        ∏ k ∈ range N,
          (1 + (eulerWeight q (k + 1) : ℂ)) ^ z /
            (1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z) =
      ((1 - q : ℝ) : ℂ) ^ (1 - z) * ((1 - q ^ (N + 1) : ℝ) : ℂ) ^ z *
        (QGammaProducts.qPochhammer (q : ℂ) (q : ℂ) N /
          QGammaProducts.qPochhammer ((q : ℂ) ^ z) (q : ℂ) (N + 1)) := by
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have h1q_ne : ((1 - q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1q_pos.ne'
  have h1q_ne' : (1 : ℂ) - (q : ℂ) ≠ 0 := by simpa using h1q_ne
  have h1qz_ne : 1 - (q : ℂ) ^ z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hlt := norm_cpow_lt_one hq0 hq1 hz
    rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hden_prod :
      ∏ k ∈ range N, (1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z) =
        QGammaProducts.qPochhammer ((q : ℂ) ^ z * (q : ℂ)) (q : ℂ) N /
          QGammaProducts.qPochhammer (q : ℂ) (q : ℂ) N := by
    calc
      ∏ k ∈ range N, (1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z)
          = ∏ k ∈ range N, ((1 - (q : ℂ) ^ z * (q : ℂ) ^ (k + 1)) / (1 - (q : ℂ) ^ (k + 1))) :=
            prod_congr rfl fun k _ ↦ one_add_eulerWeight_mul_qBracket hq0 hq1 z k
      _ = (∏ k ∈ range N, (1 - (q : ℂ) ^ z * (q : ℂ) ^ (k + 1))) /
            ∏ k ∈ range N, (1 - (q : ℂ) ^ (k + 1)) := by rw [prod_div_distrib]
      _ = QGammaProducts.qPochhammer ((q : ℂ) ^ z * (q : ℂ)) (q : ℂ) N /
            QGammaProducts.qPochhammer (q : ℂ) (q : ℂ) N := by
            rw [QGammaProducts.qPochhammer_def, QGammaProducts.qPochhammer_def]
            congr 1
            · refine prod_congr rfl fun k _ ↦ ?_; rw [pow_succ', mul_assoc]
            · refine prod_congr rfl fun k _ ↦ ?_; rw [pow_succ']
  have hcpow_split :
      ((1 - q : ℝ) : ℂ) ^ (1 - z) * ((1 - q ^ (N + 1) : ℝ) : ℂ) ^ z =
        ((1 - q : ℝ) : ℂ) * (((1 - q ^ (N + 1)) / (1 - q) : ℝ) : ℂ) ^ z := by
    have hpos_rat : 0 < (1 - q ^ (N + 1)) / (1 - q) :=
      div_pos (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero N))) h1q_pos
    have hmul : ((1 - q ^ (N + 1) : ℝ) : ℂ) ^ z =
        ((1 - q : ℝ) : ℂ) ^ z * (((1 - q ^ (N + 1)) / (1 - q) : ℝ) : ℂ) ^ z := by
      rw [← Complex.mul_cpow_ofReal_nonneg h1q_pos.le hpos_rat.le, ← Complex.ofReal_mul,
        mul_div_cancel₀ _ h1q_pos.ne']
    rw [hmul, ← mul_assoc, ← Complex.cpow_add _ _ h1q_ne, sub_add_cancel, Complex.cpow_one]
  have hpoch_q : QGammaProducts.qPochhammer (q : ℂ) (q : ℂ) N ≠ 0 :=
    QGammaProducts.qPochhammer_self_ne_zero_of_norm_lt_one (norm_ofReal_lt_one hq0 hq1) N
  have hpoch_qz : QGammaProducts.qPochhammer ((q : ℂ) ^ z * (q : ℂ)) (q : ℂ) N ≠ 0 := by
    rw [QGammaProducts.qPochhammer_ne_zero_iff]
    intro k _ hk
    have hlt : ‖(q : ℂ) ^ z * (q : ℂ) * (q : ℂ) ^ k‖ < 1 := by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg hq0.le]
      have h1 : ‖(q : ℂ) ^ z‖ * q < 1 :=
        (mul_le_of_le_one_right (norm_nonneg _) hq1.le).trans_lt (norm_cpow_lt_one hq0 hq1 hz)
      exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq0.le hq1.le)).trans_lt h1
    rw [hk, norm_one] at hlt; exact lt_irrefl 1 hlt
  rw [prod_div_distrib, prod_one_add_eulerWeight_cpow hq0 hq1 z N, hden_prod,
    hcpow_split, QGammaProducts.qPochhammer_succ_left, qBracket]
  have h1q_cast : ((1 - q : ℝ) : ℂ) = 1 - (q : ℂ) := by push_cast; rfl
  rw [h1q_cast]
  field_simp [h1q_ne', h1qz_ne, hpoch_q, hpoch_qz]

private lemma qGamma_eq_inv_mul_exp_tsum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : 0 < z.re) :
    complexQGamma q z = (qBracket q z)⁻¹ * Complex.exp (∑' k : ℕ, qGammaLogTerm q z k) := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one hq0 hq1
  have hlim1 := (tendsto_const_nhds (x := (qBracket q z)⁻¹)).mul
    (hasProd_qGamma_euler hq0 hq1 hz).tendsto_prod_nat
  have h1qn : Tendsto (fun N : ℕ ↦ ((1 - q ^ (N + 1) : ℝ) : ℂ) ^ z) atTop (𝓝 (1 : ℂ)) := by
    have hreal : Tendsto (fun N : ℕ ↦ 1 - q ^ (N + 1)) atTop (𝓝 (1 : ℝ)) := by
      simpa only [Function.comp_def, sub_zero] using tendsto_const_nhds.sub
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp (tendsto_add_atTop_nat 1))
    have hbase : Tendsto (fun N : ℕ ↦ ((1 - q ^ (N + 1) : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
      simpa only [Function.comp_def, Complex.ofReal_one] using
        (Complex.continuous_ofReal.tendsto 1).comp hreal
    have hcont : ContinuousAt (fun w : ℂ ↦ w ^ z) 1 :=
      (Complex.hasStrictDerivAt_cpow_const Complex.one_mem_slitPlane).hasDerivAt.continuousAt
    simpa only [Function.comp_def, Complex.one_cpow] using hcont.tendsto.comp hbase
  have hpoch_num := QGammaProducts.tendsto_qPochhammer hq_norm (q : ℂ)
  have hpoch_den := (QGammaProducts.tendsto_qPochhammer hq_norm ((q : ℂ) ^ z)).comp
    (tendsto_add_atTop_nat 1)
  have hlim2 :
      Tendsto
        (fun N : ℕ ↦ ((1 - q : ℝ) : ℂ) ^ (1 - z) * ((1 - q ^ (N + 1) : ℝ) : ℂ) ^ z *
          (QGammaProducts.qPochhammer (q : ℂ) (q : ℂ) N /
            QGammaProducts.qPochhammer ((q : ℂ) ^ z) (q : ℂ) (N + 1)))
        atTop (𝓝 (complexQGamma q z)) := by
    have hcomb := ((tendsto_const_nhds (x := ((1 - q : ℝ) : ℂ) ^ (1 - z))).mul h1qn).mul
      (hpoch_num.div hpoch_den (qPochhammerInf_cpow_ne_zero hq0 hq1 hz))
    simpa only [Function.comp_def, Pi.div_apply, mul_one, ← mul_div_assoc, ← qGamma_def] using hcomb
  exact tendsto_nhds_unique hlim2 (hlim1.congr (partial_euler_prod_qGamma hq0 hq1 hz))

/-- Exact Euler infinite-product representation of `QCalculus.complexQGamma` on the right half-plane:
for $0 < q < 1$ and $\mathrm{Re}(z) > 0$,
$\Gamma_q(z) = [z]_q^{-1} \prod_{k=1}^\infty \frac{(1 + w_k)^z}{1 + w_k [z]_q}$,
where $w_k = \frac{q^k (1 - q)}{1 - q^k}$ and $[z]_q = \frac{1 - q^z}{1 - q}$. -/
theorem qGamma_eq_inv_mul_tprod {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : 0 < z.re) :
    complexQGamma q z =
      ((1 - (q : ℂ) ^ z) / (1 - (q : ℂ)))⁻¹ *
        ∏' k : ℕ,
          (1 + ((q ^ (k + 1) * (1 - q) / (1 - q ^ (k + 1)) : ℝ) : ℂ)) ^ z /
            (1 + ((q ^ (k + 1) * (1 - q) / (1 - q ^ (k + 1)) : ℝ) : ℂ) *
              ((1 - (q : ℂ) ^ z) / (1 - (q : ℂ)))) := by
  rw [qGamma_eq_inv_mul_exp_tsum hq0 hq1 hz, ← (hasProd_qGamma_euler hq0 hq1 hz).tprod_eq]
  rfl

private lemma norm_log_one_add_sub_self_le_sq {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖Complex.log (1 + u) - u‖ ≤ ‖u‖ ^ 2 := by
  have hu1 : ‖u‖ < 1 := hu.trans_lt one_half_lt_one
  have hinv : (1 - ‖u‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (sub_pos.mpr hu1) two_pos]; linarith
  refine (Complex.norm_log_one_add_sub_self_le hu1).trans ?_
  calc ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2 ≤ ‖u‖ ^ 2 * 2 / 2 := by gcongr
    _ = ‖u‖ ^ 2 := by ring

private lemma summable_gammaLogTerm (z : ℂ) : Summable (gammaLogTerm z) := by
  have hinv2 : Summable fun k : ℕ ↦ (‖z‖ + ‖z‖ ^ 2) / (((k + 1 : ℕ) : ℝ)) ^ 2 := by
    have hp : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2 := by
      simpa only [one_div] using Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    exact ((hp.comp_injective (add_left_injective 1)).mul_left (‖z‖ + ‖z‖ ^ 2)).congr fun k ↦ by
      simp [div_eq_mul_inv]
  refine hinv2.of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (‖z‖ + 1))
  filter_upwards [eventually_ge_atTop N] with k hk
  have hk_gt : 2 * (‖z‖ + 1) < ((k + 1 : ℕ) : ℝ) := by
    have : (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ_of_le hk
    linarith
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h1_half : ‖(1 : ℂ) / ((k + 1 : ℕ) : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_div, norm_one, Complex.norm_natCast, div_le_div_iff₀ hk_pos two_pos]
    linarith [norm_nonneg z]
  have hz_half : ‖z / ((k + 1 : ℕ) : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_natCast, div_le_div_iff₀ hk_pos two_pos]
    linarith [norm_nonneg z]
  have hsplit : gammaLogTerm z k =
      z * (Complex.log (1 + 1 / ((k + 1 : ℕ) : ℂ)) - 1 / ((k + 1 : ℕ) : ℂ)) -
        (Complex.log (1 + z / ((k + 1 : ℕ) : ℂ)) - z / ((k + 1 : ℕ) : ℂ)) := by
    rw [gammaLogTerm]; ring
  rw [hsplit]
  calc
    ‖z * (Complex.log (1 + 1 / ((k + 1 : ℕ) : ℂ)) - 1 / ((k + 1 : ℕ) : ℂ)) -
        (Complex.log (1 + z / ((k + 1 : ℕ) : ℂ)) - z / ((k + 1 : ℕ) : ℂ))‖
        ≤ ‖z‖ * ‖Complex.log (1 + 1 / ((k + 1 : ℕ) : ℂ)) - 1 / ((k + 1 : ℕ) : ℂ)‖ +
          ‖Complex.log (1 + z / ((k + 1 : ℕ) : ℂ)) - z / ((k + 1 : ℕ) : ℂ)‖ :=
          (norm_sub_le _ _).trans_eq (by rw [norm_mul])
    _ ≤ ‖z‖ * ‖(1 : ℂ) / ((k + 1 : ℕ) : ℂ)‖ ^ 2 + ‖z / ((k + 1 : ℕ) : ℂ)‖ ^ 2 :=
          add_le_add
            (mul_le_mul_of_nonneg_left (norm_log_one_add_sub_self_le_sq h1_half) (norm_nonneg z))
            (norm_log_one_add_sub_self_le_sq hz_half)
    _ = (‖z‖ + ‖z‖ ^ 2) / (((k + 1 : ℕ) : ℝ)) ^ 2 := by
          rw [norm_div, norm_one, Complex.norm_natCast, norm_div, Complex.norm_natCast]; ring

private lemma div_natCast_re (z : ℂ) (k : ℕ) : (z / ((k : ℕ) : ℂ)).re = z.re / (k : ℝ) := by
  rw [show ((k : ℕ) : ℂ) = ((k : ℝ) : ℂ) by simp, Complex.div_ofReal_re]

private lemma cexp_gammaLogTerm {z : ℂ} (hz : 0 < z.re) (k : ℕ) :
    Complex.exp (gammaLogTerm z k) =
      (1 + 1 / ((k + 1 : ℕ) : ℂ)) ^ z / (1 + z / ((k + 1 : ℕ) : ℂ)) := by
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h1_ne : (1 : ℂ) + 1 / ((k + 1 : ℕ) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < 1 + 1 / ((k + 1 : ℕ) : ℝ) := by positivity
    rw [show (1 : ℂ) + 1 / ((k + 1 : ℕ) : ℂ) = ((1 + 1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) by
      push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have hz_ne : (1 : ℂ) + z / ((k + 1 : ℕ) : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    rw [Complex.add_re, Complex.one_re, div_natCast_re, Complex.zero_re] at hre
    have : 0 < z.re / ((k + 1 : ℕ) : ℝ) := div_pos hz hk_pos
    linarith
  rw [gammaLogTerm, Complex.exp_sub, Complex.exp_log hz_ne, Complex.cpow_def_of_ne_zero h1_ne,
    mul_comm z]

private lemma hasProd_Gamma_euler {z : ℂ} (hz : 0 < z.re) :
    HasProd (fun k : ℕ ↦ (1 + 1 / ((k + 1 : ℕ) : ℂ)) ^ z / (1 + z / ((k + 1 : ℕ) : ℂ)))
      (Complex.exp (∑' k : ℕ, gammaLogTerm z k)) :=
  (summable_gammaLogTerm z).hasSum.cexp.congr fun _ ↦
    prod_congr rfl fun k _ ↦ cexp_gammaLogTerm hz k

private lemma prod_one_add_inv_cpow (z : ℂ) (N : ℕ) :
    ∏ k ∈ range N, (1 + 1 / ((k + 1 : ℕ) : ℂ)) ^ z = ((N + 1 : ℕ) : ℂ) ^ z := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prod_range_succ, ih]
    have hpos1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℂ) + 1 / ((N + 1 : ℕ) : ℂ) =
        ((((N + 2 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
      push_cast; field_simp; ring
    have hcast1 : ((N + 1 : ℕ) : ℂ) = (((N + 1 : ℕ) : ℝ) : ℂ) := by simp
    rw [hstep, hcast1, ← Complex.mul_cpow_ofReal_nonneg hpos1.le hpos2.le, ← Complex.ofReal_mul,
      mul_div_cancel₀ _ hpos1.ne', Complex.ofReal_natCast]

private lemma partial_euler_prod_Gamma {z : ℂ} (hz : 0 < z.re) {N : ℕ} (hN : 0 < N) :
    z⁻¹ * ∏ k ∈ range N, (1 + 1 / ((k + 1 : ℕ) : ℂ)) ^ z / (1 + z / ((k + 1 : ℕ) : ℂ)) =
      ((((N + 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ z * Complex.GammaSeq z N := by
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hrat_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) / (N : ℝ) := by positivity
  have hfac : ∀ M : ℕ, ∏ k ∈ range M, ((k + 1 : ℕ) : ℂ) = (M.factorial : ℂ) := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih => rw [prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring
  have hden : ∏ k ∈ range N, (1 + z / ((k + 1 : ℕ) : ℂ)) =
      (∏ k ∈ range N, (z + ((k + 1 : ℕ) : ℂ))) / (N.factorial : ℂ) := by
    rw [← hfac N, ← prod_div_distrib]
    refine prod_congr rfl fun k _ ↦ ?_
    have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp [hk]; ring
  have hcpow : ((N + 1 : ℕ) : ℂ) ^ z =
      ((((N + 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ z * (N : ℂ) ^ z := by
    have h1 : (N : ℂ) = ((N : ℝ) : ℂ) := by simp
    rw [h1, ← Complex.mul_cpow_ofReal_nonneg hrat_pos.le hN_pos.le, ← Complex.ofReal_mul,
      div_mul_cancel₀ _ hN_pos.ne']
    simp
  have hprod_shift : z * ∏ k ∈ range N, (z + ((k + 1 : ℕ) : ℂ)) =
      ∏ j ∈ range (N + 1), (z + (j : ℂ)) := by
    rw [prod_range_succ', Nat.cast_zero, add_zero, mul_comm]
  rw [prod_div_distrib, prod_one_add_inv_cpow z N, hden, hcpow, Complex.GammaSeq, ← hprod_shift]
  have hprod_ne : ∏ k ∈ range N, (z + ((k + 1 : ℕ) : ℂ)) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun k _ h ↦ ?_
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
  have hfac_ne : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  field_simp [hz_ne, hprod_ne, hfac_ne]

private lemma Gamma_eq_inv_mul_exp_tsum {z : ℂ} (hz : 0 < z.re) :
    Complex.Gamma z = z⁻¹ * Complex.exp (∑' k : ℕ, gammaLogTerm z k) := by
  have hlim1 := (tendsto_const_nhds (x := z⁻¹)).mul (hasProd_Gamma_euler hz).tendsto_prod_nat
  have hrat_tend :
      Tendsto (fun N : ℕ ↦ ((((N + 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ z) atTop (𝓝 (1 : ℂ)) := by
    have hreal : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (1 : ℝ)) := by
      have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) + 1 / (N : ℝ)) atTop (𝓝 (1 : ℝ)) := by
        simpa only [add_zero] using tendsto_const_nhds.add
          (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine hinv.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      push_cast; field_simp [hN']
    have hcont : ContinuousAt (fun w : ℂ ↦ w ^ z) 1 :=
      (Complex.hasStrictDerivAt_cpow_const Complex.one_mem_slitPlane).hasDerivAt.continuousAt
    simpa only [Function.comp_def, Complex.ofReal_one, Complex.one_cpow] using
      hcont.tendsto.comp ((Complex.continuous_ofReal.tendsto 1).comp hreal)
  have hlim2 :
      Tendsto (fun N : ℕ ↦ ((((N + 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ z * Complex.GammaSeq z N)
        atTop (𝓝 (Complex.Gamma z)) := by
    simpa only [one_mul] using hrat_tend.mul (Complex.GammaSeq_tendsto_Gamma z)
  have hlim1' :
      Tendsto (fun N : ℕ ↦ ((((N + 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ z * Complex.GammaSeq z N)
        atTop (𝓝 (z⁻¹ * Complex.exp (∑' k : ℕ, gammaLogTerm z k))) := by
    refine hlim1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact partial_euler_prod_Gamma hz hN
  exact tendsto_nhds_unique hlim2 hlim1'

/-- Euler's infinite-product formula for `Complex.Gamma` on the right half-plane:
for $\mathrm{Re}(z) > 0$,
$\Gamma(z) = z^{-1} \prod_{k=1}^\infty \frac{(1 + 1 / k)^z}{1 + z / k}$. -/
theorem Gamma_eq_inv_mul_tprod {z : ℂ} (hz : 0 < z.re) :
    Complex.Gamma z =
      z⁻¹ * ∏' k : ℕ, (1 + 1 / ((k + 1 : ℕ) : ℂ)) ^ z / (1 + z / ((k + 1 : ℕ) : ℂ)) := by
  rw [Gamma_eq_inv_mul_exp_tsum hz, ← (hasProd_Gamma_euler hz).tprod_eq]

end EulerProducts

/-! ### Locally uniform classical limit $\Gamma_q \to \Gamma$ as $q \to 1^-$ -/

section ClassicalLimit

private lemma tendsto_one_sub_nhdsLT_one :
    Tendsto (fun q : ℝ ↦ 1 - q) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hid : Tendsto (fun q : ℝ ↦ q) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hid

private lemma one_sub_mul_tsum_eulerWeight_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) :
    (1 - q) * ∑' k : ℕ, eulerWeight q (k + 1) ≤ (1 - q) * (N : ℝ) + 1 / ((N + 1 : ℕ) : ℝ) := by
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hsum : Summable fun k : ℕ ↦ eulerWeight q (k + 1) := summable_eulerWeight hq0 hq1
  have hsplit := hsum.sum_add_tsum_nat_add N
  have hhead : ∑ k ∈ range N, eulerWeight q (k + 1) ≤ (N : ℝ) := by
    calc
      ∑ k ∈ range N, eulerWeight q (k + 1)
          ≤ ∑ _k ∈ range N, (1 : ℝ) :=
            sum_le_sum fun k _ ↦ (eulerWeight_lt_inv hq0 hq1 (Nat.succ_pos k)).le.trans
              (div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos k) (by positivity))
      _ = (N : ℝ) := by simp
  have hden_pos : 0 < 1 - q ^ (N + 1) := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero N))
  have htail_le :
      ∀ j : ℕ, eulerWeight q (j + N + 1) ≤ ((1 - q) / (1 - q ^ (N + 1))) * (q ^ (N + 1) * q ^ j) :=
    fun j ↦ by
      rw [eulerWeight]
      have hpow_le : q ^ (j + N + 1) ≤ q ^ (N + 1) :=
        pow_le_pow_of_le_one hq0.le hq1.le (by omega)
      have hden_le : 1 - q ^ (N + 1) ≤ 1 - q ^ (j + N + 1) := by linarith
      calc
        q ^ (j + N + 1) * (1 - q) / (1 - q ^ (j + N + 1))
            ≤ q ^ (j + N + 1) * (1 - q) / (1 - q ^ (N + 1)) :=
              div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
        _ = ((1 - q) / (1 - q ^ (N + 1))) * (q ^ (N + 1) * q ^ j) := by
              rw [show j + N + 1 = (N + 1) + j by omega, pow_add]; ring
  have hgeom : Summable fun j : ℕ ↦ ((1 - q) / (1 - q ^ (N + 1))) * (q ^ (N + 1) * q ^ j) :=
    ((summable_geometric_of_lt_one hq0.le hq1).mul_left (q ^ (N + 1))).mul_left _
  have htail_sum :
      ∑' j : ℕ, eulerWeight q (j + N + 1) ≤ q ^ (N + 1) / (1 - q ^ (N + 1)) := by
    have hshift : Summable fun j : ℕ ↦ eulerWeight q (j + N + 1) :=
      hsum.comp_injective (add_left_injective N)
    calc
      ∑' j : ℕ, eulerWeight q (j + N + 1)
          ≤ ∑' j : ℕ, ((1 - q) / (1 - q ^ (N + 1))) * (q ^ (N + 1) * q ^ j) :=
            hshift.tsum_le_tsum htail_le hgeom
      _ = ((1 - q) / (1 - q ^ (N + 1))) * (q ^ (N + 1) * (1 - q)⁻¹) := by
            rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1]
      _ = q ^ (N + 1) / (1 - q ^ (N + 1)) := by field_simp [h1q_pos.ne', hden_pos.ne']
  have htail_mul :
      (1 - q) * ∑' j : ℕ, eulerWeight q (j + N + 1) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by
    calc
      (1 - q) * ∑' j : ℕ, eulerWeight q (j + N + 1)
          ≤ (1 - q) * (q ^ (N + 1) / (1 - q ^ (N + 1))) :=
            mul_le_mul_of_nonneg_left htail_sum h1q_pos.le
      _ = eulerWeight q (N + 1) := by rw [eulerWeight]; ring
      _ ≤ 1 / ((N + 1 : ℕ) : ℝ) := (eulerWeight_lt_inv hq0 hq1 (Nat.succ_pos N)).le
  rw [← hsplit, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left hhead h1q_pos.le) htail_mul

private lemma tendsto_one_sub_mul_tsum_eulerWeight :
    Tendsto (fun q : ℝ ↦ (1 - q) * ∑' k : ℕ, eulerWeight q (k + 1)) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
  have h1q_tend : Tendsto (fun q : ℝ ↦ (1 - q) * (N : ℝ)) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using tendsto_one_sub_nhdsLT_one.mul_const (N : ℝ)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
    h1q_tend.eventually (gt_mem_nhds (half_pos hε))] with q hq hNsmall
  have hnn : 0 ≤ (1 - q) * ∑' k : ℕ, eulerWeight q (k + 1) :=
    mul_nonneg (sub_pos.mpr hq.2).le
      (tsum_nonneg fun k ↦ (eulerWeight_pos hq.1 hq.2 (Nat.succ_pos k)).le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hle := one_sub_mul_tsum_eulerWeight_le hq.1 hq.2 N
  have hN' : 1 / ((N + 1 : ℕ) : ℝ) < ε / 2 := by simpa only [Nat.cast_add, Nat.cast_one] using hN
  linarith

private lemma tendsto_eulerWeight (k : ℕ) :
    Tendsto (fun q : ℝ ↦ eulerWeight q (k + 1)) (𝓝[<] (1 : ℝ)) (𝓝 (1 / ((k + 1 : ℕ) : ℝ))) := by
  have hid : Tendsto (fun q : ℝ ↦ q) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun q : ℝ ↦ q ^ (k + 1)) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
    simpa only [one_pow] using hid.pow (k + 1)
  have hden : Tendsto (fun q : ℝ ↦ qNat q (k + 1)) (𝓝[<] (1 : ℝ))
      (𝓝 (((k + 1 : ℕ) : ℝ))) := by
    have hsum : Tendsto (fun q : ℝ ↦ ∑ i ∈ range (k + 1), q ^ i) (𝓝[<] (1 : ℝ))
        (𝓝 (∑ _i ∈ range (k + 1), (1 : ℝ))) :=
      tendsto_finsetSum (range (k + 1)) fun i _ ↦ by simpa only [one_pow] using hid.pow i
    simpa only [qNat, sum_const, card_range, nsmul_eq_mul, mul_one] using hsum
  have hdiv := hnum.div hden (by positivity)
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact (eulerWeight_eq_div_qInt hq (k + 1)).symm

private lemma norm_qBracket_sub_le_lower {q : ℝ} (hq_half : 1 / 2 ≤ q) (hq1 : q < 1) {z : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hz : -R ≤ z.re) :
    ‖qBracket q z - z‖ ≤ ((1 / 2 : ℝ) ^ (-R-2)) * ‖z‖ * (‖z‖ + 1) * (1 - q) := by
  have hq0 : 0 < q := lt_of_lt_of_le one_half_pos hq_half
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hinner : ∀ t ∈ Set.Icc q 1, ‖(t : ℂ) ^ (z - 1) - 1‖ ≤ ((1 / 2 : ℝ) ^ (-R-2)) * (‖z‖ + 1) * (1 - q) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hq0 ht.1
    have hderiv : ∀ u ∈ Set.Icc t 1,
        HasDerivWithinAt (fun s : ℝ ↦ (s : ℂ) ^ (z - 1))
          ((z - 1) * (u : ℂ) ^ (z - 2)) (Set.Icc t 1) u := fun u hu ↦ by
      have hu0 : 0 < u := lt_of_lt_of_le ht0 hu.1
      have h := (Complex.hasStrictDerivAt_cpow_const (c := z - 1)
        (Complex.ofReal_mem_slitPlane.mpr hu0)).hasDerivAt.comp_ofReal.hasDerivWithinAt
        (s := Set.Icc t 1)
      simpa only [show z - 1 - 1 = z - 2 by ring] using h
    have hbound : ∀ u ∈ Set.Icc t 1, ‖(z - 1) * (u : ℂ) ^ (z - 2)‖ ≤ ((1 / 2 : ℝ) ^ (-R-2)) * (‖z‖ + 1) := fun u hu ↦ by
      have hu_half : 1 / 2 ≤ u := hq_half.trans (ht.1.trans hu.1)
      have hu0 : 0 < u := lt_of_lt_of_le one_half_pos hu_half
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.sub_re,
        show (2 : ℂ).re = 2 by norm_num]
      have hpow_le : u ^ (z.re - 2) ≤ ((1 / 2 : ℝ) ^ (-R-2)) := calc
        u ^ (z.re - 2) ≤ u ^ (-R-2) :=
          Real.rpow_le_rpow_of_exponent_ge hu0 hu.2 (by linarith)
        _ ≤ (1 / 2 : ℝ) ^ (-R-2) :=
          Real.rpow_le_rpow_of_nonpos one_half_pos hu_half (by linarith)
      have hz1 : ‖z - 1‖ ≤ ‖z‖ + 1 := by simpa only [norm_one] using norm_sub_le z 1
      calc ‖z - 1‖ * u ^ (z.re - 2) ≤ (‖z‖ + 1) * ((1 / 2 : ℝ) ^ (-R-2)) :=
            mul_le_mul hz1 hpow_le (Real.rpow_nonneg hu0.le _) (by positivity)
        _ = ((1 / 2 : ℝ) ^ (-R-2)) * (‖z‖ + 1) := by ring
    have hmvt := (convex_Icc t 1).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      (Set.right_mem_Icc.mpr ht.2) (Set.left_mem_Icc.mpr ht.2)
    rw [Complex.ofReal_one, Complex.one_cpow, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr ht.2)] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left (by linarith [ht.1]) (by positivity))
  have hderiv_f : ∀ u ∈ Set.Icc q 1,
      HasDerivWithinAt (fun s : ℝ ↦ (s : ℂ) ^ z - z * (s : ℂ))
        (z * ((u : ℂ) ^ (z - 1) - 1)) (Set.Icc q 1) u := fun u hu ↦ by
    have hu0 : 0 < u := lt_of_lt_of_le hq0 hu.1
    have h1 : HasDerivWithinAt (fun s : ℝ ↦ (s : ℂ) ^ z) (z * (u : ℂ) ^ (z - 1)) (Set.Icc q 1) u :=
      (Complex.hasStrictDerivAt_cpow_const (c := z)
        (Complex.ofReal_mem_slitPlane.mpr hu0)).hasDerivAt.comp_ofReal.hasDerivWithinAt
    have h2 : HasDerivWithinAt (fun s : ℝ ↦ z * (s : ℂ)) z (Set.Icc q 1) u := by
      have hclm := ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul z).hasDerivWithinAt
        (s := Set.Icc q 1)
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using hclm
    simpa only [mul_sub, mul_one] using h1.fun_sub h2
  have hbound_f : ∀ u ∈ Set.Icc q 1,
      ‖z * ((u : ℂ) ^ (z - 1) - 1)‖ ≤ ((1 / 2 : ℝ) ^ (-R-2)) * ‖z‖ * (‖z‖ + 1) * (1 - q) := fun u hu ↦ by
    rw [norm_mul]
    calc ‖z‖ * ‖(u : ℂ) ^ (z - 1) - 1‖ ≤ ‖z‖ * (((1 / 2 : ℝ) ^ (-R-2)) * (‖z‖ + 1) * (1 - q)) :=
          mul_le_mul_of_nonneg_left (hinner u hu) (norm_nonneg z)
      _ = ((1 / 2 : ℝ) ^ (-R-2)) * ‖z‖ * (‖z‖ + 1) * (1 - q) := by ring
  have hmvt := (convex_Icc q 1).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv_f hbound_f
    (Set.left_mem_Icc.mpr hq1.le) (Set.right_mem_Icc.mpr hq1.le)
  rw [Complex.ofReal_one, Complex.one_cpow, mul_one, Real.norm_of_nonneg h1q_pos.le] at hmvt
  have h1q_ne : (1 : ℂ) - (q : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hq1.ne).symm
  have hfactor : ((1 : ℂ) - z) - ((q : ℂ) ^ z - z * (q : ℂ)) =
      ((1 - q : ℝ) : ℂ) * (qBracket q z - z) := by
    rw [qBracket]; push_cast; field_simp [h1q_ne]; ring
  rw [hfactor, norm_mul, Complex.norm_of_nonneg h1q_pos.le] at hmvt
  exact le_of_mul_le_mul_left (by linarith) h1q_pos

private lemma norm_qBracket_sub_le {q : ℝ} (hq_half : 1 / 2 ≤ q) (hq1 : q < 1) {z : ℂ}
    (hz : 0 ≤ z.re) :
    ‖qBracket q z - z‖ ≤ 4 * ‖z‖ * (‖z‖ + 1) * (1 - q) := by
  have h := norm_qBracket_sub_le_lower hq_half hq1
    (R := 0) (by norm_num) (by simpa using hz)
  norm_num at h
  exact h

private lemma norm_log_sub_log_le_of_re_ge_half {w₁ w₂ : ℂ} (h₁ : 1 / 2 ≤ w₁.re)
    (h₂ : 1 / 2 ≤ w₂.re) : ‖Complex.log w₁ - Complex.log w₂‖ ≤ 2 * ‖w₁ - w₂‖ := by
  let S : Set ℂ := {w : ℂ | (1 / 2 : ℝ) ≤ w.re}
  have hS_conv : Convex ℝ S := by
    intro u hu v hv a b ha hb hab
    change (1 / 2 : ℝ) ≤ u.re at hu
    change (1 / 2 : ℝ) ≤ v.re at hv
    change (1 / 2 : ℝ) ≤ (a • u + b • v).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith
  have hderiv : ∀ w ∈ S, HasDerivWithinAt Complex.log w⁻¹ S w := fun w hw ↦
    (Complex.hasDerivAt_log (Or.inl (lt_of_lt_of_le one_half_pos hw))).hasDerivWithinAt
  have hbound : ∀ w ∈ S, ‖w⁻¹‖ ≤ (2 : ℝ) := fun w hw ↦ by
    change (1 / 2 : ℝ) ≤ w.re at hw
    rw [norm_inv]
    have hre_le : w.re ≤ ‖w‖ := Complex.re_le_norm w
    rw [inv_le_comm₀ (lt_of_lt_of_le one_half_pos (hw.trans hre_le)) two_pos]
    linarith [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  exact hS_conv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound h₂ h₁

private lemma norm_qGammaLogTerm_sub_head_le {q M : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz_pos : 0 < z.re) (hz_le : ‖z‖ ≤ M)
    (hqbr_diff : ‖qBracket q z - z‖ ≤ 4 * M * (M + 1) * (1 - q)) {k : ℕ}
    (hu_small : M * |eulerWeight q (k + 1) - 1 / ((k + 1 : ℕ) : ℝ)| +
      4 * M * (M + 1) * (1 - q) ≤ 1 / 2) :
    ‖qGammaLogTerm q z k - gammaLogTerm z k‖ ≤
      4 * M * |eulerWeight q (k + 1) - 1 / ((k + 1 : ℕ) : ℝ)| +
        8 * M * (M + 1) * (1 - q) := by
  have hM_nn : 0 ≤ M := (norm_nonneg z).trans hz_le
  have hw_pos : 0 < eulerWeight q (k + 1) := eulerWeight_pos hq0 hq1 (Nat.succ_pos k)
  have hw_le1 : eulerWeight q (k + 1) ≤ 1 :=
    (eulerWeight_lt_inv hq0 hq1 (Nat.succ_pos k)).le.trans
      (div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos k) (by positivity))
  have hre_w1 : (1 / 2 : ℝ) ≤ (1 + (eulerWeight q (k + 1) : ℂ)).re := by
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re]; linarith
  have hre_w2 : (1 / 2 : ℝ) ≤ (1 + 1 / ((k + 1 : ℕ) : ℂ)).re := by
    rw [Complex.add_re, Complex.one_re, div_natCast_re, Complex.one_re]
    have : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hlog1 :
      ‖Complex.log (1 + (eulerWeight q (k + 1) : ℂ)) -
          Complex.log (1 + 1 / ((k + 1 : ℕ) : ℂ))‖ ≤
        2 * |eulerWeight q (k + 1) - 1 / ((k + 1 : ℕ) : ℝ)| := by
    refine (norm_log_sub_log_le_of_re_ge_half hre_w1 hre_w2).trans_eq ?_
    congr 1
    have heq : (1 + (eulerWeight q (k + 1) : ℂ)) - (1 + 1 / ((k + 1 : ℕ) : ℂ)) =
        ((eulerWeight q (k + 1) - 1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
  have hu_diff :
      ‖(1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z) -
          (1 + z / ((k + 1 : ℕ) : ℂ))‖ ≤
        M * |eulerWeight q (k + 1) - 1 / ((k + 1 : ℕ) : ℝ)| + 4 * M * (M + 1) * (1 - q) := by
    have hdecomp :
        (1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z) - (1 + z / ((k + 1 : ℕ) : ℂ)) =
          ((eulerWeight q (k + 1) - 1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * z +
            (eulerWeight q (k + 1) : ℂ) * (qBracket q z - z) := by push_cast; ring
    rw [hdecomp]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul,
      Complex.norm_of_nonneg hw_pos.le]
    have h1 : |eulerWeight q (k + 1) - 1 / ((k + 1 : ℕ) : ℝ)| * ‖z‖ ≤
        M * |eulerWeight q (k + 1) - 1 / ((k + 1 : ℕ) : ℝ)| := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hz_le (abs_nonneg _)
    have h2 : eulerWeight q (k + 1) * ‖qBracket q z - z‖ ≤ 4 * M * (M + 1) * (1 - q) :=
      (mul_le_of_le_one_left (norm_nonneg _) hw_le1).trans hqbr_diff
    linarith
  have hre_u2 : (1 : ℝ) ≤ (1 + z / ((k + 1 : ℕ) : ℂ)).re := by
    rw [Complex.add_re, Complex.one_re, div_natCast_re]
    have : 0 < z.re / ((k + 1 : ℕ) : ℝ) := div_pos hz_pos (by positivity)
    linarith
  have hre_u1 : (1 / 2 : ℝ) ≤ (1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z).re := by
    have hre_diff := (Complex.abs_re_le_norm _).trans (hu_diff.trans hu_small)
    rw [Complex.sub_re] at hre_diff
    linarith [(abs_le.mp hre_diff).1]
  have hlog2 :
      ‖Complex.log (1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z) -
          Complex.log (1 + z / ((k + 1 : ℕ) : ℂ))‖ ≤
        2 * (M * |eulerWeight q (k + 1) - 1 / ((k + 1 : ℕ) : ℝ)| +
          4 * M * (M + 1) * (1 - q)) :=
    (norm_log_sub_log_le_of_re_ge_half hre_u1 (by linarith)).trans
      (mul_le_mul_of_nonneg_left hu_diff zero_le_two)
  have hsplit : qGammaLogTerm q z k - gammaLogTerm z k =
      z * (Complex.log (1 + (eulerWeight q (k + 1) : ℂ)) -
          Complex.log (1 + 1 / ((k + 1 : ℕ) : ℂ))) -
        (Complex.log (1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z) -
          Complex.log (1 + z / ((k + 1 : ℕ) : ℂ))) := by
    rw [qGammaLogTerm, gammaLogTerm]; ring
  rw [hsplit]
  have htri := norm_sub_le
    (z * (Complex.log (1 + (eulerWeight q (k + 1) : ℂ)) -
        Complex.log (1 + 1 / ((k + 1 : ℕ) : ℂ))))
    (Complex.log (1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z) -
        Complex.log (1 + z / ((k + 1 : ℕ) : ℂ)))
  rw [norm_mul] at htri
  have hmul1 := mul_le_mul hz_le hlog1 (norm_nonneg _) hM_nn
  linarith

private lemma norm_qGammaLogTerm_sub_tail_le {q M : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz_le : ‖z‖ ≤ M) (hqbr_diff : ‖qBracket q z - z‖ ≤ 4 * M * (M + 1) * (1 - q))
    (hqbr_le : ‖qBracket q z‖ ≤ M + 1) {k : ℕ} (hk_gt : 2 * (M + 1) < ((k + 1 : ℕ) : ℝ)) :
    ‖qGammaLogTerm q z k - gammaLogTerm z k‖ ≤
      4 * M * (M + 1) * (1 - q) * eulerWeight q (k + 1) +
        (2 * (M + (M + 1) ^ 2)) * (1 / (((k + 1 : ℕ) : ℝ)) ^ 2) := by
  have hM_nn : 0 ≤ M := (norm_nonneg z).trans hz_le
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hw_pos : 0 < eulerWeight q (k + 1) := eulerWeight_pos hq0 hq1 (Nat.succ_pos k)
  have hw_lt : eulerWeight q (k + 1) < 1 / ((k + 1 : ℕ) : ℝ) :=
    eulerWeight_lt_inv hq0 hq1 (Nat.succ_pos k)
  have hw_half : ‖(eulerWeight q (k + 1) : ℂ)‖ ≤ 1 / 2 := by
    rw [Complex.norm_of_nonneg hw_pos.le]
    exact hw_lt.le.trans (by rw [div_le_div_iff₀ hk_pos two_pos]; linarith)
  have hwb_half : ‖(eulerWeight q (k + 1) : ℂ) * qBracket q z‖ ≤ 1 / 2 := by
    rw [norm_mul, Complex.norm_of_nonneg hw_pos.le]
    calc eulerWeight q (k + 1) * ‖qBracket q z‖
        ≤ (1 / ((k + 1 : ℕ) : ℝ)) * (M + 1) :=
          mul_le_mul hw_lt.le hqbr_le (norm_nonneg _) (by positivity)
      _ ≤ 1 / 2 := by rw [one_div_mul_eq_div, div_le_div_iff₀ hk_pos two_pos]; linarith
  have h1_half : ‖(1 : ℂ) / ((k + 1 : ℕ) : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_div, norm_one, Complex.norm_natCast, div_le_div_iff₀ hk_pos two_pos]; linarith
  have hz_half : ‖z / ((k + 1 : ℕ) : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_natCast, div_le_div_iff₀ hk_pos two_pos]; linarith
  have hLq_split : qGammaLogTerm q z k =
      (eulerWeight q (k + 1) : ℂ) * (z - qBracket q z) +
        z * (Complex.log (1 + (eulerWeight q (k + 1) : ℂ)) - (eulerWeight q (k + 1) : ℂ)) -
        (Complex.log (1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z) -
          (eulerWeight q (k + 1) : ℂ) * qBracket q z) := by
    rw [qGammaLogTerm]; ring
  have hLq_le :
      ‖qGammaLogTerm q z k‖ ≤
        4 * M * (M + 1) * (1 - q) * eulerWeight q (k + 1) +
          (M + (M + 1) ^ 2) / (((k + 1 : ℕ) : ℝ)) ^ 2 := by
    rw [hLq_split]
    have h1 : ‖(eulerWeight q (k + 1) : ℂ) * (z - qBracket q z)‖ ≤
        4 * M * (M + 1) * (1 - q) * eulerWeight q (k + 1) := by
      rw [norm_mul, Complex.norm_of_nonneg hw_pos.le, norm_sub_rev, mul_comm]
      exact mul_le_mul_of_nonneg_right hqbr_diff hw_pos.le
    have h2 : ‖z * (Complex.log (1 + (eulerWeight q (k + 1) : ℂ)) -
          (eulerWeight q (k + 1) : ℂ))‖ ≤ M / (((k + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [norm_mul]
      calc ‖z‖ * ‖Complex.log (1 + (eulerWeight q (k + 1) : ℂ)) - (eulerWeight q (k + 1) : ℂ)‖
          ≤ M * ‖(eulerWeight q (k + 1) : ℂ)‖ ^ 2 :=
            mul_le_mul hz_le (norm_log_one_add_sub_self_le_sq hw_half) (norm_nonneg _) hM_nn
        _ ≤ M * (1 / ((k + 1 : ℕ) : ℝ)) ^ 2 := by
            rw [Complex.norm_of_nonneg hw_pos.le]; gcongr
        _ = M / (((k + 1 : ℕ) : ℝ)) ^ 2 := by ring
    have h3 : ‖Complex.log (1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z) -
          (eulerWeight q (k + 1) : ℂ) * qBracket q z‖ ≤
          (M + 1) ^ 2 / (((k + 1 : ℕ) : ℝ)) ^ 2 := by
      calc _ ≤ ‖(eulerWeight q (k + 1) : ℂ) * qBracket q z‖ ^ 2 :=
            norm_log_one_add_sub_self_le_sq hwb_half
        _ = (eulerWeight q (k + 1) * ‖qBracket q z‖) ^ 2 := by
            rw [norm_mul, Complex.norm_of_nonneg hw_pos.le]
        _ ≤ ((1 / ((k + 1 : ℕ) : ℝ)) * (M + 1)) ^ 2 := by gcongr
        _ = (M + 1) ^ 2 / (((k + 1 : ℕ) : ℝ)) ^ 2 := by ring
    have htri :
        ‖(eulerWeight q (k + 1) : ℂ) * (z - qBracket q z) +
            z * (Complex.log (1 + (eulerWeight q (k + 1) : ℂ)) - (eulerWeight q (k + 1) : ℂ)) -
            (Complex.log (1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z) -
              (eulerWeight q (k + 1) : ℂ) * qBracket q z)‖ ≤
          ‖(eulerWeight q (k + 1) : ℂ) * (z - qBracket q z)‖ +
            ‖z * (Complex.log (1 + (eulerWeight q (k + 1) : ℂ)) - (eulerWeight q (k + 1) : ℂ))‖ +
            ‖Complex.log (1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z) -
              (eulerWeight q (k + 1) : ℂ) * qBracket q z‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hadd : M / (((k + 1 : ℕ) : ℝ)) ^ 2 + (M + 1) ^ 2 / (((k + 1 : ℕ) : ℝ)) ^ 2 =
        (M + (M + 1) ^ 2) / (((k + 1 : ℕ) : ℝ)) ^ 2 := by ring
    linarith
  have hL1_le : ‖gammaLogTerm z k‖ ≤ (M + (M + 1) ^ 2) / (((k + 1 : ℕ) : ℝ)) ^ 2 := by
    have hL1_split : gammaLogTerm z k =
        z * (Complex.log (1 + 1 / ((k + 1 : ℕ) : ℂ)) - 1 / ((k + 1 : ℕ) : ℂ)) -
          (Complex.log (1 + z / ((k + 1 : ℕ) : ℂ)) - z / ((k + 1 : ℕ) : ℂ)) := by
      rw [gammaLogTerm]; ring
    rw [hL1_split]
    have htri := norm_sub_le
      (z * (Complex.log (1 + 1 / ((k + 1 : ℕ) : ℂ)) - 1 / ((k + 1 : ℕ) : ℂ)))
      (Complex.log (1 + z / ((k + 1 : ℕ) : ℂ)) - z / ((k + 1 : ℕ) : ℂ))
    rw [norm_mul] at htri
    have h1 : ‖z‖ * ‖Complex.log (1 + 1 / ((k + 1 : ℕ) : ℂ)) - 1 / ((k + 1 : ℕ) : ℂ)‖ ≤
        M / (((k + 1 : ℕ) : ℝ)) ^ 2 := by
      calc _ ≤ M * ‖(1 : ℂ) / ((k + 1 : ℕ) : ℂ)‖ ^ 2 :=
            mul_le_mul hz_le (norm_log_one_add_sub_self_le_sq h1_half) (norm_nonneg _) hM_nn
        _ = M / (((k + 1 : ℕ) : ℝ)) ^ 2 := by
            rw [norm_div, norm_one, Complex.norm_natCast]; ring
    have h2 : ‖Complex.log (1 + z / ((k + 1 : ℕ) : ℂ)) - z / ((k + 1 : ℕ) : ℂ)‖ ≤
        (M + 1) ^ 2 / (((k + 1 : ℕ) : ℝ)) ^ 2 := by
      calc _ ≤ ‖z / ((k + 1 : ℕ) : ℂ)‖ ^ 2 := norm_log_one_add_sub_self_le_sq hz_half
        _ = ‖z‖ ^ 2 / (((k + 1 : ℕ) : ℝ)) ^ 2 := by rw [norm_div, Complex.norm_natCast, div_pow]
        _ ≤ (M + 1) ^ 2 / (((k + 1 : ℕ) : ℝ)) ^ 2 := by gcongr; linarith
    have hadd : M / (((k + 1 : ℕ) : ℝ)) ^ 2 + (M + 1) ^ 2 / (((k + 1 : ℕ) : ℝ)) ^ 2 =
        (M + (M + 1) ^ 2) / (((k + 1 : ℕ) : ℝ)) ^ 2 := by ring
    linarith
  exact ((norm_sub_le _ _).trans (add_le_add hLq_le hL1_le)).trans_eq (by ring)

private lemma tendstoUniformlyOn_logSeries {K : Set ℂ} (hK : IsCompact K)
    (hK_pos : ∀ z ∈ K, 0 < z.re) :
    TendstoUniformlyOn (fun q : ℝ ↦ fun z : ℂ ↦ ∑' k : ℕ, qGammaLogTerm q z k)
      (fun z : ℂ ↦ ∑' k : ℕ, gammaLogTerm z k) (𝓝[<] (1 : ℝ)) K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  let M : ℝ := max M₀ 1
  have hM_ge1 : 1 ≤ M := le_max_right _ _
  have hM_bound : ∀ z ∈ K, ‖z‖ ≤ M := fun z hz ↦ (hM₀ z hz).trans (le_max_left _ _)
  let C₂ : ℝ := 2 * (M + (M + 1) ^ 2)
  have hC₂_pos : 0 < C₂ := by positivity
  have hinv2_sum : Summable fun k : ℕ ↦ (1 : ℝ) / (((k + 1 : ℕ) : ℝ)) ^ 2 := by
    have hp : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2 := by
      simpa only [one_div] using Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    exact hp.comp_injective (add_left_injective 1)
  have htail_tend :
      Tendsto (fun N : ℕ ↦ ∑' j : ℕ, (1 : ℝ) / (((j + N + 1 : ℕ) : ℝ)) ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [add_assoc] using tendsto_sum_nat_add (fun k : ℕ ↦ (1 : ℝ) / (((k + 1 : ℕ) : ℝ)) ^ 2)
  obtain ⟨N₁, hN₁⟩ := (htail_tend.eventually
    (gt_mem_nhds (div_pos (by linarith : 0 < ε / 3) hC₂_pos))).exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * (M + 1))
  let N₀ : ℕ := max N₁ N₂
  have hN₀_tail : C₂ * ∑' j : ℕ, (1 : ℝ) / (((j + N₀ + 1 : ℕ) : ℝ)) ^ 2 < ε / 3 :=
    (lt_div_iff₀' hC₂_pos).mp (hN₁ N₀ (le_max_left _ _))
  have hN₀_gt : 2 * (M + 1) < (N₀ : ℝ) := hN₂.trans_le (by exact_mod_cast le_max_right N₁ N₂)
  have hlin_tend :
      Tendsto (fun q : ℝ ↦ 4 * M * (M + 1) * ((1 - q) * ∑' k : ℕ, eulerWeight q (k + 1)))
        (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using tendsto_one_sub_mul_tsum_eulerWeight.const_mul (4 * M * (M + 1))
  have hw_abs : ∀ k : ℕ,
      Tendsto (fun q : ℝ ↦ |eulerWeight q (k + 1) - 1 / ((k + 1 : ℕ) : ℝ)|)
        (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := fun k ↦ by
    simpa only [sub_self, abs_zero] using
      ((tendsto_eulerWeight k).sub_const (1 / ((k + 1 : ℕ) : ℝ))).abs
  have hhead_tend :
      Tendsto
        (fun q : ℝ ↦
          ∑ k ∈ range N₀,
            (4 * M * |eulerWeight q (k + 1) - 1 / ((k + 1 : ℕ) : ℝ)| +
              8 * M * (M + 1) * (1 - q)))
        (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hterm : ∀ k ∈ range N₀,
        Tendsto
          (fun q : ℝ ↦
            4 * M * |eulerWeight q (k + 1) - 1 / ((k + 1 : ℕ) : ℝ)| +
              8 * M * (M + 1) * (1 - q))
          (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := fun k _ ↦ by
      simpa only [mul_zero, add_zero] using
        ((hw_abs k).const_mul (4 * M)).add (tendsto_one_sub_nhdsLT_one.const_mul (8 * M * (M + 1)))
    simpa only [sum_const_zero] using tendsto_finsetSum (range N₀) hterm
  have hsmall_u :
      ∀ᶠ q : ℝ in 𝓝[<] (1 : ℝ),
        ∀ k ∈ range N₀,
          M * |eulerWeight q (k + 1) - 1 / ((k + 1 : ℕ) : ℝ)| +
            4 * M * (M + 1) * (1 - q) ≤ 1 / 2 := by
    refine (eventually_all_finset (range N₀)).mpr fun k _ ↦ ?_
    have hsum_t : Tendsto
        (fun q : ℝ ↦
          M * |eulerWeight q (k + 1) - 1 / ((k + 1 : ℕ) : ℝ)| + 4 * M * (M + 1) * (1 - q))
        (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero, add_zero] using
        ((hw_abs k).const_mul M).add (tendsto_one_sub_nhdsLT_one.const_mul (4 * M * (M + 1)))
    filter_upwards [hsum_t.eventually (gt_mem_nhds one_half_pos)] with q hq using hq.le
  have h4M_tend : Tendsto (fun q : ℝ ↦ 4 * M * (M + 1) * (1 - q)) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using tendsto_one_sub_nhdsLT_one.const_mul (4 * M * (M + 1))
  have hqbr_small : ∀ᶠ q : ℝ in 𝓝[<] (1 : ℝ), 4 * M * (M + 1) * (1 - q) ≤ 1 := by
    filter_upwards [h4M_tend.eventually (gt_mem_nhds one_pos)] with q hq using hq.le
  filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num),
    hlin_tend.eventually (gt_mem_nhds (by linarith : 0 < ε / 3)),
    hhead_tend.eventually (gt_mem_nhds (by linarith : 0 < ε / 3)),
    hsmall_u, hqbr_small] with q hq hlin_lt hhead_lt hu_small hqbr_one z hzK
  have hq0 : 0 < q := one_half_pos.trans hq.1
  have hq1 : q < 1 := hq.2
  have hz_pos : 0 < z.re := hK_pos z hzK
  have hz_le : ‖z‖ ≤ M := hM_bound z hzK
  have hqbr_diff : ‖qBracket q z - z‖ ≤ 4 * M * (M + 1) * (1 - q) := by
    have h1q_nn : 0 ≤ 1 - q := (sub_pos.mpr hq1).le
    refine (norm_qBracket_sub_le hq.1.le hq1 hz_pos.le).trans ?_
    gcongr
  have hqbr_le : ‖qBracket q z‖ ≤ M + 1 := by
    linarith [norm_le_norm_sub_add (qBracket q z) z]
  have hs_diff : Summable fun k : ℕ ↦ qGammaLogTerm q z k - gammaLogTerm z k :=
    (summable_qGammaLogTerm hq0 hq1 z).sub (summable_gammaLogTerm z)
  rw [dist_comm, dist_eq_norm,
    ← (summable_qGammaLogTerm hq0 hq1 z).tsum_sub (summable_gammaLogTerm z),
    ← hs_diff.sum_add_tsum_nat_add N₀]
  have hhead_bound : ‖∑ k ∈ range N₀, (qGammaLogTerm q z k - gammaLogTerm z k)‖ < ε / 3 :=
    (norm_sum_le _ _).trans_lt <| lt_of_le_of_lt
      (sum_le_sum fun k hk ↦ norm_qGammaLogTerm_sub_head_le hq0 hq1 hz_pos hz_le hqbr_diff
        (hu_small k hk)) hhead_lt
  have htail_term :
      ∀ j : ℕ,
        ‖qGammaLogTerm q z (j + N₀) - gammaLogTerm z (j + N₀)‖ ≤
          4 * M * (M + 1) * (1 - q) * eulerWeight q (j + N₀ + 1) +
            C₂ * (1 / (((j + N₀ + 1 : ℕ) : ℝ)) ^ 2) := fun j ↦
    norm_qGammaLogTerm_sub_tail_le hq0 hq1 hz_le hqbr_diff hqbr_le <| by
      have : (N₀ : ℝ) ≤ ((j + N₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ ≤ j + N₀ + 1)
      linarith
  have hs_w : Summable fun j : ℕ ↦ 4 * M * (M + 1) * (1 - q) * eulerWeight q (j + N₀ + 1) :=
    ((summable_eulerWeight hq0 hq1).comp_injective (add_left_injective N₀)).mul_left _
  have hs_inv2 : Summable fun j : ℕ ↦ C₂ * (1 / (((j + N₀ + 1 : ℕ) : ℝ)) ^ 2) :=
    (hinv2_sum.comp_injective (add_left_injective N₀)).mul_left C₂
  have hs_tail_norm : Summable fun j : ℕ ↦ ‖qGammaLogTerm q z (j + N₀) - gammaLogTerm z (j + N₀)‖ :=
    (hs_w.add hs_inv2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) htail_term
  have hw_tail_le : ∑' j : ℕ, eulerWeight q (j + N₀ + 1) ≤ ∑' k : ℕ, eulerWeight q (k + 1) := by
    have hsp := (summable_eulerWeight hq0 hq1).sum_add_tsum_nat_add N₀
    have hnn : 0 ≤ ∑ k ∈ range N₀, eulerWeight q (k + 1) :=
      sum_nonneg fun k _ ↦ (eulerWeight_pos hq0 hq1 (Nat.succ_pos k)).le
    linarith
  have htail_bound :
      ‖∑' j : ℕ, (qGammaLogTerm q z (j + N₀) - gammaLogTerm z (j + N₀))‖ < ε / 3 + ε / 3 := by
    calc
      ‖∑' j : ℕ, (qGammaLogTerm q z (j + N₀) - gammaLogTerm z (j + N₀))‖
          ≤ ∑' j : ℕ, ‖qGammaLogTerm q z (j + N₀) - gammaLogTerm z (j + N₀)‖ :=
            norm_tsum_le_tsum_norm hs_tail_norm
      _ ≤ ∑' j : ℕ, (4 * M * (M + 1) * (1 - q) * eulerWeight q (j + N₀ + 1) +
            C₂ * (1 / (((j + N₀ + 1 : ℕ) : ℝ)) ^ 2)) :=
            hs_tail_norm.tsum_le_tsum htail_term (hs_w.add hs_inv2)
      _ = 4 * M * (M + 1) * (1 - q) * (∑' j : ℕ, eulerWeight q (j + N₀ + 1)) +
            C₂ * ∑' j : ℕ, (1 : ℝ) / (((j + N₀ + 1 : ℕ) : ℝ)) ^ 2 := by
            rw [hs_w.tsum_add hs_inv2, tsum_mul_left, tsum_mul_left]
      _ ≤ 4 * M * (M + 1) * ((1 - q) * ∑' k : ℕ, eulerWeight q (k + 1)) +
            C₂ * ∑' j : ℕ, (1 : ℝ) / (((j + N₀ + 1 : ℕ) : ℝ)) ^ 2 := by
            rw [mul_assoc (4 * M * (M + 1))]
            have h1q_nn : 0 ≤ 1 - q := (sub_pos.mpr hq1).le
            gcongr
      _ < ε / 3 + ε / 3 := add_lt_add hlin_lt hN₀_tail
  exact (norm_add_le _ _).trans_lt (by linarith)

lemma tendstoUniformlyOn_mul_of_bdd {α ι : Type*} {l : Filter ι} {s : Set α}
    {F G : ι → α → ℂ} {f g : α → ℂ}
    (hF : TendstoUniformlyOn F f l s) (hG : TendstoUniformlyOn G g l s)
    (hf : ∃ C : ℝ, ∀ x ∈ s, ‖f x‖ ≤ C) (hg : ∃ C : ℝ, ∀ x ∈ s, ‖g x‖ ≤ C) :
    TendstoUniformlyOn (fun i x ↦ F i x * G i x) (fun x ↦ f x * g x) l s := by
  rw [Metric.tendstoUniformlyOn_iff] at hF hG ⊢
  obtain ⟨Cf, hCf⟩ := hf
  obtain ⟨Cg, hCg⟩ := hg
  have hCf' : 0 < max Cf 0 + 1 := by positivity
  have hCg' : 0 < max Cg 0 + 1 := by positivity
  intro ε hε
  filter_upwards [hF (min 1 (ε / (2 * (max Cg 0 + 1)))) (lt_min one_pos (by positivity)),
    hG (ε / (2 * (max Cf 0 + 2))) (by positivity)] with i hFi hGi x hx
  have hfx : ‖f x‖ ≤ max Cf 0 := (hCf x hx).trans (le_max_left _ _)
  have hgx : ‖g x‖ ≤ max Cg 0 := (hCg x hx).trans (le_max_left _ _)
  have hFdiff : ‖F i x - f x‖ < min 1 (ε / (2 * (max Cg 0 + 1))) := by
    simpa only [dist_comm, dist_eq_norm] using hFi x hx
  have hGdiff : ‖G i x - g x‖ < ε / (2 * (max Cf 0 + 2)) := by
    simpa only [dist_comm, dist_eq_norm] using hGi x hx
  have hFx_le : ‖F i x‖ ≤ max Cf 0 + 1 := by
    linarith [norm_le_norm_sub_add (F i x) (f x), hFdiff.trans_le (min_le_left _ _)]
  rw [dist_comm, dist_eq_norm,
    show F i x * G i x - f x * g x = F i x * (G i x - g x) + (F i x - f x) * g x by ring]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul, norm_mul]
  have hterm1 : ‖F i x‖ * ‖G i x - g x‖ < ε / 2 := by
    calc ‖F i x‖ * ‖G i x - g x‖
        ≤ (max Cf 0 + 1) * (ε / (2 * (max Cf 0 + 2))) :=
          mul_le_mul hFx_le hGdiff.le (norm_nonneg _) (by positivity)
      _ < (max Cf 0 + 2) * (ε / (2 * (max Cf 0 + 2))) := by gcongr; linarith
      _ = ε / 2 := by field_simp [show max Cf 0 + 2 ≠ 0 by positivity]
  have hterm2 : ‖F i x - f x‖ * ‖g x‖ < ε / 2 := by
    calc ‖F i x - f x‖ * ‖g x‖
        ≤ (ε / (2 * (max Cg 0 + 1))) * (max Cg 0) :=
          mul_le_mul (hFdiff.le.trans (min_le_right _ _)) hgx (norm_nonneg _) (by positivity)
      _ < (ε / (2 * (max Cg 0 + 1))) * (max Cg 0 + 1) := by gcongr; linarith
      _ = ε / 2 := by field_simp [hCg'.ne']
  linarith

/-- Locally uniform classical limit of `QCalculus.complexQGamma` on the right half-plane:
for every compact $K \subseteq \{z \in \mathbb{C} : \mathrm{Re}(z) > 0\}$,
$\Gamma_q(z) \to \Gamma(z)$ uniformly for $z \in K$ as $q \to 1^-$. -/
theorem tendstoUniformlyOn_qGamma {K : Set ℂ} (hK : IsCompact K) (hK_pos : ∀ z ∈ K, 0 < z.re) :
    TendstoUniformlyOn (fun q : ℝ ↦ fun z : ℂ ↦ complexQGamma q z) Complex.Gamma (𝓝[<] (1 : ℝ)) K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [Metric.tendstoUniformlyOn_iff]
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hKne Complex.continuous_re.continuousOn
  let δ : ℝ := z₀.re
  have hδ_pos : 0 < δ := hK_pos z₀ hz₀
  have hδ_le : ∀ z ∈ K, δ ≤ ‖z‖ := fun z hz ↦ (hmin hz).trans (Complex.re_le_norm z)
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_bound : ∀ z ∈ K, ‖z‖ ≤ M := fun z hz ↦ (hM₀ z hz).trans (le_max_left _ _)
  have h4M_tend : Tendsto (fun q : ℝ ↦ 4 * M * (M + 1) * (1 - q)) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using tendsto_one_sub_nhdsLT_one.const_mul (4 * M * (M + 1))
  have hinv_unif :
      TendstoUniformlyOn (fun q : ℝ ↦ fun z : ℂ ↦ (qBracket q z)⁻¹) (fun z : ℂ ↦ z⁻¹)
        (𝓝[<] (1 : ℝ)) K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hq_small : ∀ᶠ q : ℝ in 𝓝[<] (1 : ℝ), 4 * M * (M + 1) * (1 - q) ≤ δ / 2 := by
      filter_upwards [h4M_tend.eventually (gt_mem_nhds (half_pos hδ_pos))] with q hq using hq.le
    have hq_eps : ∀ᶠ q : ℝ in 𝓝[<] (1 : ℝ), 4 * M * (M + 1) * (1 - q) < ε * (δ / 2 * δ) :=
      h4M_tend.eventually (gt_mem_nhds (by positivity))
    filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num),
      hq_small, hq_eps] with q hq hsmall heps z hzK
    have h1q_nn : 0 ≤ 1 - q := (sub_pos.mpr hq.2).le
    have hz_ge : δ ≤ ‖z‖ := hδ_le z hzK
    have hz_ne : z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz_ge; linarith
    have hdiff : ‖qBracket q z - z‖ ≤ 4 * M * (M + 1) * (1 - q) := by
      refine (norm_qBracket_sub_le hq.1.le hq.2 (hK_pos z hzK).le).trans ?_
      have := hM_bound z hzK; gcongr
    have hqbr_ge : δ / 2 ≤ ‖qBracket q z‖ := by
      have := norm_sub_norm_le z (qBracket q z); rw [norm_sub_rev] at this; linarith
    have hqbr_ne : qBracket q z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hqbr_ge; linarith
    rw [dist_comm, dist_eq_norm, inv_sub_inv hqbr_ne hz_ne, norm_div, norm_mul, norm_sub_rev]
    calc
      ‖qBracket q z - z‖ / (‖qBracket q z‖ * ‖z‖)
          ≤ (4 * M * (M + 1) * (1 - q)) / (δ / 2 * δ) :=
            div_le_div₀ (by positivity) hdiff (by positivity)
              (mul_le_mul hqbr_ge hz_ge hδ_pos.le (norm_nonneg _))
      _ < ε := (div_lt_iff₀ (by positivity)).mpr heps
  have hexp_bdd : ∃ C : ℝ, ∀ z ∈ K, ‖Complex.exp (∑' k : ℕ, gammaLogTerm z k)‖ ≤ C := by
    have hcont : ContinuousOn (fun z : ℂ ↦ z * Complex.Gamma z) K :=
      continuousOn_id.mul fun z hz ↦
        (Complex.differentiableAt_Gamma z fun m hm ↦ by
          have hre := congrArg Complex.re hm
          simp only [Complex.neg_re, Complex.natCast_re] at hre
          linarith [hK_pos z hz, Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
    refine ⟨C, fun z hz ↦ ?_⟩
    have hz_ne : z ≠ 0 := fun h ↦ by
      have hpos := hK_pos z hz; rw [h, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
    have heq : Complex.exp (∑' k : ℕ, gammaLogTerm z k) = z * Complex.Gamma z := by
      rw [Gamma_eq_inv_mul_exp_tsum (hK_pos z hz), mul_inv_cancel_left₀ hz_ne]
    rw [heq]; exact hC z hz
  have hexp_unif :
      TendstoUniformlyOn
        (fun q : ℝ ↦ fun z : ℂ ↦ Complex.exp (∑' k : ℕ, qGammaLogTerm q z k))
        (fun z : ℂ ↦ Complex.exp (∑' k : ℕ, gammaLogTerm z k)) (𝓝[<] (1 : ℝ)) K := by
    obtain ⟨C, hC⟩ := hexp_bdd
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hCpos : 0 < max C 0 + 1 := by positivity
    obtain ⟨η, hη, hη_exp⟩ := Metric.tendsto_nhds_nhds.mp (Complex.continuous_exp.tendsto 0)
      (ε / (max C 0 + 1)) (by positivity)
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_logSeries hK hK_pos))
      η hη] with q hq z hzK
    have hdiff_lt : dist ((∑' k : ℕ, qGammaLogTerm q z k) - ∑' k : ℕ, gammaLogTerm z k) 0 < η := by
      rw [dist_zero_right, ← dist_eq_norm, dist_comm]; exact hq z hzK
    have hexp_lt := hη_exp hdiff_lt
    rw [Complex.exp_zero, dist_eq_norm] at hexp_lt
    rw [dist_comm, dist_eq_norm,
      show Complex.exp (∑' k : ℕ, qGammaLogTerm q z k) - Complex.exp (∑' k : ℕ, gammaLogTerm z k) =
        Complex.exp (∑' k : ℕ, gammaLogTerm z k) *
          (Complex.exp ((∑' k : ℕ, qGammaLogTerm q z k) - ∑' k : ℕ, gammaLogTerm z k) - 1) by
        rw [mul_sub, mul_one, ← Complex.exp_add, add_sub_cancel], norm_mul]
    calc
      ‖Complex.exp (∑' k : ℕ, gammaLogTerm z k)‖ *
          ‖Complex.exp ((∑' k : ℕ, qGammaLogTerm q z k) - ∑' k : ℕ, gammaLogTerm z k) - 1‖
          ≤ (max C 0) * (ε / (max C 0 + 1)) :=
            mul_le_mul ((hC z hzK).trans (le_max_left _ _)) hexp_lt.le (norm_nonneg _)
              (le_max_right _ _)
      _ < (max C 0 + 1) * (ε / (max C 0 + 1)) := by gcongr; linarith
      _ = ε := mul_div_cancel₀ ε hCpos.ne'
  have hprod := tendstoUniformlyOn_mul_of_bdd hinv_unif hexp_unif
    ⟨δ⁻¹, fun z hz ↦ by rw [norm_inv]; exact inv_anti₀ hδ_pos (hδ_le z hz)⟩ hexp_bdd
  rw [Metric.tendstoUniformlyOn_iff] at hprod ⊢
  intro ε hε
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hprod ε hε] with q hq hεq z hzK
  have h := hεq z hzK
  rwa [← qGamma_eq_inv_mul_exp_tsum hq.1 hq.2 (hK_pos z hzK),
    ← Gamma_eq_inv_mul_exp_tsum (hK_pos z hzK)] at h

/-- Pointwise classical limit $\lim_{q \to 1^-} \Gamma_q(z) = \Gamma(z)$ for
$\mathrm{Re}(z) > 0$. -/

theorem tendsto_qGamma {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun q : ℝ ↦ complexQGamma q z) (𝓝[<] (1 : ℝ)) (𝓝 (Complex.Gamma z)) :=
  (tendstoUniformlyOn_qGamma isCompact_singleton (fun _ hw ↦ by rwa [Set.mem_singleton_iff.mp hw]))
    |>.tendsto_at (Set.mem_singleton z)

theorem tendstoUniformlyOn_qBracket {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn qBracket id (𝓝[<] (1 : ℝ)) K := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  let R := max M 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR_bound (z) (hz : z ∈ K) : ‖z‖ ≤ R := (hM z hz).trans (le_max_left _ _)
  let C := (1/2 : ℝ)^(-R-2) * R * (R+1)
  have hlim : Tendsto (fun q : ℝ => C*(1-q)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_sub_nhdsLT_one.const_mul C
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1/2 : ℝ) < 1),
    hlim.eventually (gt_mem_nhds hε)] with q hq hεq z hz
  rw [dist_comm, dist_eq_norm, id_eq]
  have hpos : -R ≤ z.re := by
    linarith only [hR_bound z hz, Complex.abs_re_le_norm z, neg_le_abs z.re]
  refine (norm_qBracket_sub_le_lower hq.1.le hq.2 hR.le hpos).trans_lt ?_
  apply lt_of_le_of_lt _ hεq
  dsimp [C]
  have hbound := hR_bound z hz
  have hq0 : 0 ≤ 1-q := (sub_pos.mpr hq.2).le
  gcongr

private theorem tendstoUniformlyOn_inv_of_bound {X I : Type*} {l : Filter I}
    {K : Set X} {f : I → X → ℂ} {g : X → ℂ}
    (hf : TendstoUniformlyOn f g l K) {δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ x ∈ K, δ ≤ ‖g x‖) :
    TendstoUniformlyOn (fun i x => (f i x)⁻¹) (fun x => (g x)⁻¹) l K := by
  rw [Metric.tendstoUniformlyOn_iff] at hf ⊢
  intro ε hε
  filter_upwards [hf (δ/2) (half_pos hδ), hf (ε * (δ/2*δ)) (by positivity)] with i hc hb x hx
  have hxg := hbound x hx
  have hxgn : g x ≠ 0 := fun e => by rw [e, norm_zero] at hxg; linarith
  have hxc := hc x hx
  rw [dist_eq_norm] at hxc
  have hxf : δ/2 ≤ ‖f i x‖ := by
    have hh := norm_sub_norm_le (g x) (f i x)
    linarith
  have hxfn : f i x ≠ 0 := fun e => by rw [e, norm_zero] at hxf; linarith
  have hxb := hb x hx
  rw [dist_eq_norm] at hxb ⊢
  rw [inv_sub_inv hxgn hxfn, norm_div, norm_mul, norm_sub_rev]
  have hden : 0 < ‖g x‖ * ‖f i x‖ := mul_pos (norm_pos_iff.mpr hxgn) (norm_pos_iff.mpr hxfn)
  apply (div_lt_iff₀ hden).2
  refine hxb.trans_le ?_
  have hmul := mul_le_mul hxf hxg hδ.le (norm_nonneg (f i x))
  rw [mul_comm ‖f i x‖] at hmul
  exact mul_le_mul_of_nonneg_left hmul hε.le

theorem qGamma_eq_shift_div {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    complexQGamma q z = complexQGamma q (z+1) / qBracket q z := by
  have hq_norm := norm_ofReal_lt_one hq0 hq1
  have h1q_ne : ((1-q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hq1).ne'
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hpow : ((1-q : ℝ) : ℂ)^(1-(z+1)) = ((1-q : ℝ) : ℂ)^(1-z) / ((1-q : ℝ) : ℂ) := by
    rw [show (1 : ℂ)-(z+1) = (1-z)-1 by ring, Complex.cpow_sub _ _ h1q_ne, Complex.cpow_one]
  rw [qGamma_def, qGamma_def, hpow, qBracket, Complex.cpow_add _ _ hq_ne, Complex.cpow_one,
    QGammaProducts.qPochhammerInf_eq_mul_shift hq_norm ((q : ℂ)^z)]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  rw [show ((1-q : ℝ) : ℂ) = 1-(q : ℂ) by push_cast; rfl]
  have hc : (1 - (q : ℂ)) * (1 - (q : ℂ))⁻¹ = 1 :=
    mul_inv_cancel₀ (by exact_mod_cast (sub_pos.mpr hq1).ne')
  linear_combination -((1 - (q : ℂ)) ^ (1-z) * QGammaProducts.qPochhammerInf q q *
    (1 - (q : ℂ)^z)⁻¹ * (QGammaProducts.qPochhammerInf ((q : ℂ)^z * q) q)⁻¹) * hc

private theorem tendstoUniformlyOn_qGamma_of_shift (n : ℕ) {K : Set ℂ}
    (hK : IsCompact K) (hp : ∀ z ∈ K, ∀ m : ℕ, z ≠ -(m : ℂ))
    (hshift : ∀ z ∈ K, 0 < (z+(n : ℂ)).re) :
    TendstoUniformlyOn complexQGamma Complex.Gamma (𝓝[<] (1 : ℝ)) K := by
  induction n generalizing K with
  | zero =>
    apply tendstoUniformlyOn_qGamma hK
    simpa using hshift
  | succ n ih =>
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp [Metric.tendstoUniformlyOn_iff]
    let φ : ℂ → ℂ := fun z => z+1
    have hφ : Continuous φ := by dsimp [φ]; fun_prop
    have hh : TendstoUniformlyOn complexQGamma Complex.Gamma (𝓝[<] (1 : ℝ)) (φ '' K) := by
      apply ih (hK.image hφ)
      · rintro _ ⟨z, hz, rfl⟩ m hm
        exact hp z hz (m+1) (by dsimp [φ] at hm; push_cast; linear_combination hm)
      · rintro _ ⟨z, hz, rfl⟩
        convert hshift z hz using 2
        dsimp [φ]
        push_cast
        ring
    have hΓshift : TendstoUniformlyOn (fun q z => complexQGamma q (z+1))
        (fun z => Complex.Gamma (z+1)) (𝓝[<] (1 : ℝ)) K :=
      (hh.comp φ).mono fun z hz => ⟨z, hz, rfl⟩
    obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hKne continuous_norm.continuousOn
    have hδ : 0 < ‖z₀‖ := norm_pos_iff.mpr (by simpa using hp z₀ hz₀ 0)
    have hdz (z) (hz : z ∈ K) : ‖z₀‖ ≤ ‖z‖ := hmin hz
    have hinv := tendstoUniformlyOn_inv_of_bound (tendstoUniformlyOn_qBracket hK) hδ hdz
    have hbdd : ∃ C, ∀ z ∈ K, ‖Complex.Gamma (z+1)‖ ≤ C := by
      apply hK.exists_bound_of_continuousOn
      intro z hz
      have hΓ : ContinuousAt Complex.Gamma (φ z) :=
        Complex.continuousAt_Gamma (z+1) fun m hm =>
          hp z hz (m+1) (by push_cast; linear_combination hm)
      exact (hΓ.comp (hφ.continuousAt (x := z))).continuousWithinAt
    have hprod := tendstoUniformlyOn_mul_of_bdd hΓshift hinv hbdd
      ⟨‖z₀‖⁻¹, fun z hz => by simpa only [id_eq, norm_inv] using inv_anti₀ hδ (hdz z hz)⟩
    rw [Metric.tendstoUniformlyOn_iff] at hprod ⊢
    intro ε hε
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hprod ε hε] with q hq hh z hz
    have hne : z ≠ 0 := by simpa using hp z hz 0
    have h := hh z hz
    change dist (Complex.Gamma (z+1) * z⁻¹) (complexQGamma q (z+1) * (qBracket q z)⁻¹) < ε at h
    rw [Complex.Gamma_add_one z hne, mul_assoc, mul_comm (Complex.Gamma z) z⁻¹,
      mul_inv_cancel_left₀ hne, ← div_eq_mul_inv,
      ← qGamma_eq_shift_div hq.1 hq.2] at h
    exact h

theorem tendstoUniformlyOn_qGamma_off_poles {K : Set ℂ}
    (hK : IsCompact K) (hp : ∀ z ∈ K, ∀ m : ℕ, z ≠ -(m : ℂ)) :
    TendstoUniformlyOn complexQGamma Complex.Gamma (𝓝[<] (1 : ℝ)) K := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨n, hn⟩ := exists_nat_gt M
  refine tendstoUniformlyOn_qGamma_of_shift n hK hp fun z hz => ?_
  rw [Complex.add_re, Complex.natCast_re]
  have hbound : ‖z‖ ≤ M := hM z hz
  linarith only [hbound, hn, Complex.abs_re_le_norm z, neg_le_abs z.re]

section NegativeProducts

open QGammaProducts

noncomputable def negativeQPochhammer (q : ℝ) (z : ℂ) : ℂ :=
  QGammaProducts.qPochhammerInf (-(q : ℂ)^z) q

private theorem qPochhammerInf_duplication {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) :
    QGammaProducts.qPochhammerInf a q * QGammaProducts.qPochhammerInf (-a) q =
      QGammaProducts.qPochhammerInf (a^2) (q^2) := by
  have h₁ := multipliable_one_sub_of_summable (norm_summable hq a)
  have h₂ := multipliable_one_sub_of_summable (norm_summable hq (-a))
  unfold QGammaProducts.qPochhammerInf
  rw [← h₁.tprod_mul h₂]
  apply tprod_congr
  intro n
  rw [← pow_mul, mul_comm 2 n, pow_mul]
  ring

private theorem cpow_qsq {q : ℝ} (hq0 : 0 < q) (z : ℂ) :
    ((q^2 : ℝ) : ℂ)^z = ((q : ℂ)^z)^2 := by
  have hqne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hq2ne : ((q^2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hq0.ne')
  rw [Complex.cpow_def_of_ne_zero hq2ne, Complex.cpow_def_of_ne_zero hqne,
    ← Complex.ofReal_log (by positivity : (0 : ℝ) ≤ q^2),
    ← Complex.ofReal_log hq0.le, Real.log_pow, ← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

private theorem negativeQPochhammer_positive_formula {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : 0 < z.re) :
    negativeQPochhammer q z =
      ((1+q : ℝ) : ℂ)^(1-z) *
        (QGammaProducts.qPochhammerInf (q^2 : ℝ) (q^2 : ℝ) /
          QGammaProducts.qPochhammerInf (q : ℂ) (q : ℂ)) *
        (complexQGamma q z / complexQGamma (q^2) z) := by
  have hq2p : 0 < q^2 := pow_pos hq0 _
  have hq2l : q^2 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
  have hd := qPochhammerInf_duplication (norm_ofReal_lt_one hq0 hq1) ((q : ℂ)^z)
  rw [← cpow_qsq hq0 z, ← Complex.ofReal_pow] at hd
  change QGammaProducts.qPochhammerInf ((q : ℂ)^z) q * negativeQPochhammer q z = _ at hd
  have hp1 := qPochhammerInf_cpow_ne_zero hq0 hq1 hz
  have hp2 := qPochhammerInf_cpow_ne_zero hq2p hq2l hz
  have hq1p := qPochhammerInf_ne_zero_of_norm_lt_one (norm_ofReal_lt_one hq0 hq1)
    (norm_ofReal_lt_one hq0 hq1)
  have hq2p' := qPochhammerInf_ne_zero_of_norm_lt_one (norm_ofReal_lt_one hq2p hq2l)
    (norm_ofReal_lt_one hq2p hq2l)
  have hdiv (t : ℝ) (ht : t < 1) :
      ((1-t : ℝ) : ℂ)^(1-z) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (sub_pos.mpr ht).ne'))
  have hpow : ((1-q^2 : ℝ) : ℂ)^(1-z) = ((1+q : ℝ) : ℂ)^(1-z) * ((1-q : ℝ) : ℂ)^(1-z) := by
    rw [show 1-q^2 = (1+q)*(1-q) by ring, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (by positivity) (sub_nonneg.mpr hq1.le)]
  have hneg : negativeQPochhammer q z =
      QGammaProducts.qPochhammerInf (((q^2 : ℝ) : ℂ)^z) (q^2 : ℝ) /
        QGammaProducts.qPochhammerInf ((q : ℂ)^z) (q : ℂ) := by
    exact (eq_div_iff hp1).2 (by rwa [mul_comm])
  have hplus : ((1+q : ℝ) : ℂ)^(1-z) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (by positivity)))
  rw [hneg, qGamma_def, qGamma_def, hpow]
  field_simp [hp1, hp2, hq1p, hq2p', hdiv q hq1, hplus]
  exact (div_self (hdiv q hq1)).symm

private theorem negativeQPochhammer_ratio_of_re_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {y z : ℂ} (hy : 0 < y.re) (hz : 0 < z.re) :
    negativeQPochhammer q y / negativeQPochhammer q z =
      ((1+q : ℝ) : ℂ)^(z-y) *
        (complexQGamma q y / complexQGamma (q^2) y) * (complexQGamma (q^2) z / complexQGamma q z) := by
  have hq2p : 0 < q^2 := pow_pos hq0 _
  have hq2l : q^2 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
  have hpos : (0 : ℝ) < 1+q := by positivity
  have hne : ((1+q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hpow : ((1+q : ℝ) : ℂ)^(z-y) * ((1+q : ℝ) : ℂ)^(1-z) =
      ((1+q : ℝ) : ℂ)^(1-y) := by
    rw [← Complex.cpow_add _ _ hne]
    congr 1
    ring
  have hpoch : QGammaProducts.qPochhammerInf (q : ℂ) (q : ℂ) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one (norm_ofReal_lt_one hq0 hq1) (norm_ofReal_lt_one hq0 hq1)
  have hpoch₂ : QGammaProducts.qPochhammerInf (q^2 : ℝ) (q^2 : ℝ) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one (norm_ofReal_lt_one hq2p hq2l) (norm_ofReal_lt_one hq2p hq2l)
  have hcpow : ((1+q : ℝ) : ℂ)^(1-z) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hne]
    exact Complex.exp_ne_zero _
  rw [negativeQPochhammer_positive_formula hq0 hq1 hy,
    negativeQPochhammer_positive_formula hq0 hq1 hz, ← hpow]
  field_simp [hpoch, hpoch₂, hcpow, qGamma_ne_zero hq0 hq1 hz,
    qGamma_ne_zero hq2p hq2l hy, qGamma_ne_zero hq2p hq2l hz]

theorem tendstoUniformlyOn_cpow_base {I : Type*} {l : Filter I} {b : I → ℝ} {b₀ : ℝ}
    (hb : Tendsto b l (𝓝 b₀)) (hb₀ : 0 < b₀) {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun i z => (b i : ℂ)^z) (fun z => (b₀ : ℂ)^z) l K := by
  have hb' := Complex.continuous_ofReal.continuousAt.tendsto.comp hb
  have hlog := hb'.clog (Complex.ofReal_mem_slitPlane.mpr hb₀)
  have hid : TendstoUniformlyOn (fun (_ : I) (z : ℂ) => z) (fun z => z) l K :=
    Metric.tendstoUniformlyOn_iff.2 fun ε hε => .of_forall fun _ z _ => by simpa using hε
  have hLog := hlog.tendstoUniformlyOn_const K
  have hprod := tendstoUniformlyOn_mul_of_bdd hLog hid
    ⟨‖Complex.log (b₀ : ℂ)‖, fun _ _ => le_rfl⟩
    (hK.exists_bound_of_continuousOn continuousOn_id)
  have hB : BddAbove ((fun z : ℂ => (Complex.log (b₀ : ℂ) * z).re) '' K) :=
    (hK.image (by fun_prop)).bddAbove
  have hExp := hprod.comp_cexp hB
  rw [Metric.tendstoUniformlyOn_iff] at hExp ⊢
  intro ε hε
  filter_upwards [hExp ε hε, hb.eventually (lt_mem_nhds hb₀)] with i hi hbi z hz
  simpa only [Function.comp_apply, Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr hbi.ne'), Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr hb₀.ne')] using hi z hz

private theorem tendsto_qsq_nhdsLT :
    Tendsto (fun q : ℝ => q^2) (𝓝[<] (1 : ℝ)) (𝓝[<] (1 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · simpa only [one_pow] using
      (show Tendsto (fun q : ℝ => q) (𝓝[<] (1 : ℝ)) (𝓝 1) from tendsto_id.mono_left nhdsWithin_le_nhds).pow 2
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
    exact pow_lt_one₀ hq.1.le hq.2 (by norm_num)

private theorem tendstoUniformlyOn_negativeQPochhammer_ratio_pos {y : ℂ} (hy : 0 < y.re)
    {K : Set ℂ} (hK : IsCompact K) (hK_pos : ∀ z ∈ K, 0 < z.re) :
    TendstoUniformlyOn (fun q z => negativeQPochhammer q y / negativeQPochhammer q z)
      (fun z => (2 : ℂ)^(z-y)) (𝓝[<] (1 : ℝ)) K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [Metric.tendstoUniformlyOn_iff]
  have hΓ := tendstoUniformlyOn_qGamma hK hK_pos
  have hΓsq : TendstoUniformlyOn (fun q z => complexQGamma (q^2) z) Complex.Gamma (𝓝[<] (1 : ℝ)) K := by
    rw [Metric.tendstoUniformlyOn_iff] at hΓ ⊢
    exact fun ε hε => tendsto_qsq_nhdsLT.eventually (hΓ ε hε)
  have hΓ₀ : ∀ z ∈ K, (Complex.Gamma z) ≠ 0 :=
    fun z hz => Complex.Gamma_ne_zero_of_re_pos (hK_pos z hz)
  have hΓc : ContinuousOn Complex.Gamma K := fun z hz =>
    (Complex.continuousAt_Gamma z fun m hm => by
      have he := congrArg Complex.re hm
      simp at he
      linarith [hK_pos z hz, Nat.cast_nonneg (α := ℝ) m]).continuousWithinAt
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hKne hΓc.norm
  have hδ : 0 < ‖Complex.Gamma z₀‖ := norm_pos_iff.mpr (hΓ₀ z₀ hz₀)
  have hδle : ∀ z ∈ K, ‖Complex.Gamma z₀‖ ≤ ‖Complex.Gamma z‖ := fun z hz => hmin hz
  have hInv := tendstoUniformlyOn_inv_of_bound hΓ hδ hδle
  have hratio : TendstoUniformlyOn (fun q z => complexQGamma (q^2) z / complexQGamma q z)
      (fun _ => 1) (𝓝[<] (1 : ℝ)) K := by
    have hh := tendstoUniformlyOn_mul_of_bdd hΓsq hInv (hK.exists_bound_of_continuousOn hΓc)
      ⟨‖Complex.Gamma z₀‖⁻¹, fun z hz => by rw [norm_inv]; exact inv_anti₀ hδ (hδle z hz)⟩
    simp_rw [← div_eq_mul_inv] at hh
    exact hh.congr_right fun z hz => div_self (hΓ₀ z hz)
  have hscalar : Tendsto (fun q => complexQGamma q y / complexQGamma (q^2) y) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have h := tendsto_qGamma hy
    simpa only [Function.comp_apply, Pi.div_def, div_self (Complex.Gamma_ne_zero_of_re_pos hy)] using
      h.div (h.comp tendsto_qsq_nhdsLT) (Complex.Gamma_ne_zero_of_re_pos hy)
  let φ := fun z : ℂ => z-y
  have hφ : Continuous φ := by dsimp [φ]; fun_prop
  have hb : Tendsto (fun q : ℝ => 1+q) (𝓝[<] (1 : ℝ)) (𝓝 (2 : ℝ)) := by
    have h := (show Tendsto (fun q : ℝ => q) (𝓝[<] 1) (𝓝 1) from
      tendsto_id.mono_left nhdsWithin_le_nhds).const_add 1
    norm_num at h
    exact h
  have hpow : TendstoUniformlyOn (fun q z => ((1+q : ℝ) : ℂ)^(z-y))
      (fun z => (2 : ℂ)^(z-y)) (𝓝[<] (1 : ℝ)) K :=
    ((tendstoUniformlyOn_cpow_base hb two_pos (hK.image hφ)).comp φ).mono fun z hz => ⟨z, hz, rfl⟩
  have hbdd := hK.exists_bound_of_continuousOn
    (show ContinuousOn (fun z : ℂ => (2 : ℂ)^(z-y)) K from by
      simp_rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
      fun_prop)
  have h₁ := tendstoUniformlyOn_mul_of_bdd hpow (hscalar.tendstoUniformlyOn_const K)
    hbdd ⟨1, fun _ _ => by simp⟩
  simp only [mul_one] at h₁
  have h₂ := tendstoUniformlyOn_mul_of_bdd h₁ hratio hbdd ⟨1, fun _ _ => by simp⟩
  simp only [mul_one] at h₂
  rw [Metric.tendstoUniformlyOn_iff] at h₂ ⊢
  intro ε hε
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one, h₂ ε hε] with q hq hh z hzK
  rw [negativeQPochhammer_ratio_of_re_pos hq.1 hq.2 hy (hK_pos z hzK)]
  exact hh z hzK

private theorem negativeQPochhammer_step {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    negativeQPochhammer q z = (1+(q : ℂ)^z) * negativeQPochhammer q (z+1) := by
  rw [negativeQPochhammer, negativeQPochhammer,
    qPochhammerInf_eq_mul_shift (norm_ofReal_lt_one hq0 hq1),
    Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hq0.ne'), Complex.cpow_one,
    sub_neg_eq_add, neg_mul]

private theorem tendstoUniformlyOn_qpow_nhdsLT {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun (q : ℝ) z => (q : ℂ)^z) (fun _ => 1) (𝓝[<] (1 : ℝ)) K := by
  have ht : Tendsto (fun q : ℝ => q) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [Complex.ofReal_one, Complex.one_cpow] using
    tendstoUniformlyOn_cpow_base ht one_pos hK

private theorem tendstoUniformlyOn_negativeShiftFactor (y : ℂ) {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun (q : ℝ) z => (1+(q : ℂ)^y)/(1+(q : ℂ)^z))
      (fun _ => 1) (𝓝[<] (1 : ℝ)) K := by
  have hz : TendstoUniformlyOn (fun (q : ℝ) z => 1+(q : ℂ)^z) (fun _ => 2) (𝓝[<] (1 : ℝ)) K := by
    have hconst : Tendsto (fun _ : ℝ => (1 : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 1) := tendsto_const_nhds
    have h := (hconst.tendstoUniformlyOn_const K).add (tendstoUniformlyOn_qpow_nhdsLT hK)
    change TendstoUniformlyOn (fun (q : ℝ) z => (1 : ℂ) + (q : ℂ)^z) (fun _ => (1 : ℂ)+1)
      (𝓝[<] (1 : ℝ)) K at h
    norm_num at h
    exact h
  have hy := (tendstoUniformlyOn_qpow_nhdsLT (isCompact_singleton (x := y))).tendsto_at (Set.mem_singleton y)
  have hy' : Tendsto (fun (q : ℝ) => 1+(q : ℂ)^y) (𝓝[<] (1 : ℝ)) (𝓝 2) := by
    have h := hy.const_add 1
    norm_num at h
    exact h
  have hzinv := tendstoUniformlyOn_inv_of_bound hz (show (0 : ℝ) < 2 from two_pos)
    (fun _ _ => by norm_num)
  have hh := tendstoUniformlyOn_mul_of_bdd (hy'.tendstoUniformlyOn_const K) hzinv
    ⟨2, fun _ _ => by norm_num⟩ ⟨1, fun _ _ => by norm_num⟩
  simpa only [← div_eq_mul_inv, div_self (by norm_num : (2 : ℂ) ≠ 0)] using hh

private theorem tendstoUniformlyOn_negativeQPochhammer_ratio_of_shift (n : ℕ) (y : ℂ)
    {K : Set ℂ} (hK : IsCompact K) (hY : 0 < (y+(n : ℂ)).re)
    (hZ : ∀ z ∈ K, 0 < (z+(n : ℂ)).re) :
    TendstoUniformlyOn (fun q z => negativeQPochhammer q y / negativeQPochhammer q z)
      (fun z => (2 : ℂ)^(z-y)) (𝓝[<] (1 : ℝ)) K := by
  induction n generalizing y K with
  | zero =>
    apply tendstoUniformlyOn_negativeQPochhammer_ratio_pos
    · simpa using hY
    · exact hK
    · simpa using hZ
  | succ n ih =>
    let φ := fun z : ℂ => z+1
    have hφ : Continuous φ := by dsimp [φ]; fun_prop
    have hy : 0 < (y+1+(n : ℂ)).re := by
      convert hY using 2
      push_cast
      ring
    have hz : ∀ z ∈ φ '' K, 0 < (z+(n : ℂ)).re := by
      rintro _ ⟨z, hz, rfl⟩
      convert hZ z hz using 2
      dsimp [φ]
      push_cast
      ring
    have h := ih (y+1) (hK.image hφ) hy hz
    have h₂ : TendstoUniformlyOn (fun q z => negativeQPochhammer q (y+1) / negativeQPochhammer q (z+1))
        (fun z => (2 : ℂ)^(z-y)) (𝓝[<] (1 : ℝ)) K := by
      apply ((h.comp φ).mono fun z hz => ⟨z, hz, rfl⟩).congr_right
      intro z _
      simp only [Function.comp_apply, φ, add_sub_add_right_eq_sub]
    have hbdd := hK.exists_bound_of_continuousOn
      (show ContinuousOn (fun z : ℂ => (2 : ℂ)^(z-y)) K from by
        simp_rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
        fun_prop)
    have hp := tendstoUniformlyOn_mul_of_bdd (tendstoUniformlyOn_negativeShiftFactor y hK) h₂
      ⟨1, fun _ _ => by simp⟩ hbdd
    simp only [one_mul] at hp
    rw [Metric.tendstoUniformlyOn_iff] at hp ⊢
    intro ε hε
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hp ε hε] with q hq h z hz
    have hEq : negativeQPochhammer q y / negativeQPochhammer q z =
        (1+(q : ℂ)^y)/(1+(q : ℂ)^z) *
          (negativeQPochhammer q (y+1) / negativeQPochhammer q (z+1)) := by
      rw [div_mul_div_comm, ← negativeQPochhammer_step hq.1 hq.2,
        ← negativeQPochhammer_step hq.1 hq.2]
    rw [hEq]
    exact h z hz

theorem tendstoUniformlyOn_negativeQPochhammer_ratio (y : ℂ) {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun q z => negativeQPochhammer q y / negativeQPochhammer q z)
      (fun z => (2 : ℂ)^(z-y)) (𝓝[<] (1 : ℝ)) K := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨n, hn⟩ := exists_nat_gt (max M ‖y‖)
  apply tendstoUniformlyOn_negativeQPochhammer_ratio_of_shift n y hK
  · rw [Complex.add_re, Complex.natCast_re]
    have h := lt_of_le_of_lt (le_max_right M ‖y‖) hn
    linarith only [h, Complex.abs_re_le_norm y, neg_le_abs y.re]
  · intro z hz
    rw [Complex.add_re, Complex.natCast_re]
    have h : ‖z‖ ≤ M := hM z hz
    have h' := lt_of_le_of_lt (le_max_left M ‖y‖) hn
    linarith only [h, h', Complex.abs_re_le_norm z, neg_le_abs z.re]

end NegativeProducts

end ClassicalLimit

end KPZJT
