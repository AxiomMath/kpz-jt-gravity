module

public import KPZJT.Claims.SpectralTransfer
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery

public section

open Set Filter

open scoped Topology BigOperators

namespace KPZJT

private theorem norm_complex_q_lt_one {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) :
    ‖(q : ℂ)‖ < 1 := by
  simpa [Real.norm_of_nonneg hq] using hq₁

theorem qPochhammer_analyticOnNhd {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) :
    AnalyticOnNhd ℂ (qPochhammer q) univ := by
  have hqnorm := norm_complex_q_lt_one hq hq₁
  have hprod : HasProdLocallyUniformlyOn (fun (n : ℕ) (w : ℂ) => 1 - w * (q : ℂ)^n)
      (qPochhammer q) univ := by
    refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK => ?_
    obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
    change HasProdUniformlyOn (fun (n : ℕ) (w : ℂ) => 1 - w * (q : ℂ) ^ n)
      (fun w : ℂ => ∏' n : ℕ, (1 - w * (q : ℂ) ^ n)) K
    simp_rw [sub_eq_add_neg]
    have hs := (summable_geometric_of_lt_one (norm_nonneg (q : ℂ)) hqnorm).mul_left C
    refine hs.hasProdUniformlyOn_nat_one_add hK (.of_forall fun n w hw => ?_) (fun n => by fun_prop)
    rw [norm_neg, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hC w hw) (pow_nonneg (norm_nonneg _) _)
  have hd := TendstoLocallyUniformlyOn.differentiableOn hprod
    (.of_forall fun s => by
      simpa [Finset.prod_fn] using DifferentiableOn.finsetProd fun _ _ => by fun_prop)
    isOpen_univ
  exact fun z _ => (differentiableOn_univ.mp hd).analyticAt z

theorem qPochhammer_product_and_zeros {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (w : ℂ) :
    Multipliable (fun j : ℕ => 1 - w * (q : ℂ) ^ j) ∧
      (qPochhammer q w = 0 ↔ w ∈ qCollision q) := by
  have hqnorm := norm_complex_q_lt_one hq.le hq₁
  have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hsum : Summable (fun n : ℕ => ‖-(w * (q : ℂ) ^ n)‖) := by
    simpa only [norm_neg, norm_mul, norm_pow] using (summable_geometric_of_norm_lt_one hqnorm).norm.mul_left ‖w‖
  have hmult : Multipliable (fun j : ℕ => 1 - w * (q : ℂ) ^ j) := by
    exact multipliable_one_sub_of_summable (by simpa only [norm_neg] using hsum)
  have hfactor (j : ℕ) :
      1 - w * (q : ℂ) ^ j = 0 ↔ w = ((q : ℂ) ^ j)⁻¹ := by
    rw [sub_eq_zero, eq_comm (a := (1 : ℂ)), ← eq_div_iff (pow_ne_zero _ hqc), one_div]
  refine ⟨hmult, ?_⟩
  simp only [qCollision, hq.ne', ite_false, mem_range]
  constructor
  · intro hz
    by_contra! hw
    apply tprod_one_add_ne_zero_of_summable
      (f := fun j : ℕ => -(w * (q : ℂ) ^ j)) ?_ hsum
    · exact hz
    · intro j
      rw [← sub_eq_add_neg]
      exact mt (hfactor j).mp ((hw j).symm)
  · rintro ⟨j, hj⟩
    exact tprod_of_exists_eq_zero ⟨j, (hfactor j).2 hj.symm⟩

theorem qFactorial_pos {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) (n : ℕ) :
    0 < qFactorial q n := by
  unfold qFactorial
  exact Finset.prod_pos fun j _ => sub_pos.mpr
    (pow_lt_one₀ hq hq₁ (Nat.succ_ne_zero j))

theorem qFactorial_le_one {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) (n : ℕ) :
    qFactorial q n ≤ 1 := by
  unfold qFactorial
  apply Finset.prod_le_one₀
  · intro j _
    exact sub_nonneg.mpr (pow_le_one₀ hq hq₁.le)
  · intro j _
    exact sub_le_self 1 (pow_nonneg hq _)

theorem exists_qFactorial_inv_bound {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, (qFactorial q n)⁻¹ ≤ C := by
  have hqnorm : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq] using hq₁
  have hsum := (summable_geometric_of_norm_lt_one hqnorm).norm.comp_injective Nat.succ_injective
  have hne : (∏' n : ℕ, (1 - q ^ (n + 1))) ≠ 0 := by
    apply tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => -q ^ (n + 1))
    · intro n
      rw [← sub_eq_add_neg]
      exact (sub_pos.mpr (pow_lt_one₀ hq hq₁ (Nat.succ_ne_zero n))).ne'
    · simpa [Function.comp_def, Nat.succ_eq_add_one] using hsum
  have hlim : Tendsto (fun n => (qFactorial q n)⁻¹) atTop
      (𝓝 (∏' n : ℕ, (1 - q ^ (n + 1)))⁻¹) :=
    (multipliable_one_sub_of_summable hsum).hasProd.tendsto_prod_nat.inv₀ hne
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).exists_norm_le
  refine ⟨max C 0, le_max_right _ _, fun n => ?_⟩
  have hadd := hC ((qFactorial q n)⁻¹) ⟨n, rfl⟩
  simpa only [Real.norm_of_nonneg (inv_nonneg.mpr (qFactorial_pos hq hq₁ n).le)] using
    hadd.trans (le_max_left C 0)

theorem qFactorial_succ (q : ℝ) (n : ℕ) :
    qFactorial q (n+1) = qFactorial q n * (1 - q^(n+1)) := by
  simp only [qFactorial, Finset.prod_range_succ]

theorem norm_rsC_le {q C : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (hC : 0 ≤ C) (hinv : ∀ n, (qFactorial q n)⁻¹ ≤ C)
    {a b : ℂ} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (n : ℕ) :
    ‖rsC q a b n‖ ≤ (n + 1 : ℝ) * C ^ 2 * r ^ n := by
  have hr : 0 ≤ r := (norm_nonneg a).trans ha
  unfold rsC
  calc
    ‖∑ j ∈ Finset.range (n + 1), (qBinomial q n j : ℂ) * a ^ j * b ^ (n - j)‖ ≤
        ∑ j ∈ Finset.range (n + 1), ‖(qBinomial q n j : ℂ) * a ^ j * b ^ (n - j)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (n + 1), C ^ 2 * r ^ n := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hBinom : ‖(qBinomial q n j : ℂ)‖ ≤ C ^ 2 := by
        have h1 := (qFactorial_pos hq hq₁ j).le
        have h2 := (qFactorial_pos hq hq₁ (n - j)).le
        rw [Complex.norm_real, qBinomial, Real.norm_of_nonneg
          (div_nonneg (qFactorial_pos hq hq₁ n).le (mul_nonneg h1 h2)),
          div_eq_mul_inv, mul_inv, sq]
        exact (mul_le_of_le_one_left (mul_nonneg (inv_nonneg.mpr h1) (inv_nonneg.mpr h2))
          (qFactorial_le_one hq hq₁ n)).trans
          (mul_le_mul (hinv j) (hinv (n - j)) (inv_nonneg.mpr h2) hC)
      have hprod : ‖a‖ ^ j * ‖b‖ ^ (n - j) ≤ r ^ n := by
        calc
          ‖a‖ ^ j * ‖b‖ ^ (n - j) ≤ r ^ j * r ^ (n - j) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg a) ha _) (pow_le_pow_left₀ (norm_nonneg b) hb _)
              (pow_nonneg (norm_nonneg b) _) (pow_nonneg hr _)
          _ = r ^ n := by rw [← pow_add, Nat.add_sub_of_le hj']
      rw [norm_mul, norm_mul, norm_pow, norm_pow, mul_assoc]
      exact mul_le_mul hBinom hprod (mul_nonneg (pow_nonneg (norm_nonneg a) _)
        (pow_nonneg (norm_nonneg b) _)) (sq_nonneg C)
    _ = (n + 1 : ℝ) * C ^ 2 * r ^ n := by simp; ring

theorem spectralPairing_summable_norm {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    {a b z : ℂ} (hz : ‖z‖ = 1) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    Summable (fun n => ‖rsC q a b n / (Real.sqrt (qFactorial q n) : ℂ) * hQ q z n‖) := by
  obtain ⟨C, hC, hinv⟩ := exists_qFactorial_inv_bound hq.le hq₁
  let r := max ‖a‖ ‖b‖
  have hr : 0 ≤ r := (norm_nonneg a).trans (le_max_left _ _)
  have hr₁ : ‖r‖ < 1 := by simpa [r, Real.norm_of_nonneg hr] using max_lt ha hb
  have hz' : ‖z⁻¹‖ = 1 := by rw [norm_inv, hz, inv_one]
  have hmajor : Summable (fun n : ℕ => C ^ 5 * ((n : ℝ) + 1) ^ 2 * r ^ n) := by
    have h := ((summable_pow_mul_geometric_of_norm_lt_one 2 hr₁).comp_injective
      Nat.succ_injective).mul_left (C ^ 5 * r⁻¹)
    by_cases hzero : r = 0
    · refine summable_of_ne_finset_zero (s := {0}) (fun n hn => ?_)
      rw [Finset.mem_singleton] at hn
      simp [hzero, zero_pow hn]
    · refine h.congr fun n => ?_
      simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hmajor
  have hA := norm_rsC_le hq.le hq₁ hC hinv (le_max_left ‖a‖ ‖b‖) (le_max_right ‖a‖ ‖b‖) n
  have hZ := norm_rsC_le hq.le hq₁ hC hinv hz.le hz'.le n
  have hnorm : ‖(Real.sqrt (qFactorial q n) : ℂ)‖ ^ 2 = qFactorial q n := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (qFactorial_pos hq.le hq₁ n).le]
  rw [hQ, norm_mul, norm_div, norm_div, div_mul_div_comm, ← sq, hnorm, div_eq_mul_inv]
  have hcompare := mul_le_mul (mul_le_mul hA hZ (norm_nonneg _) (by positivity))
    (hinv n) (inv_nonneg.mpr (qFactorial_pos hq.le hq₁ n).le) (by positivity)
  simpa only [one_pow, mul_one] using hcompare.trans (le_of_eq (by ring))

private theorem qBinomial_pascal {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {n j : ℕ} (hj : j < n) :
    qBinomial q (n+1) (j+1) = q^(j+1) * qBinomial q n (j+1) + qBinomial q n j := by
  have hn : n - j = (n - (j+1)) + 1 := by omega
  have hfac (m : ℕ) : qFactorial q m ≠ 0 := (qFactorial_pos hq hq₁ m).ne'
  have hp (m : ℕ) : 1 - q^(m+1) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hq hq₁ (Nat.succ_ne_zero m))).ne'
  have htop : q^(n+1) = q^(j+1) * q^(n-j) := by rw [← pow_add]; congr 1; omega
  have htail : qFactorial q (n - j) = qFactorial q (n - (j+1)) * (1 - q^(n-j)) := by
    conv_lhs => rw [hn, qFactorial_succ]
    rw [← hn]
  simp only [qBinomial, Nat.add_sub_add_right]
  rw [qFactorial_succ q n, qFactorial_succ q j, htail, htop]
  have h : 1 - q^(n-j) ≠ 0 := hn ▸ hp (n-(j+1))
  field_simp [hfac, hp, h]
  ring

private theorem qBinomial_factor {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {n j : ℕ} :
    (1-q^(j+1)) * qBinomial q (n+1) (j+1) = (1-q^(n+1)) * qBinomial q n j := by
  have hfac (m : ℕ) : qFactorial q m ≠ 0 := (qFactorial_pos hq hq₁ m).ne'
  have hp (m : ℕ) : 1 - q^(m+1) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hq hq₁ (Nat.succ_ne_zero m))).ne'
  simp only [qBinomial, Nat.add_sub_add_right]
  rw [qFactorial_succ q n, qFactorial_succ q j]
  field_simp [hfac, hp]

theorem rsC_shift {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) (a b : ℂ) (n : ℕ) :
    rsC q a b (n+1) = a * rsC q a b n + b * rsC q ((q : ℂ) * a) b n := by
  have hf0 : qFactorial q 0 = 1 := by simp [qFactorial]
  have hzero m : qBinomial q m 0 = 1 := by
    simp [qBinomial, hf0, (qFactorial_pos hq hq₁ m).ne']
  have hself m : qBinomial q m m = 1 := by
    simp [qBinomial, hf0, (qFactorial_pos hq hq₁ m).ne']
  simp only [rsC, Finset.mul_sum]
  rw [Finset.sum_range_succ (fun j =>
      (qBinomial q (n+1) j : ℂ) * a ^ j * b ^ (n+1-j)) (n+1),
    Finset.sum_range_succ (fun j =>
      a * ((qBinomial q n j : ℂ) * a ^ j * b ^ (n-j))) n,
    Finset.sum_range_succ' (fun j =>
      (qBinomial q (n+1) j : ℂ) * a ^ j * b ^ (n+1-j)) n,
    Finset.sum_range_succ' (fun j =>
      b * ((qBinomial q n j : ℂ) * ((q : ℂ) * a) ^ j * b ^ (n-j))) n]
  simp only [hzero, hself, Complex.ofReal_one, Nat.sub_self, Nat.sub_zero, pow_zero, one_mul, mul_one]
  have hsum :
      (∑ j ∈ Finset.range n, (qBinomial q (n+1) (j+1) : ℂ) * a^(j+1) * b^(n+1-(j+1))) =
      (∑ j ∈ Finset.range n, a * ((qBinomial q n j : ℂ) * a^j * b^(n-j))) +
      ∑ j ∈ Finset.range n, b * ((qBinomial q n (j+1) : ℂ) * ((q : ℂ)*a)^(j+1) * b^(n-(j+1))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [qBinomial_pascal hq hq₁ (Finset.mem_range.mp hj), Nat.add_sub_add_right,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, mul_pow,
      show n - j = n - (j+1) + 1 by have := Finset.mem_range.mp hj; omega]
    simp only [pow_succ]
    ring
  rw [hsum, pow_succ a, pow_succ b]
  ring

theorem rsC_sub_shift {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) (a b : ℂ) (n : ℕ) :
    rsC q a b (n+1) - rsC q ((q : ℂ) * a) b (n+1) =
      a * (1 - (q : ℂ)^(n+1)) * rsC q a b n := by
  simp only [rsC, ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_range_succ' _ (n+1)]
  simp only [pow_zero, mul_one, sub_self, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := congrArg Complex.ofReal (qBinomial_factor (n := n) (j := j) hq hq₁)
  push_cast at h
  simp only [Nat.add_sub_add_right, mul_pow, pow_succ a]
  linear_combination (a ^ j * a * b ^ (n-j)) * h

theorem rsC_recurrence {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) (a b : ℂ) (n : ℕ) :
    rsC q a b (n+2) = (a+b) * rsC q a b (n+1) -
      (1 - (q : ℂ)^(n+1)) * (a*b) * rsC q a b n := by
  rw [rsC_shift hq hq₁ a b (n+1)]
  linear_combination -b * rsC_sub_shift hq hq₁ a b n

private theorem rsC_comm (q : ℝ) (a b : ℂ) (n : ℕ) :
    rsC q a b n = rsC q b a n := by
  rw [rsC, rsC, ← Finset.sum_range_reflect _ (n+1)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hc : n - (n-j) = j := by omega
  simp only [Nat.add_sub_cancel, hc]
  have hbin : qBinomial q n (n-j) = qBinomial q n j := by
    rw [qBinomial, qBinomial, hc, mul_comm]
  rw [hbin]
  ring

private noncomputable def pairingTerm (q : ℝ) (a b c d : ℂ) (j k n : ℕ) : ℂ :=
  rsC q a b (n+j) * rsC q c d (n+k) / (qFactorial q n : ℂ)

private theorem pairingTerm_norm_bound {q C : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (hC : 0 ≤ C) (hinv : ∀ n, (qFactorial q n)⁻¹ ≤ C)
    {a b c d : ℂ} (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (j k n : ℕ) :
    ‖pairingTerm q a b c d j k n‖ ≤ C^5 * ((n+j : ℕ) + 1 : ℝ) * ((n+k : ℕ) + 1 : ℝ) * r^(n+j) := by
  have hr : 0 ≤ r := (norm_nonneg a).trans ha
  have hA := norm_rsC_le hq hq₁ hC hinv ha hb (n+j)
  have hZ := norm_rsC_le hq hq₁ hC hinv hc hd (n+k)
  rw [pairingTerm, norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (qFactorial_pos hq hq₁ n).le, div_eq_mul_inv]
  have hA0 : 0 ≤ ((↑(n+j) : ℝ) + 1) * C^2 * r^(n+j) := by positivity
  have hcompare := mul_le_mul (mul_le_mul hA hZ (norm_nonneg _) hA0)
    (hinv n) (inv_nonneg.mpr (qFactorial_pos hq hq₁ n).le)
    (mul_nonneg hA0 (by positivity))
  simpa only [one_pow, mul_one] using hcompare.trans (le_of_eq (by ring))

private theorem pairingTerm_bound_summable (C r : ℝ) (hr : ‖r‖ < 1) (j k : ℕ) :
    Summable (fun n : ℕ => C^5 * ((n+j : ℕ) + 1 : ℝ) * ((n+k : ℕ) + 1 : ℝ) * r^(n+j)) := by
  have h0 := summable_geometric_of_norm_lt_one (R := ℝ) hr
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hr
  have h := (h2.add (h1.mul_left ((j : ℝ) + k + 2))).add
    (h0.mul_left (((j : ℝ) + 1) * ((k : ℝ) + 1)))
  refine (h.mul_left (C^5 * r^j)).congr fun n => ?_
  push_cast
  rw [pow_add r n j]
  ring

private theorem pairingTerm_summable {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {a b c d : ℂ} (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (j k : ℕ) :
    Summable (pairingTerm q a b c d j k) := by
  obtain ⟨C, hC, hinv⟩ := exists_qFactorial_inv_bound hq hq₁
  let r := max ‖a‖ ‖b‖
  have hr : 0 ≤ r := (norm_nonneg a).trans (le_max_left _ _)
  have hr₁ : ‖r‖ < 1 := by simpa [r, Real.norm_of_nonneg hr] using max_lt ha hb
  exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => pairingTerm_norm_bound hq hq₁ hC hinv hc hd
      (le_max_left ‖a‖ ‖b‖) (le_max_right ‖a‖ ‖b‖) j k n)
    (pairingTerm_bound_summable C r hr₁ j k)).of_norm

private noncomputable def pairingSeries (q : ℝ) (a b c d : ℂ) : ℂ :=
  ∑' n : ℕ, pairingTerm q a b c d 0 0 n

private theorem pairingSeries_shift {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {a b c d : ℂ} (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    (1-a*b*(c*d)) * pairingSeries q ((q : ℂ) * a) b c d =
      ((1-a*c) * (1-a*d)) * pairingSeries q a b c d := by
  let aq := (q : ℂ) * a
  have haq : ‖aq‖ < 1 := by
    rw [show aq = (q : ℂ) * a by rfl, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_complex_q_lt_one hq hq₁).le).trans_lt ha
  let P := pairingTerm q a b c d 0 0
  let Q := pairingTerm q aq b c d 0 0
  let T := pairingTerm q a b c d 0 1
  let U := pairingTerm q a b c d 1 0
  have hP : Summable P := pairingTerm_summable hq hq₁ hc hd ha hb 0 0
  have hQ' : Summable Q := pairingTerm_summable hq hq₁ hc hd haq hb 0 0
  have hT : Summable T := pairingTerm_summable hq hq₁ hc hd ha hb 0 1
  have hU : Summable U := pairingTerm_summable hq hq₁ hc hd ha hb 1 0
  have hqF (n : ℕ) :
      (qFactorial q (n+1) : ℂ) = (qFactorial q n : ℂ) * (1-(q : ℂ)^(n+1)) := by
    rw [qFactorial_succ]
    push_cast
    rfl
  have hfac (m : ℕ) : (qFactorial q m : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (qFactorial_pos hq hq₁ m).ne'
  have hp (m : ℕ) : 1 - (q : ℂ)^(m+1) ≠ 0 := by
    exact_mod_cast (sub_pos.mpr (pow_lt_one₀ hq hq₁ (Nat.succ_ne_zero m))).ne'
  have hstep₁ : pairingSeries q a b c d - pairingSeries q aq b c d = a * ∑' n, T n := by
    change (∑' n, P n) - (∑' n, Q n) = _
    rw [← hP.tsum_sub hQ', (hP.sub hQ').tsum_eq_zero_add, ← hT.tsum_mul_left a]
    have h0 : P 0 - Q 0 = 0 := by simp [P,Q,pairingTerm,rsC]
    rw [h0, zero_add]
    apply tsum_congr
    intro n
    change P (n+1) - Q (n+1) = a * T n
    simp only [P,Q,T,pairingTerm, Nat.add_zero, ← sub_mul, ← sub_div, aq]
    rw [rsC_sub_shift hq hq₁, hqF]
    field_simp [hfac, hp]
  have hstep₂ : (∑' n, T n) = (c + d) * (∑' n, P n) - (c*d) * ∑' n, U n := by
    have hbase : T 0 = (c + d) * P 0 := by
      have hq0 : 1 - q ≠ 0 := (sub_pos.mpr hq₁).ne'
      simp only [T,P,pairingTerm,rsC, Finset.sum_range_succ, Finset.sum_range_zero, qBinomial,
        qFactorial, Finset.prod_range_zero]
      simp [hq0]
      ring
    rw [hT.tsum_eq_zero_add, hP.tsum_eq_zero_add, hbase, mul_add, add_sub_assoc]
    have hsP : Summable (fun n => P (n+1)) := hP.comp_injective Nat.succ_injective
    rw [← hsP.tsum_mul_left, ← hU.tsum_mul_left, ← (hsP.mul_left (c+d)).tsum_sub (hU.mul_left (c*d))]
    congr 1
    apply tsum_congr
    intro n
    change T (n+1) = (c+d) * P (n+1) - (c*d) * U n
    simp only [T,P,U,pairingTerm,Nat.add_zero]
    rw [rsC_recurrence hq hq₁, hqF]
    field_simp [hfac, hp]
  have hstep₃ : (∑' n, U n) = a * (∑' n, P n) + b * ∑' n, Q n := by
    rw [← hP.tsum_mul_left, ← hQ'.tsum_mul_left,
      ← (hP.mul_left a).tsum_add (hQ'.mul_left b)]
    apply tsum_congr
    intro n
    simp only [U,P,Q,pairingTerm,Nat.add_zero,aq]
    rw [rsC_shift hq hq₁]
    ring
  change (1-a*b*(c*d)) * (∑' n, Q n) = ((1-a*c) * (1-a*d)) * (∑' n, P n)
  have hcombine : (∑' n, P n) - (∑' n, Q n) =
      a * ((c+d) * (∑' n, P n) - (c*d) * (a * (∑' n, P n) + b * ∑' n, Q n)) := by
    simpa only [pairingSeries, hstep₂, hstep₃] using hstep₁
  linear_combination -hcombine

theorem qPochhammer_ne_zero_small {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {w : ℂ} (hw : ‖w‖ < 1) : qPochhammer q w ≠ 0 := by
  have hqnorm := norm_complex_q_lt_one hq hq₁
  have hs := (summable_geometric_of_norm_lt_one hqnorm).norm.mul_left ‖w‖
  apply tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => -(w * (q : ℂ)^n))
  · intro n hn
    have hEq : (1 : ℂ) = w * (q : ℂ)^n := sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hn)
    have hh : ‖w * (q : ℂ)^n‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg w) (pow_le_one₀ (norm_nonneg _) hqnorm.le)).trans_lt hw
    simp [← hEq] at hh
  · simpa only [norm_neg, norm_mul] using hs

private theorem qPochhammer_step {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) (w : ℂ) :
    qPochhammer q w = (1-w) * qPochhammer q ((q : ℂ) * w) := by
  have hnorm := (summable_geometric_of_norm_lt_one (norm_complex_q_lt_one hq hq₁)).norm
  have hsum : Summable (fun n : ℕ => ‖w * (q : ℂ)^(n+1)‖) := by
    simpa only [norm_mul, Function.comp_def, Nat.succ_eq_add_one] using
      (hnorm.mul_left ‖w‖).comp_injective Nat.succ_injective
  have hm := multipliable_one_sub_of_summable hsum
  unfold qPochhammer
  rw [tprod_eq_zero_mul' (f := fun n : ℕ => 1 - w * (q : ℂ)^n) hm, pow_zero, mul_one]
  apply congrArg ((1-w) * ·)
  apply tprod_congr
  intro n
  rw [pow_succ]
  ring

private theorem qPochhammer_zero_arg (q : ℝ) : qPochhammer q 0 = 1 := by
  simp [qPochhammer]

private theorem pairingSeries_tendsto_zero {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {a b c d : ℂ} (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    Tendsto (fun n : ℕ => pairingSeries q ((q : ℂ)^n * a) b c d) atTop
      (𝓝 (pairingSeries q 0 b c d)) := by
  obtain ⟨C, hC, hinv⟩ := exists_qFactorial_inv_bound hq hq₁
  have hqnorm := norm_complex_q_lt_one hq hq₁
  let r := max ‖a‖ ‖b‖
  have hr : 0 ≤ r := (norm_nonneg a).trans (le_max_left _ _)
  have hr₁ : ‖r‖ < 1 := by simpa [r, Real.norm_of_nonneg hr] using max_lt ha hb
  have ht : Tendsto (fun n : ℕ => (q : ℂ)^n * a) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hqnorm).mul_const a
  apply tendsto_tsum_of_dominated_convergence (pairingTerm_bound_summable C r hr₁ 0 0)
  · intro k
    have hc : Continuous (fun a => pairingTerm q a b c d 0 0 k) := by
      unfold pairingTerm rsC
      fun_prop
    exact (hc.continuousAt (x := 0)).tendsto.comp ht
  · refine .of_forall fun n k => pairingTerm_norm_bound hq hq₁ hC hinv hc hd ?_
      (le_max_right ‖a‖ ‖b‖) 0 0 k
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg a) (pow_le_one₀ (norm_nonneg _) hqnorm.le)).trans
      (le_max_left ‖a‖ ‖b‖)

private noncomputable def pairingNormalized (q : ℝ) (a b c d : ℂ) : ℂ :=
  pairingSeries q a b c d * qPochhammer q (a*c) * qPochhammer q (a*d) /
    qPochhammer q (a*b*(c*d))

private theorem norm_mul_lt_one_of_norm_le_one {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1) :
    ‖a*b‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg a) hb).trans_lt ha

private theorem pairingNormalized_shift {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {a b c d : ℂ} (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    pairingNormalized q ((q : ℂ) * a) b c d = pairingNormalized q a b c d := by
  let aq := (q : ℂ) * a
  have haq : ‖aq‖ < 1 := by
    rw [show aq = (q : ℂ) * a by rfl, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_complex_q_lt_one hq hq₁).le).trans_lt ha
  have hcd : ‖c*d‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hd).trans hc
  have hne₁ : qPochhammer q (a*b*(c*d)) ≠ 0 := qPochhammer_ne_zero_small hq hq₁
    (norm_mul_lt_one_of_norm_le_one (norm_mul_lt_one_of_norm_le_one ha hb.le) hcd)
  have hne₂ : qPochhammer q (aq*b*(c*d)) ≠ 0 := qPochhammer_ne_zero_small hq hq₁
    (norm_mul_lt_one_of_norm_le_one (norm_mul_lt_one_of_norm_le_one haq hb.le) hcd)
  have h1 : qPochhammer q (a*c) = (1-a*c) * qPochhammer q (aq*c) := by
    rw [qPochhammer_step hq hq₁ (a*c), ← mul_assoc (q : ℂ) a c]
  have h2 : qPochhammer q (a*d) = (1-a*d) * qPochhammer q (aq*d) := by
    rw [qPochhammer_step hq hq₁ (a*d), ← mul_assoc (q : ℂ) a d]
  have h3 : qPochhammer q (a*b*(c*d)) = (1-a*b*(c*d)) * qPochhammer q (aq*b*(c*d)) := by
    rw [qPochhammer_step hq hq₁ (a*b*(c*d)), ← mul_assoc (q : ℂ) (a*b), ← mul_assoc (q : ℂ) a b]
  change pairingSeries q aq b c d * qPochhammer q (aq*c) * qPochhammer q (aq*d) /
      qPochhammer q (aq*b*(c*d)) =
    pairingSeries q a b c d * qPochhammer q (a*c) * qPochhammer q (a*d) /
      qPochhammer q (a*b*(c*d))
  rw [div_eq_div_iff hne₂ hne₁, h1, h2, h3]
  linear_combination (qPochhammer q (aq*c) * qPochhammer q (aq*d) * qPochhammer q (aq*b*(c*d))) *
    pairingSeries_shift hq hq₁ hc hd ha hb

private theorem pairingNormalized_eq_at_zero {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {a b c d : ℂ} (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    pairingNormalized q a b c d = pairingSeries q 0 b c d := by
  have hqnorm := norm_complex_q_lt_one hq hq₁
  have ht : Tendsto (fun n : ℕ => (q : ℂ)^n * a) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hqnorm).mul_const a
  have hprod : Continuous (qPochhammer q) :=
    continuous_iff_continuousAt.2 fun x =>
      (qPochhammer_analyticOnNhd hq hq₁ x (mem_univ x)).continuousAt
  have h1 := hprod.continuousAt.tendsto.comp (ht.mul_const c)
  have h2 := hprod.continuousAt.tendsto.comp (ht.mul_const d)
  have h3 := hprod.continuousAt.tendsto.comp ((ht.mul_const b).mul_const (c*d))
  have hlim : Tendsto (fun n : ℕ => pairingNormalized q ((q : ℂ)^n * a) b c d) atTop
      (𝓝 (pairingSeries q 0 b c d)) := by
    have h := (((pairingSeries_tendsto_zero hq hq₁ hc hd ha hb).mul h1).mul h2).div h3
      (by simp [qPochhammer_zero_arg])
    simp only [zero_mul, qPochhammer_zero_arg, mul_one, div_one] at h
    exact h.congr fun n => by
      simp only [pairingNormalized, Pi.div_apply, Function.comp_apply]
  have hconst (n : ℕ) : pairingNormalized q ((q : ℂ)^n * a) b c d = pairingNormalized q a b c d := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hsmall : ‖(q : ℂ)^n * a‖ < 1 := by
        rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hqnorm.le)).trans_lt ha
      rw [pow_succ', mul_assoc, pairingNormalized_shift hq hq₁ hc hd hsmall hb, ih]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr (fun n => (hconst n).symm)) hlim

private theorem pairingSeries_eq_product {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {a b c d : ℂ} (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    pairingSeries q a b c d = qPochhammer q (a*b*(c*d)) /
      (qPochhammer q (a*c) * qPochhammer q (a*d) *
        qPochhammer q (b*c) * qPochhammer q (b*d)) := by
  have h00 : pairingSeries q 0 0 c d = 1 := by
    have hzero (n : ℕ) : rsC q 0 0 (n+1) = 0 := by
      unfold rsC
      apply Finset.sum_eq_zero
      intro j _
      by_cases h : j = 0
      · simp [h]
      · simp [zero_pow h]
    unfold pairingSeries
    rw [(pairingTerm_summable hq hq₁ hc hd (by simp : ‖(0 : ℂ)‖ < 1) (by simp) 0 0).tsum_eq_zero_add]
    simp only [pairingTerm, hzero, zero_mul, zero_div, tsum_zero, add_zero]
    simp [rsC, qFactorial, qBinomial]
  have hswap : pairingSeries q 0 b c d = pairingSeries q b 0 c d := by
    apply tsum_congr
    intro n
    simp only [pairingTerm, rsC_comm q 0 b]
  have hfirst := pairingNormalized_eq_at_zero hq hq₁ hc hd ha hb
  have hsecond := pairingNormalized_eq_at_zero hq hq₁ hc hd hb
    (show ‖(0 : ℂ)‖ < 1 by simp)
  rw [h00] at hsecond
  rw [hswap, pairingNormalized] at hfirst
  have hsecond' : pairingSeries q b 0 c d * qPochhammer q (b*c) * qPochhammer q (b*d) = 1 := by
    simpa only [pairingNormalized, mul_zero, zero_mul, qPochhammer_zero_arg, div_one] using hsecond
  have hAc : qPochhammer q (a*c) ≠ 0 :=
    qPochhammer_ne_zero_small hq hq₁ (norm_mul_lt_one_of_norm_le_one ha hc)
  have hAd : qPochhammer q (a*d) ≠ 0 :=
    qPochhammer_ne_zero_small hq hq₁ (norm_mul_lt_one_of_norm_le_one ha hd)
  have hBc : qPochhammer q (b*c) ≠ 0 :=
    qPochhammer_ne_zero_small hq hq₁ (norm_mul_lt_one_of_norm_le_one hb hc)
  have hBd : qPochhammer q (b*d) ≠ 0 :=
    qPochhammer_ne_zero_small hq hq₁ (norm_mul_lt_one_of_norm_le_one hb hd)
  have hcd : ‖c*d‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hd).trans hc
  have hAB : qPochhammer q (a*b*(c*d)) ≠ 0 := qPochhammer_ne_zero_small hq hq₁
    (norm_mul_lt_one_of_norm_le_one (norm_mul_lt_one_of_norm_le_one ha hb.le) hcd)
  rw [div_eq_iff hAB] at hfirst
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hAc hAd) hBc) hBd)]
  linear_combination (qPochhammer q (b*c) * qPochhammer q (b*d)) * hfirst +
    qPochhammer q (a*b*(c*d)) * hsecond'

theorem rsC_pairing_hasSum {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {a b c d : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    HasSum (fun n : ℕ => rsC q a b n * rsC q c d n / (qFactorial q n : ℂ))
      (qPochhammer q (a*b*(c*d)) /
        (qPochhammer q (a*c) * qPochhammer q (a*d) *
          qPochhammer q (b*c) * qPochhammer q (b*d))) := by
  have h := (pairingTerm_summable hq hq₁ hc hd ha hb 0 0).hasSum
  change HasSum (pairingTerm q a b c d 0 0) (pairingSeries q a b c d) at h
  rw [pairingSeries_eq_product hq hq₁ hc hd ha hb] at h
  exact h

theorem hQ_recurrence {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) {z : ℂ} (hz : z ≠ 0)
    (n : ℕ) :
    (Real.sqrt (1 - q^(n+1)) : ℂ) * hQ q z (n+1) +
    (Real.sqrt (1 - q^n) : ℂ) * hQ q z (n-1) = (z + z⁻¹) * hQ q z n := by
  cases n with
  | zero => exact hQ_wall hq₁ z
  | succ n =>
    have hf (m : ℕ) :
        (Real.sqrt (qFactorial q (m+1)) : ℂ) =
          (Real.sqrt (qFactorial q m) : ℂ) * (Real.sqrt (1 - q^(m+1)) : ℂ) := by
      rw [show qFactorial q (m+1) = qFactorial q m * (1 - q^(m+1)) by
        simp [qFactorial, Finset.prod_range_succ]]
      rw [Real.sqrt_mul (qFactorial_pos hq.le hq₁ m).le, Complex.ofReal_mul]
    have hs (m : ℕ) : (Real.sqrt (1 - q^(m+1)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2
        (sub_pos.mpr (pow_lt_one₀ hq.le hq₁ (Nat.succ_ne_zero m)))).ne'
    have hnorm (m : ℕ) : (Real.sqrt (qFactorial q m) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (qFactorial_pos hq.le hq₁ m)).ne'
    have hs_sq :
        (Real.sqrt (1 - q^(n+1)) : ℂ) ^ 2 = 1 - (q : ℂ) ^ (n+1) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt
        (sub_nonneg.mpr (pow_le_one₀ hq.le hq₁.le)), Complex.ofReal_sub,
        Complex.ofReal_pow, Complex.ofReal_one]
    have hr := rsC_recurrence hq.le hq₁ z z⁻¹ n
    rw [mul_inv_cancel₀ hz, mul_one] at hr
    simp only [hQ, Nat.add_sub_cancel]
    rw [hf (n+1), hr, hf n, ← hs_sq]
    field_simp [hs n, hs (n+1), hnorm n]
    ring

theorem eowTension_exponents :
    (∀ x phi : ℝ, Real.exp (-(eowTension x + 1/2) * phi) = Real.exp (-x * phi)) ∧
    (∀ x : ℝ, eowTension x = x - 1/2) := by
  exact ⟨fun x phi => by simp [eowTension], fun _ => rfl⟩

theorem spectralPairing : SpectralPairing := by
  intro q hq hq₁
  refine ⟨qPochhammer_analyticOnNhd hq.le hq₁, qPochhammer_product_and_zeros hq hq₁,
    fun z hz => ⟨hQ_recurrence hq hq₁ (by intro h; simp [h] at hz), ?_⟩⟩
  intro a b ha hb
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hzi : ‖z⁻¹‖ ≤ 1 := by simp [norm_inv, hz]
  have h := rsC_pairing_hasSum hq.le hq₁ ha hb hz.le hzi
  rw [mul_inv_cancel₀ hz0, mul_one, ← div_eq_mul_inv a z, ← div_eq_mul_inv b z, ← awPsi] at h
  refine h.congr_fun fun n => ?_
  have hf : (↑(Real.sqrt (qFactorial q n)) : ℂ)^2 = (qFactorial q n : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (qFactorial_pos hq.le hq₁ n).le]
  simp only [hQ, div_mul_div_comm, ← sq, hf]

theorem pairingAtEdge : PairingAtEdge := spectralPairing.pairingAtEdge

end KPZJT
