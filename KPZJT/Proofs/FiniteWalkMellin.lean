import KPZJT.Proofs.FiniteScaling
import KPZJT.Proofs.FiniteAWProjection

open Set Filter
open scoped Topology BigOperators

namespace KPZJT

theorem positiveComplexPow_add (q : ℝ) (z w : ℂ) :
    positiveComplexPow q (z+w) = positiveComplexPow q z * positiveComplexPow q w := by
  simp only [positiveComplexPow,mul_add,Complex.exp_add]

theorem positiveComplexPow_natCast {q : ℝ} (hq : 0 < q) (n : ℕ) :
    positiveComplexPow q (n : ℂ) = (q : ℂ)^n := by
  rw [positiveComplexPow, mul_comm, Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log hq]

theorem norm_positiveComplexPow_lt_one {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    {s : ℂ} (hs : 0 < s.re) : ‖positiveComplexPow q s‖ < 1 := by
  rw [positiveComplexPow,Complex.norm_exp, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (Real.log_neg hq hq₁) hs

set_option backward.isDefEq.respectTransparency false in
theorem walkPolynomial_eq_sum {m : ℕ} (p : Fin m → ℂ) (z : ℂ) :
    (∏ i, (1-p i*z)) = ∑ j ∈ Finset.range (m+1), walkPolynomialCoeff p j * z^j := by
  classical
  simp only [sub_eq_add_neg]
  rw [Finset.prod_one_add, Finset.powerset_card_disjiUnion, Finset.sum_disjiUnion]
  simp only [Finset.card_univ, Fintype.card_fin,walkPolynomialCoeff,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s hs => ?_
  change (∏ i ∈ s, -(p i*z)) = (∏ i ∈ s, -p i) * z^j
  simp only [← neg_mul,Finset.prod_mul_distrib,Finset.prod_const,(Finset.mem_powersetCard.mp hs).2]

noncomputable def walkMellinSum {m : ℕ} (q : ℝ) (p : Fin m → ℂ) (s : ℂ) : ℂ :=
  ∑' k : ℕ, (positiveComplexPow q s)^k * ∏ i, (1-p i*(q : ℂ)^k)

theorem walkMellinSum_eq_finite_sum {m : ℕ} {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (p : Fin m → ℂ) {s : ℂ} (hs : 0 < s.re) :
    walkMellinSum q p s =
      ∑ j ∈ Finset.range (m+1), walkPolynomialCoeff p j / (1-positiveComplexPow q (s+j)) := by
  unfold walkMellinSum
  have hnorm (j : ℕ) : ‖positiveComplexPow q (s+j)‖ < 1 :=
    norm_positiveComplexPow_lt_one hq hq₁ (by
      simp only [Complex.add_re,Complex.natCast_re]; positivity)
  have hp (k : ℕ) :
      (positiveComplexPow q s)^k * ∏ i, (1-p i*(q : ℂ)^k) =
        ∑ j ∈ Finset.range (m+1), walkPolynomialCoeff p j * (positiveComplexPow q (s+j))^k := by
    rw [walkPolynomial_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [positiveComplexPow_add, positiveComplexPow_natCast hq, mul_pow,
      show ((q : ℂ)^k)^j = ((q : ℂ)^j)^k by rw [← pow_mul, mul_comm k j, pow_mul]]
    ring
  simp_rw [hp]
  rw [Summable.tsum_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (hnorm j), div_eq_mul_inv]
  · intro j hj
    exact (summable_geometric_of_norm_lt_one (hnorm j)).mul_left _

theorem regularizedQMellin_eq_walkMellinSum_div_qGamma {m : ℕ} {q : ℝ}
    (hq : 0 < q) (hq₁ : q < 1) (p : Fin m → ℂ) {s : ℂ} (hs : 0 < s.re) :
    regularizedQMellin q p s = walkMellinSum q p s / qGamma q s := by
  let w := positiveComplexPow q s
  have hf (j : ℕ) : qPochhammer q w / (1-positiveComplexPow q (s+j)) =
      (∏ l ∈ Finset.range j, (1-positiveComplexPow q (s+l))) *
        qPochhammer q (positiveComplexPow q (s+j+1)) := by
    have he (z : ℕ) : positiveComplexPow q (s + z) = w*(q : ℂ)^z := by
      rw [positiveComplexPow_add, positiveComplexPow_natCast hq]
    have he' : positiveComplexPow q (s+(j : ℂ)+1) = w*(q : ℂ)^(j+1) := by
      simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using he (j+1)
    have hj : 1-positiveComplexPow q (s+j) ≠ 0 := by
      apply sub_ne_zero.mpr
      intro H
      have h := norm_positiveComplexPow_lt_one hq hq₁
        (s := s+j) (by simp only [Complex.add_re,Complex.natCast_re]; positivity)
      rw [← H,norm_one] at h
      exact (lt_irrefl _) h
    rw [awQpochhammer_split hq.le hq₁ w (j+1), TauCeti.qPochhammer_succ, he']
    rw [← he j]
    -- Cancel the factor indexed by `j`.
    calc
      _ = (TauCeti.qPochhammer w (q : ℂ) j * qPochhammer q (w*(q : ℂ)^(j+1))) *
          ((1-positiveComplexPow q (s+j)) / (1-positiveComplexPow q (s+j))) := by
        simp only [div_eq_mul_inv]
        ring
      _ = _ := by
        rw [div_self hj,mul_one]
        simp only [TauCeti.qPochhammer,he]
  rw [walkMellinSum_eq_finite_sum hq hq₁ p hs]
  unfold regularizedQMellin qGamma
  simp only [div_div_eq_mul_div]
  apply congrArg (fun y : ℂ => y /
    (qPochhammer q q * positiveComplexPow (1 - q) (1 - s)))
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, ← hf j]
  change walkPolynomialCoeff p j * (qPochhammer q w / (1-positiveComplexPow q (s+j))) =
    walkPolynomialCoeff p j / (1-positiveComplexPow q (s+j)) * qPochhammer q w
  simp only [div_eq_mul_inv]
  ring

end KPZJT
