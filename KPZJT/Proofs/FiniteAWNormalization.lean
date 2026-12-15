import KPZJT.Proofs.SpectralPairing
import PaperLib.Analysis.OrthogonalPolynomials.AskeyWilson.Orthogonality
import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter Set MeasureTheory
open scoped Topology BigOperators Interval

namespace KPZJT

theorem qPochhammer_eq_qPochhammerInf {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (w : ℂ) : qPochhammer q w = TauCeti.qPochhammerInf w (q : ℂ) := by
  have hqnorm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq] using hq₁
  have hs : Summable (fun n : ℕ => ‖w * (q : ℂ)^n‖) := by
    simpa only [norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg _) hqnorm).mul_left ‖w‖
  have hs' : Summable (fun n : ℕ => ‖w * (q : ℂ)^(n+1)‖) := hs.comp_injective Nat.succ_injective
  unfold qPochhammer
  rw [tprod_eq_zero_mul' (f := fun n : ℕ => 1 - w * (q : ℂ)^n)
    (multipliable_one_sub_of_summable hs'), pow_zero, mul_one, TauCeti.qPochhammerInf_def]
  exact congrArg ((1 - w) * ·) (tprod_congr fun k => by rw [mul_comm w])

private noncomputable def awFourierExp (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

private theorem awFourierExp_norm (θ : ℝ) : ‖awFourierExp θ‖ = 1 := by
  simp [awFourierExp]

private theorem awFourierExp_ne_zero (θ : ℝ) : awFourierExp θ ≠ 0 :=
  Complex.exp_ne_zero _

private theorem integral_awFourierExp_zpow (n : ℤ) :
    (∫ θ in (0 : ℝ)..Real.pi, (awFourierExp θ) ^ (2*n)) =
      if n = 0 then (Real.pi : ℂ) else 0 := by
  by_cases hn : n = 0
  · simp [hn]
  · have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hne : (2 * (n : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hnc) Complex.I_ne_zero
    have he (θ : ℝ) : awFourierExp θ ^ (2*n) =
        Complex.exp ((2 * (n : ℂ) * Complex.I) * θ) := by
      rw [awFourierExp, ← Complex.exp_int_mul]
      push_cast
      ring_nf
    simp_rw [he]
    rw [integral_exp_mul_complex hne, ite_eq_right hn]
    have hπ : Complex.exp ((2 * (n : ℂ) * Complex.I) * Real.pi) = 1 := by
      rw [show (2 * (n : ℂ) * Complex.I) * Real.pi =
        (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I]
    simp [hπ]

theorem integral_qPochhammer_zero_boundary {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) :
    (∫ θ in (0 : ℝ)..Real.pi,
      qPochhammer q q * qPochhammer q ((awFourierExp θ)^2) *
        qPochhammer q (((awFourierExp θ)^2)⁻¹)) = 2 * (Real.pi : ℂ) := by
  classical
  let c (n : ℤ) : ℂ := (-1 : ℂ)^n * (q : ℂ)^(n*(n-1)/2)
  let F (n : ℤ) (θ : ℝ) : ℂ :=
    c n * ((awFourierExp θ)^(2*n) - (awFourierExp θ)^(2*(n-1)))
  have hqnorm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq] using hq₁
  have hsum θ : HasSum (fun n => F n θ)
      (qPochhammer q q * qPochhammer q ((awFourierExp θ)^2) *
        qPochhammer q (((awFourierExp θ)^2)⁻¹)) := by
    let z := awFourierExp θ
    have hz : z ≠ 0 := awFourierExp_ne_zero θ
    have hz2 : z ^ (2 : ℤ) = z^2 := by norm_cast
    have hj := (QCalculus.hasSum_jacobi_triple_product hqnorm (pow_ne_zero 2 hz)).mul_right
      (1 - (z^2)⁻¹)
    have hp := TauCeti.qPochhammerInf_eq_mul_shift hqnorm ((z^2)⁻¹)
    rw [show (z^2)⁻¹ * (q : ℂ) = (q : ℂ) / z^2 by ring] at hp
    rw [qPochhammer_eq_qPochhammerInf hq hq₁, qPochhammer_eq_qPochhammerInf hq hq₁,
      qPochhammer_eq_qPochhammerInf hq hq₁, hp]
    rw [show TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) * TauCeti.qPochhammerInf (z^2) (q : ℂ) *
        ((1 - (z^2)⁻¹) * TauCeti.qPochhammerInf ((q : ℂ) / z^2) (q : ℂ)) =
        TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) * TauCeti.qPochhammerInf (z^2) (q : ℂ) *
        TauCeti.qPochhammerInf ((q : ℂ) / z^2) (q : ℂ) * (1 - (z^2)⁻¹) by ring]
    refine hj.congr_fun fun n => ?_
    symm
    change c n * (z^2)^n * (1 - (z^2)⁻¹) = c n * (z^(2*n) - z^(2*(n-1)))
    have he : (z^2)^n * (z^2)⁻¹ = z^(2*(n-1)) := by
      rw [← zpow_neg_one, ← zpow_add₀ (pow_ne_zero 2 hz), ← hz2, ← zpow_mul,
        ← sub_eq_add_neg]
    have hpow : (z^2)^n = z^(2*n) := by rw [← hz2, ← zpow_mul]
    rw [mul_assoc, mul_sub, mul_one, he, hpow]
  have hc : Continuous awFourierExp := by unfold awFourierExp; fun_prop
  have hFc (n : ℤ) : Continuous (F n) := by
    unfold F
    exact continuous_const.mul ((hc.zpow₀ _ fun x => Or.inl (awFourierExp_ne_zero x)).sub
      (hc.zpow₀ _ fun x => Or.inl (awFourierExp_ne_zero x)))
  have hFs : Summable (fun n : ℤ => 2 * ‖c n‖) := by
    have h := QCalculus.summable_norm_jacobi_triple_product hqnorm (one_ne_zero : (1 : ℂ) ≠ 0)
    simpa only [one_zpow, mul_one, c] using h.mul_left 2
  have statement := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := (volume : Measure ℝ)) (a := 0) (b := Real.pi) (F := F)
    (fun n _ => 2 * ‖c n‖)
    (fun n => (hFc n).aestronglyMeasurable)
    (fun n => .of_forall fun θ _ => by
      dsimp [F]
      calc ‖c n * (awFourierExp θ ^ (2*n) - awFourierExp θ ^ (2*(n-1)))‖
        _ = ‖c n‖ * ‖awFourierExp θ ^ (2*n) - awFourierExp θ ^ (2*(n-1))‖ := norm_mul _ _
        _ ≤ _ := by
          rw [mul_comm (2 : ℝ)]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          simpa only [norm_zpow, awFourierExp_norm, one_zpow, one_add_one_eq_two] using
            norm_sub_le (awFourierExp θ ^ (2*n)) (awFourierExp θ ^ (2*(n-1))))
    (.of_forall fun _ _ => hFs)
    intervalIntegrable_const
    (.of_forall fun θ _ => hsum θ)
  have hIntegral (n : ℤ) : (∫ θ in (0 : ℝ)..Real.pi, F n θ) =
      (if n = 0 then (Real.pi : ℂ) else 0) + (if n = 1 then (Real.pi : ℂ) else 0) := by
    have hcont (j : ℤ) : Continuous (fun θ => (awFourierExp θ) ^ (2*j)) :=
      hc.zpow₀ _ fun x => Or.inl (awFourierExp_ne_zero x)
    unfold F
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((hcont n).intervalIntegrable _ _)
        ((hcont (n-1)).intervalIntegrable _ _), integral_awFourierExp_zpow, integral_awFourierExp_zpow]
    rcases eq_or_ne n 0 with rfl | hn₀
    · simp [c]
    rcases eq_or_ne n 1 with rfl | hn₁
    · norm_num [c]
    · simp [hn₀, hn₁, sub_eq_zero]
  have hp₀ : HasSum (fun n : ℤ => if n = 0 then (Real.pi : ℂ) else 0) (Real.pi : ℂ) := by
    simpa using hasSum_single (f := fun n : ℤ => if n = 0 then (Real.pi : ℂ) else 0) 0
      (fun n hn => ite_eq_right hn)
  have hp₁ : HasSum (fun n : ℤ => if n = 1 then (Real.pi : ℂ) else 0) (Real.pi : ℂ) := by
    simpa using hasSum_single (f := fun n : ℤ => if n = 1 then (Real.pi : ℂ) else 0) 1
      (fun n hn => ite_eq_right hn)
  have out := statement.unique ((hp₀.add hp₁).congr_fun hIntegral)
  simpa only [two_mul] using out

theorem askeyWilsonPairing_zero_params_value {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) :
    Polynomial.askeyWilsonPairing 0 0 0 0 (q : ℂ) 1 1 = (qPochhammer q q)⁻¹ := by
  have hP : qPochhammer q (q : ℂ) ≠ 0 := qPochhammer_ne_zero_small hq hq₁
    (by simpa [Real.norm_of_nonneg hq] using hq₁)
  have hi := integral_qPochhammer_zero_boundary hq hq₁
  simp_rw [mul_assoc (qPochhammer q (q : ℂ)), intervalIntegral.integral_const_mul] at hi
  rw [Polynomial.askeyWilsonPairing_def]
  simp only [Polynomial.eval_one, one_mul, Polynomial.askeyWilsonTrigWeight_def,
    Polynomial.askeyWilsonLaurentWeight_def, zero_mul,
    TauCeti.qPochhammerInf_zero_left, mul_one, div_one]
  have hProd (θ : ℝ) :
      TauCeti.qPochhammerInf (Complex.exp ((θ : ℂ)*Complex.I) ^ (2 : ℕ)) (q : ℂ) *
        TauCeti.qPochhammerInf (Complex.exp ((θ : ℂ)*Complex.I) ^ (-2 : ℤ)) (q : ℂ) =
      qPochhammer q (awFourierExp θ ^ 2) * qPochhammer q ((awFourierExp θ ^ 2)⁻¹) := by
    rw [qPochhammer_eq_qPochhammerInf hq hq₁, qPochhammer_eq_qPochhammerInf hq hq₁,
      awFourierExp, show (-2 : ℤ) = -(2 : ℤ) by norm_num, zpow_neg]
    rfl
  simp_rw [hProd]
  have hπ : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hh : (∫ θ in (0 : ℝ)..Real.pi, qPochhammer q (awFourierExp θ ^ 2) *
      qPochhammer q ((awFourierExp θ ^ 2)⁻¹)) =
      (qPochhammer q q)⁻¹ * (2 * (Real.pi : ℂ)) := by
    exact (eq_inv_mul_iff_mul_eq₀ hP).2 hi
  rw [hh]
  field_simp

theorem askeyWilsonPairing_one_value {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    {a b c d : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) :
    Polynomial.askeyWilsonPairing a b c d (q : ℂ) 1 1 =
      (qPochhammer q (a*b*c*d) /
        (qPochhammer q (a*b) * qPochhammer q (a*c) * qPochhammer q (a*d) *
          qPochhammer q (b*c) * qPochhammer q (b*d) * qPochhammer q (c*d))) *
        (qPochhammer q q)⁻¹ := by
  rw [Polynomial.askeyWilsonPairing_one_eq_mul_zero ha hb hc hd hq hq₁,
    askeyWilsonPairing_zero_params_value hq.le hq₁]
  simp only [qPochhammer_eq_qPochhammerInf hq.le hq₁]

theorem askeyWilsonPairing_monomial_eq_shift {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (c d : ℂ) (n : ℕ) :
    Polynomial.askeyWilsonPairing a b c d (q : ℂ)
      (Polynomial.askeyWilsonMonomial a (q : ℂ) n) 1 =
      Polynomial.askeyWilsonPairing (a * (q : ℂ)^n) b c d (q : ℂ) 1 1 := by
  have hqnorm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq] using hq₁
  rw [Polynomial.askeyWilsonPairing_def, Polynomial.askeyWilsonPairing_def]
  simp only [Polynomial.eval_one, one_mul, mul_one]
  apply congrArg (fun x : ℂ => (2 * (Real.pi : ℂ))⁻¹ * x)
  apply intervalIntegral.integral_congr
  intro θ _
  simpa only [Polynomial.askeyWilsonMonomial_zero, Polynomial.eval_one, pow_zero, mul_one] using
    Polynomial.mul_askeyWilsonMonomial_askeyWilsonTrigWeight ha hb c d hqnorm n 0 θ

end KPZJT
