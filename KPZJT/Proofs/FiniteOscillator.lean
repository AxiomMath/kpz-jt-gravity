import KPZJT.Proofs.SpectralPairing
import Mathlib.Tactic

open scoped BigOperators

namespace KPZJT

private theorem oscillatorScale_nonneg (q : ℝ) : 0 ≤ oscillatorScale q := by
  unfold oscillatorScale
  positivity

private theorem norm_qAnnihilation_le {q : ℝ} (hq : 0 ≤ q) (x y : ℕ) :
    ‖qAnnihilation q x y‖ ≤ oscillatorScale q := by
  have hs := oscillatorScale_nonneg q
  unfold qAnnihilation
  split_ifs
  · have hh : Real.sqrt (1 - q ^ y) ≤ 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (sub_le_self 1 (pow_nonneg hq y))
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hs (Real.sqrt_nonneg _))]
    exact mul_le_of_le_one_right hs hh
  · simpa only [norm_zero] using hs

private theorem norm_liftedTPlus_le {q : ℝ} (hq : 0 ≤ q) (x y : ℕ × ℤ) :
    ‖liftedTPlus q x y‖ ≤ oscillatorScale q + oscillatorScale q := by
  have hs := oscillatorScale_nonneg q
  unfold liftedTPlus
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs
    · exact norm_qAnnihilation_le hq _ _
    · simpa only [norm_zero] using hs
  · split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg hs]
    · simpa only [norm_zero] using hs

private noncomputable def tiltBound (q : ℝ) (s : ℂ) : ℝ :=
  (‖Complex.exp (-s)‖ + ‖Complex.exp s‖) * (oscillatorScale q + oscillatorScale q)

private theorem tiltBound_nonneg (q : ℝ) (s : ℂ) : 0 ≤ tiltBound q s := by
  unfold tiltBound
  have hs := oscillatorScale_nonneg q
  positivity

private theorem norm_liftedTilt_le {q : ℝ} (hq : 0 ≤ q) (s : ℂ) (x y : ℕ × ℤ) :
    ‖liftedTilt q s x y‖ ≤ tiltBound q s := by
  rw [liftedTilt, tiltBound, add_mul, liftedTMinus]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  all_goals rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_liftedTPlus_le hq _ _) (norm_nonneg _)

private theorem liftedNeighbors_card_le (x : ℕ × ℤ) : (liftedNeighbors x).card ≤ 4 := by
  unfold liftedNeighbors
  have h1 := Finset.card_insert_le (a := (x.1 + 1, x.2))
    ({(x.1 - 1, x.2), (x.1, x.2 + 1), (x.1, x.2 - 1)} : Finset (ℕ × ℤ))
  have h2 := Finset.card_insert_le (a := (x.1 - 1, x.2))
    ({(x.1, x.2 + 1), (x.1, x.2 - 1)} : Finset (ℕ × ℤ))
  have h3 := Finset.card_insert_le (a := (x.1, x.2 + 1))
    ({(x.1, x.2 - 1)} : Finset (ℕ × ℤ))
  simp only [Finset.card_singleton] at h3
  omega

private theorem liftedRightAbsolute_nonneg (q : ℝ) (R : BoundaryRoots) (word : List ℂ)
    (x : ℕ × ℤ) : 0 ≤ liftedRightAbsolute q R word x := by
  induction word generalizing x with
  | nil =>
    unfold liftedRightAbsolute
    split_ifs <;> positivity
  | cons s tail ih =>
    unfold liftedRightAbsolute
    exact Finset.sum_nonneg fun y _ => mul_nonneg (norm_nonneg _) (ih y)

private theorem exists_liftedRightAbsolute_bound {q : ℝ} (hq : 0 ≤ q) (R : BoundaryRoots)
    (hV : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖oscillatorV q R n‖ ≤ C) (word : List ℂ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, liftedRightAbsolute q R word x ≤ M := by
  induction word with
  | nil =>
    obtain ⟨C, hC, hn⟩ := hV
    refine ⟨C, hC, fun x => ?_⟩
    unfold liftedRightAbsolute
    split_ifs
    · exact hn x.1
    · exact hC
  | cons s tail ih =>
    obtain ⟨M, hM, hbound⟩ := ih
    have ht : 0 ≤ tiltBound q s := tiltBound_nonneg q s
    refine ⟨4 * (tiltBound q s * M), by positivity, fun x => ?_⟩
    unfold liftedRightAbsolute
    calc
      _ ≤ ∑ _y ∈ liftedNeighbors x, tiltBound q s * M :=
        Finset.sum_le_sum fun y _ => mul_le_mul (norm_liftedTilt_le hq s x y) (hbound y)
          (liftedRightAbsolute_nonneg q R tail y) ht
      _ = ((liftedNeighbors x).card : ℝ) * (tiltBound q s * M) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast liftedNeighbors_card_le x) (by positivity)

theorem summable_liftedAbsoluteSlice_of_boundaries {q : ℝ} (hq : 0 ≤ q) (R : BoundaryRoots)
    (hW : Summable fun n => ‖oscillatorW q R n‖) (hV : Summable fun n => ‖oscillatorV q R n‖)
    (word : List ℂ) : Summable (liftedAbsoluteSlice q R word) := by
  have hVbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖oscillatorV q R n‖ ≤ C :=
    ⟨∑' n, ‖oscillatorV q R n‖, tsum_nonneg (fun _ => norm_nonneg _),
      fun n => hV.le_tsum n (fun _ _ => norm_nonneg _)⟩
  obtain ⟨M, hM, hbound⟩ := exists_liftedRightAbsolute_bound hq R hVbound word
  let F := Finset.Icc (-(word.length : ℤ)) (word.length : ℤ)
  refine .of_nonneg_of_le (fun n => ?_) (fun n => ?_) (hW.mul_right (F.card * M))
  · exact Finset.sum_nonneg fun χ _ => mul_nonneg (norm_nonneg _)
      (liftedRightAbsolute_nonneg q R word (n, χ))
  · calc
      liftedAbsoluteSlice q R word n ≤ ∑ _χ ∈ F, ‖oscillatorW q R n‖ * M :=
        Finset.sum_le_sum fun χ _ => mul_le_mul_of_nonneg_left (hbound (n, χ)) (norm_nonneg _)
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

private theorem rsC_ofReal (q a b : ℝ) (n : ℕ) :
    rsC q (a : ℂ) (b : ℂ) n = (rogersSzego q a b n : ℂ) := by
  simp only [rsC, rogersSzego, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]

private theorem summable_norm_rogersSzego_div_sqrt {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    {a b : ℝ} (ha : ‖(a : ℂ)‖ < 1) (hb : ‖(b : ℂ)‖ < 1) :
    Summable (fun n => ‖(((rogersSzego q a b n / Real.sqrt (qFactorial q n)) : ℝ) : ℂ)‖) := by
  obtain ⟨C, hC, hinv⟩ := exists_qFactorial_inv_bound hq hq1
  let r := max ‖(a : ℂ)‖ ‖(b : ℂ)‖
  have hr : 0 ≤ r := (norm_nonneg (a : ℂ)).trans (le_max_left _ _)
  have hr1 : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr]; exact max_lt ha hb
  have hsum : Summable (fun n : ℕ => ((n : ℝ) + 1) * (C ^ 2 * Real.sqrt C) * r ^ n) := by
    refine (((summable_pow_mul_geometric_of_norm_lt_one 1 hr1).add
      (summable_geometric_of_norm_lt_one hr1)).mul_right (C ^ 2 * Real.sqrt C)).congr ?_
    intro n
    simp only [pow_one]
    ring
  refine .of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hsum
  have hA := norm_rsC_le hq hq1 hC hinv (le_max_left ‖(a : ℂ)‖ ‖(b : ℂ)‖)
    (le_max_right ‖(a : ℂ)‖ ‖(b : ℂ)‖) n
  have hC' : (Real.sqrt (qFactorial q n))⁻¹ ≤ Real.sqrt C := by
    rw [← Real.sqrt_inv]
    exact Real.sqrt_le_sqrt (hinv n)
  rw [Complex.ofReal_div, ← rsC_ofReal, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv]
  have hnonneg : 0 ≤ (Real.sqrt (qFactorial q n))⁻¹ := by positivity
  exact (mul_le_mul hA hC' hnonneg (by positivity)).trans_eq (by ring)

private theorem oscillator_roots_norm {R : BoundaryRoots} (hR : oscillatorConvergenceDomain R) :
    ‖(R.A : ℂ)‖ < 1 ∧ ‖(R.B : ℂ)‖ < 1 ∧ ‖(R.C : ℂ)‖ < 1 ∧ ‖(R.D : ℂ)‖ < 1 := by
  obtain ⟨hA0, hA1, hC0, hC1, hB1, hB0, hD1, hD0⟩ := hR
  have hA : ‖(R.A : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hA0]
  have hC : ‖(R.C : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hC0]
  have hB : ‖(R.B : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonpos hB0]; linarith
  have hD : ‖(R.D : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonpos hD0]; linarith
  exact ⟨hA, hB, hC, hD⟩

theorem oscillator_boundaries_summable {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (R : BoundaryRoots)
    (hR : oscillatorConvergenceDomain R) :
    Summable (fun n => ‖oscillatorW q R n‖) ∧ Summable (fun n => ‖oscillatorV q R n‖) := by
  obtain ⟨hA, hB, hC, hD⟩ := oscillator_roots_norm hR
  exact ⟨summable_norm_rogersSzego_div_sqrt hq hq1 hC hD,
    summable_norm_rogersSzego_div_sqrt hq hq1 hA hB⟩

theorem summable_liftedAbsoluteSlice {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (R : BoundaryRoots)
    (hR : oscillatorConvergenceDomain R) (word : List ℂ) :
    Summable (liftedAbsoluteSlice q R word) := by
  obtain ⟨hW, hV⟩ := oscillator_boundaries_summable hq hq1 R hR
  exact summable_liftedAbsoluteSlice_of_boundaries hq R hW hV word

theorem liftedRightContraction_cons (q : ℝ) (R : BoundaryRoots) (s : ℂ)
    (word : List ℂ) (n : ℕ) (χ : ℤ) :
    liftedRightContraction q R (s :: word) (n, χ) =
      (Complex.exp (-s) * (oscillatorScale q : ℂ)) *
        ((Real.sqrt (1 - q^(n+1)) : ℂ) * liftedRightContraction q R word (n+1, χ) +
          liftedRightContraction q R word (n, χ+1)) +
      (Complex.exp s * (oscillatorScale q : ℂ)) *
        ((Real.sqrt (1 - q^n) : ℂ) * liftedRightContraction q R word (n-1, χ) +
          liftedRightContraction q R word (n, χ-1)) := by
  simp (disch := simp <;> omega) only [liftedRightContraction, liftedNeighbors,
    Finset.sum_insert, Finset.sum_singleton]
  cases n <;> simp +arith [liftedTilt, liftedTMinus, liftedTPlus, qAnnihilation] <;> ring

theorem liftedRightContraction_eq_zero_of_outside (q : ℝ) (R : BoundaryRoots) (word : List ℂ)
    (n : ℕ) (χ : ℤ) (h : χ ∉ Finset.Icc (-(word.length : ℤ)) (word.length : ℤ)) :
    liftedRightContraction q R word (n, χ) = 0 := by
  induction word generalizing n χ with
  | nil =>
    have hz : χ ≠ 0 := by simpa using h
    simp [liftedRightContraction, hz]
  | cons s word ih =>
    rw [liftedRightContraction_cons]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, Finset.mem_Icc] at h
    have h0 : χ ∉ Finset.Icc (-(word.length : ℤ)) (word.length : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    have hp : χ + 1 ∉ Finset.Icc (-(word.length : ℤ)) (word.length : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    have hm : χ - 1 ∉ Finset.Icc (-(word.length : ℤ)) (word.length : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    rw [ih (n+1) χ h0, ih n (χ+1) hp, ih (n-1) χ h0, ih n (χ-1) hm]
    ring

private theorem liftedRightContraction_summable_free (q : ℝ) (R : BoundaryRoots)
    (word : List ℂ) (n : ℕ) : Summable (fun χ : ℤ => liftedRightContraction q R word (n, χ)) :=
  summable_of_ne_finset_zero (s := Finset.Icc (-(word.length : ℤ)) (word.length : ℤ))
    (liftedRightContraction_eq_zero_of_outside q R word n)

noncomputable def collapsedRightContraction (q : ℝ) (R : BoundaryRoots) (word : List ℂ)
    (n : ℕ) : ℂ := ∑' χ : ℤ, liftedRightContraction q R word (n, χ)

theorem collapsedRightContraction_nil (q : ℝ) (R : BoundaryRoots) (n : ℕ) :
    collapsedRightContraction q R [] n = oscillatorV q R n := by
  unfold collapsedRightContraction
  simp only [liftedRightContraction, tsum_ite_eq]

theorem collapsedRightContraction_cons (q : ℝ) (R : BoundaryRoots) (s : ℂ)
    (word : List ℂ) (n : ℕ) :
    collapsedRightContraction q R (s :: word) n =
      (Complex.exp (-s) * (oscillatorScale q : ℂ)) *
        ((Real.sqrt (1 - q^(n+1)) : ℂ) * collapsedRightContraction q R word (n+1) +
          collapsedRightContraction q R word n) +
      (Complex.exp s * (oscillatorScale q : ℂ)) *
        ((Real.sqrt (1 - q^n) : ℂ) * collapsedRightContraction q R word (n-1) +
          collapsedRightContraction q R word n) := by
  let f (m : ℕ) (χ : ℤ) := liftedRightContraction q R word (m, χ)
  have h (m : ℕ) : HasSum (f m) (collapsedRightContraction q R word m) :=
    (liftedRightContraction_summable_free q R word m).hasSum
  have hp : HasSum (fun χ => f n (χ + 1)) (collapsedRightContraction q R word n) :=
    (Equiv.addRight (1 : ℤ)).hasSum_iff.mpr (h n)
  have hm : HasSum (fun χ => f n (χ - 1)) (collapsedRightContraction q R word n) := by
    simp_rw [sub_eq_add_neg]
    exact (Equiv.addRight (-1 : ℤ)).hasSum_iff.mpr (h n)
  have hp' := (((h (n+1)).mul_left (Real.sqrt (1 - q^(n+1)) : ℂ)).add hp).mul_left
    (Complex.exp (-s) * (oscillatorScale q : ℂ))
  have hm' := (((h (n-1)).mul_left (Real.sqrt (1 - q^n) : ℂ)).add hm).mul_left
    (Complex.exp s * (oscillatorScale q : ℂ))
  simpa only [collapsedRightContraction, liftedRightContraction_cons] using (hp'.add hm').tsum_eq

theorem liftedStartSlice_eq_collapsedRightContraction (q : ℝ) (R : BoundaryRoots)
    (word : List ℂ) (n : ℕ) :
    liftedStartSlice q R word n = oscillatorW q R n * collapsedRightContraction q R word n := by
  rw [liftedStartSlice, ← Finset.mul_sum, collapsedRightContraction]
  congr 1
  symm
  exact tsum_eq_sum (liftedRightContraction_eq_zero_of_outside q R word n)

noncomputable def oscillatorOccupied (q : ℝ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  f n + (Real.sqrt (1 - q^(n+1)) : ℂ) * f (n+1)

noncomputable def oscillatorEmpty (q : ℝ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  f n + (Real.sqrt (1 - q^n) : ℂ) * f (n-1)

private theorem sq_oscillatorCoefficient {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    (Real.sqrt (1 - q^n) : ℂ)^2 = 1 - (q : ℂ)^n := by
  exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ hq hq1.le) : 0 ≤ 1 - q^n)

theorem oscillator_dehp {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (f : ℕ → ℂ) (n : ℕ) :
    oscillatorOccupied q (oscillatorEmpty q f) n - (q : ℂ) * oscillatorEmpty q (oscillatorOccupied q f) n =
      (1 - (q : ℂ)) * (oscillatorOccupied q f n + oscillatorEmpty q f n) := by
  cases n with
  | zero =>
    simp only [oscillatorOccupied, oscillatorEmpty, Nat.zero_add, Nat.reduceSub, pow_zero,
      sub_self, Real.sqrt_zero, Complex.ofReal_zero, zero_mul, add_zero]
    have h := sq_oscillatorCoefficient hq hq1 1
    linear_combination f 0 * h
  | succ n =>
    simp only [oscillatorOccupied, oscillatorEmpty, Nat.add_sub_cancel]
    have hnext := sq_oscillatorCoefficient hq hq1 (n+1+1)
    have hprev := sq_oscillatorCoefficient hq hq1 (n+1)
    rw [pow_succ] at hnext
    linear_combination f (n+1) * hnext - (q : ℂ) * f (n+1) * hprev

private noncomputable def normalizedRS (q : ℝ) (a b : ℂ) (n : ℕ) : ℂ :=
  rsC q a b n / (Real.sqrt (qFactorial q n) : ℂ)

private theorem normalizedRS_ofReal (q a b : ℝ) (n : ℕ) :
    normalizedRS q (a : ℂ) (b : ℂ) n =
      (((rogersSzego q a b n / Real.sqrt (qFactorial q n)) : ℝ) : ℂ) := by
  rw [normalizedRS, rsC_ofReal, Complex.ofReal_div]

private theorem sqrt_qFactorial_succ {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    (Real.sqrt (qFactorial q (n+1)) : ℂ) =
      (Real.sqrt (qFactorial q n) : ℂ) * (Real.sqrt (1 - q^(n+1)) : ℂ) := by
  rw [qFactorial_succ, Real.sqrt_mul (qFactorial_pos hq hq1 n).le, Complex.ofReal_mul]

private theorem sqrt_qFactorial_ne_zero {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    (Real.sqrt (qFactorial q n) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (qFactorial_pos hq hq1 n)).ne'

private theorem sqrt_qCoefficient_ne_zero {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    (Real.sqrt (1 - q^(n+1)) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (sub_pos.mpr (pow_lt_one₀ hq hq1 n.succ_ne_zero))).ne'

private theorem normalizedRS_recurrence {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (a b : ℂ) (n : ℕ) :
    (Real.sqrt (1 - q^(n+1)) : ℂ) * normalizedRS q a b (n+1) +
      (a*b) * (Real.sqrt (1 - q^n) : ℂ) * normalizedRS q a b (n-1) =
    (a+b) * normalizedRS q a b n := by
  cases n with
  | zero =>
    have hq' : 1 - (q : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hq1 : 0 < 1 - q).ne'
    have hs := sqrt_qCoefficient_ne_zero hq hq1 0
    have h1 : rsC q a b 1 = a+b := by
      simp [rsC, Finset.sum_range_succ, qBinomial, qFactorial, hq', add_comm]
    simp only [Nat.zero_add, Nat.reduceSub, pow_zero, sub_self, Real.sqrt_zero,
      Complex.ofReal_zero, mul_zero, zero_mul, add_zero, normalizedRS, h1]
    have hfac0 : qFactorial q 0 = 1 := by simp [qFactorial]
    rw [sqrt_qFactorial_succ hq hq1 0, hfac0, Real.sqrt_one, Complex.ofReal_one, one_mul, div_one]
    field_simp [hs]
    simp [rsC, qBinomial, qFactorial]
    ring
  | succ n =>
    let d := (Real.sqrt (qFactorial q (n+1)) : ℂ)
    let c := (Real.sqrt (1 - q^(n+1)) : ℂ)
    let e := (Real.sqrt (1 - q^(n+2)) : ℂ)
    have hn : d ≠ 0 := sqrt_qFactorial_ne_zero hq hq1 _
    have he : e ≠ 0 := sqrt_qCoefficient_ne_zero hq hq1 (n+1)
    have hc : c^2 = 1 - (q : ℂ)^(n+1) := sq_oscillatorCoefficient hq hq1 _
    have hfac : d = (Real.sqrt (qFactorial q n) : ℂ) * c := sqrt_qFactorial_succ hq hq1 n
    have hnext : e * (rsC q a b (n+2) / (d*e)) = rsC q a b (n+2) / d := by
      field_simp
    have hprev : (a*b) * c * normalizedRS q a b n =
        (a*b) * (1 - (q : ℂ)^(n+1)) * rsC q a b n / d := by
      rw [normalizedRS, hfac, ← hc]
      field_simp [sqrt_qFactorial_ne_zero hq hq1 n, sqrt_qCoefficient_ne_zero hq hq1 n]
    change e * normalizedRS q a b (n+2) + (a*b) * c * normalizedRS q a b n =
      (a+b) * normalizedRS q a b (n+1)
    rw [hprev, normalizedRS, sqrt_qFactorial_succ hq hq1 (n+1)]
    change e * (rsC q a b (n+2) / (d*e)) + _ = (a+b) * (rsC q a b (n+1) / d)
    rw [hnext, ← add_div, ← mul_div_assoc, rsC_recurrence hq hq1 a b n]
    congr 1
    ring

private theorem oscillator_boundary_pair {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : -1 < b) (n : ℕ) :
    let α := (1 - q) / ((1+a)*(1+b))
    let γ := -a * b * α
    let v := normalizedRS q (a : ℂ) (b : ℂ)
    (α : ℂ) * oscillatorOccupied q v n - (γ : ℂ) * oscillatorEmpty q v n =
      (1 - (q : ℂ)) * v n := by
  let v := normalizedRS q (a : ℂ) (b : ℂ)
  let α := (1 - q) / ((1+a)*(1+b))
  have hα : α * ((1+a)*(1+b)) = 1 - q :=
    div_mul_cancel₀ _ (mul_pos (by linarith) (by linarith)).ne'
  have hα' : (α : ℂ) * ((1+(a : ℂ))*(1+(b : ℂ))) = 1 - (q : ℂ) := by exact_mod_cast hα
  have hr := normalizedRS_recurrence hq hq1 (a : ℂ) (b : ℂ) n
  change (α : ℂ) * oscillatorOccupied q v n - ((-a*b*α : ℝ) : ℂ) * oscillatorEmpty q v n = _
  simp only [oscillatorOccupied, oscillatorEmpty, Complex.ofReal_mul, Complex.ofReal_neg]
  linear_combination (α : ℂ) * hr + v n * hα'

theorem oscillator_rightBoundary {q : ℝ} {R : BoundaryRoots} (hR : physicalRoots q R) (n : ℕ) :
    (rootRates q R).β * oscillatorOccupied q (oscillatorV q R) n -
      (rootRates q R).δ * oscillatorEmpty q (oscillatorV q R) n =
      (1 - (q : ℂ)) * oscillatorV q R n := by
  have hv : normalizedRS q (R.A : ℂ) (R.B : ℂ) = oscillatorV q R :=
    funext (normalizedRS_ofReal q R.A R.B)
  simpa only [hv, rootRates] using oscillator_boundary_pair hR.1 hR.2.1 hR.2.2.1 hR.2.2.2.2.1 n

theorem oscillator_leftBoundary {q : ℝ} {R : BoundaryRoots} (hR : physicalRoots q R) (n : ℕ) :
    (rootRates q R).α * oscillatorOccupied q (oscillatorW q R) n -
      (rootRates q R).γ * oscillatorEmpty q (oscillatorW q R) n =
      (1 - (q : ℂ)) * oscillatorW q R n := by
  have hw : normalizedRS q (R.C : ℂ) (R.D : ℂ) = oscillatorW q R :=
    funext (normalizedRS_ofReal q R.C R.D)
  simpa only [hw, rootRates] using oscillator_boundary_pair hR.1 hR.2.1 hR.2.2.2.1 hR.2.2.2.2.2.2.1 n

private theorem norm_mul_lt_one_of_norm_le_one {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1) :
    ‖a * b‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans_lt ha

theorem liftedMatrixElement_nil_ne_zero {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (R : BoundaryRoots)
    (hR : oscillatorConvergenceDomain R) : liftedMatrixElement q R [] ≠ 0 := by
  obtain ⟨hA, hB, hC, hD⟩ := oscillator_roots_norm hR
  have h := rsC_pairing_hasSum hq hq1 hC hD hA.le hB.le
  have hs : liftedMatrixElement q R [] =
      (∑' n, rsC q (R.C : ℂ) (R.D : ℂ) n * rsC q (R.A : ℂ) (R.B : ℂ) n / (qFactorial q n : ℂ)) := by
    unfold liftedMatrixElement
    apply tsum_congr
    intro n
    rw [liftedStartSlice_eq_collapsedRightContraction, collapsedRightContraction_nil,
      oscillatorW, oscillatorV, Complex.ofReal_div, Complex.ofReal_div, ← rsC_ofReal, ← rsC_ofReal,
      div_mul_div_comm, ← sq]
    have hsq : (Real.sqrt (qFactorial q n) : ℂ)^2 = (qFactorial q n : ℂ) := by
      exact_mod_cast Real.sq_sqrt (qFactorial_pos hq hq1 n).le
    rw [hsq]
  rw [hs, h.tsum_eq]
  have hnorm := norm_mul_lt_one_of_norm_le_one (norm_mul_lt_one_of_norm_le_one hC hD.le)
    (norm_mul_lt_one_of_norm_le_one hA hB.le).le
  apply div_ne_zero (qPochhammer_ne_zero_small hq hq1 hnorm)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (qPochhammer_ne_zero_small hq hq1 (norm_mul_lt_one_of_norm_le_one hC hA.le))
    (qPochhammer_ne_zero_small hq hq1 (norm_mul_lt_one_of_norm_le_one hC hB.le)))
    (qPochhammer_ne_zero_small hq hq1 (norm_mul_lt_one_of_norm_le_one hD hA.le)))
    (qPochhammer_ne_zero_small hq hq1 (norm_mul_lt_one_of_norm_le_one hD hB.le))

noncomputable def oscillatorLetter (q : ℝ) (b : Bool) : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun f := if b then oscillatorOccupied q f else oscillatorEmpty q f
  map_add' f g := by
    funext n
    cases b <;> simp [oscillatorOccupied, oscillatorEmpty] <;> ring
  map_smul' c f := by
    funext n
    cases b <;> simp [oscillatorOccupied, oscillatorEmpty] <;> ring

noncomputable def oscillatorWord (q : ℝ) : List Bool → Module.End ℂ (ℕ → ℂ)
  | [] => 1
  | b :: word => oscillatorLetter q b * oscillatorWord q word

theorem oscillatorWord_append (q : ℝ) (l r : List Bool) :
    oscillatorWord q (l ++ r) = oscillatorWord q l * oscillatorWord q r := by
  induction l with
  | nil => simp [oscillatorWord]
  | cons b l ih => simp [oscillatorWord, ih, mul_assoc]

theorem oscillatorWord_dehp {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (l r : List Bool) :
    oscillatorWord q (l ++ [true, false] ++ r) -
      (q : ℂ) • oscillatorWord q (l ++ [false, true] ++ r) =
        (1 - (q : ℂ)) • (oscillatorWord q (l ++ [true] ++ r) + oscillatorWord q (l ++ [false] ++ r)) := by
  have h : oscillatorLetter q true * oscillatorLetter q false -
      (q : ℂ) • (oscillatorLetter q false * oscillatorLetter q true) =
      (1 - (q : ℂ)) • (oscillatorLetter q true + oscillatorLetter q false) := by
    ext f n
    exact oscillator_dehp hq hq1 f n
  have h' := congrArg (fun op => oscillatorWord q l * op * oscillatorWord q r) h
  simpa only [oscillatorWord_append, oscillatorWord, mul_one, mul_sub, sub_mul, mul_add,
    add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc] using h'

end KPZJT
