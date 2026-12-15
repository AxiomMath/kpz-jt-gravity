module

public import KPZJT.Proofs.SpectralBoundaryNormalizer

public section

open Filter Set
open scoped Topology

namespace KPZJT

private theorem boundaryCoefficient_zero (eps x y : ℝ) :
    boundaryCoefficient eps x y 0 = 1 := by
  rw [boundaryCoefficient_eq_rsC]
  simp [rsC, qBinomial, qFactorial]

private theorem boundaryCoefficient_one (eps x y : ℝ) (he : 0 < eps) :
    let q := Real.exp (-eps)
    boundaryCoefficient eps x y 1 =
      (((q^x : ℝ) : ℂ) - ((q^y : ℝ) : ℂ)) / (Real.sqrt (1-q) : ℂ) := by
  intro q
  have hq : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he)
  have hp : 1-q ≠ 0 := (sub_pos.mpr hq₁).ne'
  rw [boundaryCoefficient_eq_rsC]
  change rsC q ((q^x : ℝ) : ℂ) (-((q^y : ℝ) : ℂ)) 1 / _ = _
  have hp' : (1 - (q : ℂ)) ≠ 0 := by exact_mod_cast hp
  have hp'' : 1 - Complex.exp (-(eps : ℂ)) ≠ 0 := by
    simpa only [q, Complex.ofReal_exp, Complex.ofReal_neg] using hp'
  simp [rsC, qBinomial, qFactorial, Finset.sum_range_succ, hp'', q]
  ring

private theorem boundaryCoefficient_recurrence (eps x y : ℝ) (he : 0 < eps) (n : ℕ) :
    let q := Real.exp (-eps)
    let a := ((q^x : ℝ) : ℂ)
    let b := -((q^y : ℝ) : ℂ)
    let c := fun k : ℕ => (Real.sqrt (1-q^(k+1)) : ℂ)
    boundaryCoefficient eps x y (n+2) =
      ((a+b) / c (n+1)) * boundaryCoefficient eps x y (n+1) -
      (a*b*c n / c (n+1)) * boundaryCoefficient eps x y n := by
  intro q a b c
  let p := fun k : ℕ => (Real.sqrt (qFactorial q k) : ℂ)
  have hq : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he)
  have hpos (j : ℕ) : 0 < 1-q^(j+1) :=
    sub_pos.mpr (pow_lt_one₀ hq.le hq₁ (Nat.succ_ne_zero _))
  have hp (k : ℕ) : p k ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (qFactorial_pos hq.le hq₁ _)).ne'
  have hc (k : ℕ) : c k ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (hpos _)).ne'
  have hmul (k : ℕ) : p (k+1) = p k * c k := by
    dsimp only [p, c]
    rw [qFactorial_succ, Real.sqrt_mul (qFactorial_pos hq.le hq₁ _).le, Complex.ofReal_mul]
  have hsq : c n ^ 2 = 1-(q : ℂ)^(n+1) := by
    dsimp only [c]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (hpos n).le]
    push_cast
    rfl
  simp only [boundaryCoefficient_eq_rsC]
  change rsC q a b (n+2) / p (n+2) =
    ((a+b) / c (n+1)) * (rsC q a b (n+1) / p (n+1)) -
    (a*b*c n / c (n+1)) * (rsC q a b n / p n)
  rw [rsC_recurrence hq.le hq₁, ← hsq, hmul (n+1), hmul n]
  field_simp [hp n, hc n, hc (n+1)]

private theorem eps_div_qStep_le (eps : ℝ) (he : 0 < eps) (n : ℕ) :
    eps / Real.sqrt (1-Real.exp (-eps)^(n+1)) ≤ eps + (n+1 : ℝ)⁻¹ := by
  let m := (n+1 : ℝ)
  have hm : 0 < m := by dsimp [m]; positivity
  have h := boundary_one_sub_exp_neg_lower (mul_pos he hm)
  have hp : 0 < 1-Real.exp (-(eps*m)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos he hm)))
  rw [← Real.exp_nat_mul, show ((n+1 : ℕ) : ℝ) * -eps = -(eps*m) by
    dsimp [m]; push_cast; ring]
  change eps / Real.sqrt (1-Real.exp (-(eps*m))) ≤ eps + m⁻¹
  have hnon : 0 ≤ eps / Real.sqrt (1-Real.exp (-(eps*m))) := by positivity
  have hnon' : 0 ≤ eps + m⁻¹ := by positivity
  apply le_of_sq_le_sq _ hnon'
  rw [div_pow, Real.sq_sqrt hp.le]
  calc
    _ ≤ eps^2 / (eps*m/(1+eps*m)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h
    _ = eps^2 + eps*m⁻¹ := by field_simp; ring
    _ ≤ _ := by nlinarith [mul_nonneg he.le (inv_nonneg.mpr hm.le), sq_nonneg m⁻¹]

private theorem norm_boundaryRoot_sub_le {eps x y : ℝ} (he : 0 < eps)
    (hx : |eps*x| ≤ 1) (hy : |eps*y| ≤ 1) :
    let q := Real.exp (-eps)
    ‖(((q^x : ℝ) : ℂ) - ((q^y : ℝ) : ℂ))‖ ≤ eps * (2 * (|x|+|y|)) := by
  intro q
  have hx' := Real.abs_exp_sub_one_le (x := -eps*x) (by simpa [neg_mul] using hx)
  have hy' := Real.abs_exp_sub_one_le (x := -eps*y) (by simpa [neg_mul] using hy)
  rw [neg_mul, abs_neg, abs_mul, abs_of_pos he] at hx' hy'
  dsimp only [q]
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Real.rpow_def_of_pos (Real.exp_pos _), Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  have H := abs_sub_le (Real.exp (-eps*x)) 1 (Real.exp (-eps*y))
  rw [abs_sub_comm 1] at H
  simp only [neg_mul] at H ⊢
  linarith

private theorem boundaryCoefficient_growth_step {eps x y : ℝ} (he : 0 < eps)
    (hx : |eps*x| ≤ 1) (hy : |eps*y| ≤ 1) (hxy : |eps*(x+y)| ≤ 1)
    (n : ℕ) :
    let A := 2 * (|x| + |y|) + 2 * |x+y|
    ‖boundaryCoefficient eps x y (n+2)‖ ≤
      (1 + A * (eps + (n+2 : ℝ)⁻¹)) *
        max ‖boundaryCoefficient eps x y (n+1)‖ ‖boundaryCoefficient eps x y n‖ := by
  intro A
  let q := Real.exp (-eps)
  let a := ((q^x : ℝ) : ℂ)
  let b := -((q^y : ℝ) : ℂ)
  let c := fun j : ℕ => (Real.sqrt (1-q^(j+1)) : ℂ)
  let W := boundaryCoefficient eps x y
  let E := max ‖W (n+1)‖ ‖W n‖
  let K := 2*(|x|+|y|)
  have hq : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he)
  have hpos (j : ℕ) : 0 < 1-q^(j+1) :=
    sub_pos.mpr (pow_lt_one₀ hq.le hq₁ (Nat.succ_ne_zero _))
  have hc (j : ℕ) : ‖c j‖ = Real.sqrt (1-q^(j+1)) := by
    simp [c, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hstep : ‖c n‖ ≤ ‖c (n+1)‖ := by
    rw [hc, hc]
    apply Real.sqrt_le_sqrt
    exact sub_le_sub_left (pow_le_pow_of_le_one hq.le hq₁.le (by omega)) 1
  have hd : ‖a+b‖ ≤ eps*K := by
    simpa only [a, b, K, ← sub_eq_add_neg, q] using norm_boundaryRoot_sub_le he hx hy
  have hp : ‖a*b‖ ≤ 1 + 2 * |x+y| * eps := by
    have hh := Real.abs_exp_sub_one_le (x := -eps*(x+y)) (by simpa [neg_mul] using hxy)
    rw [neg_mul, abs_neg, abs_mul, abs_of_pos he] at hh
    dsimp only [a, b]
    rw [mul_neg, norm_neg, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ← Real.rpow_add hq,
      Real.rpow_def_of_pos hq]
    change Real.exp (Real.log (Real.exp (-eps)) * (x+y)) ≤ _
    rw [Real.log_exp, neg_mul]
    linarith [le_abs_self (Real.exp (-(eps*(x+y)))-1)]
  have he' : 0 ≤ E := (norm_nonneg _).trans (le_max_left _ _)
  have hden : 0 < ‖c (n+1)‖ := by rw [hc]; exact Real.sqrt_pos.mpr (hpos _)
  have hA : ‖(a+b) / c (n+1)‖ ≤ K*(eps+(n+2 : ℝ)⁻¹) := by
    rw [norm_div, hc]
    refine (div_le_div_of_nonneg_right hd (Real.sqrt_nonneg _)).trans ?_
    rw [mul_comm eps, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by dsimp [K]; positivity)
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
      eps_div_qStep_le eps he (n+1)
  have hB : ‖a*b*c n / c (n+1)‖ ≤ 1 + 2*|x+y| * eps := by
    rw [norm_div, norm_mul, mul_div_assoc]
    refine (mul_le_of_le_one_right (norm_nonneg _) ((div_le_one hden).mpr hstep)).trans hp
  rw [boundaryCoefficient_recurrence eps x y he]
  change ‖(a+b)/c (n+1) * W (n+1) - a*b*c n/c (n+1) * W n‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  calc
    _ ≤ (K*(eps+(n+2 : ℝ)⁻¹))*E + (1+2*|x+y| * eps)*E := by
      exact add_le_add (mul_le_mul hA (le_max_left _ _) (norm_nonneg _) (by positivity))
        (mul_le_mul hB (le_max_right _ _) (norm_nonneg _) (by positivity))
    _ ≤ _ := by
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ he'
      dsimp [A, K]
      nlinarith [mul_nonneg (abs_nonneg (x+y)) (inv_nonneg.mpr (show 0 ≤ (n+2 : ℝ) by positivity))]

private theorem eventually_boundary_exponent_small (x : ℝ) :
    ∀ᶠ eps in 𝓝[>] (0 : ℝ), |eps*x| ≤ 1 := by
  have hc : Continuous (fun eps : ℝ => |eps*x|) := by fun_prop
  have h := hc.continuousAt (x := (0 : ℝ)) |>.tendsto
  simp only [zero_mul, abs_zero] at h
  exact (h.eventually_le_const zero_lt_one).filter_mono nhdsWithin_le_nhds

/-- A polynomial times an exponential bounds the unnormalized coefficient uniformly up to the wall. -/
theorem boundaryCoefficient_global_growth (x y : ℝ) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N : ℕ, ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ∀ n : ℕ, ‖boundaryCoefficient eps x y n‖ ≤
        C * Real.exp (A*eps*(n : ℝ)) * (n+1 : ℝ)^N := by
  let A := 2 * (|x| + |y|) + 2 * |x+y|
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let C := 2*A + 1
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨N, hN⟩ := exists_nat_ge A
  refine ⟨C, A, hC, hA, N, ?_⟩
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_boundary_exponent_small x, eventually_boundary_exponent_small y,
    eventually_boundary_exponent_small (x+y)] with eps he hsmall hx hy hxy
  change 0 < eps at he
  change eps < 1 at hsmall
  let B := fun n : ℕ => C * Real.exp (A*eps*(n : ℝ)) * (n+1 : ℝ)^N
  have hB (n : ℕ) : 0 < B n := by dsimp [B]; positivity
  have mono : Monotone B := by
    intro n m hnm
    dsimp only [B]
    gcongr
  have hStep (n : ℕ) :
      (1 + A*(eps+(n+2 : ℝ)⁻¹))*B (n+1) ≤ B (n+2) := by
    have h1 : 1+A*eps ≤ Real.exp (A*eps) := by
      simpa only [add_comm (1 : ℝ)] using Real.add_one_le_exp (A*eps)
    have hi : 0 ≤ (n+2 : ℝ)⁻¹ := by positivity
    have h2 := one_add_mul_le_pow (a := (n+2 : ℝ)⁻¹)
      ((by norm_num : (-2 : ℝ) ≤ 0).trans hi) N
    have h2' : 1 + A*(n+2 : ℝ)⁻¹ ≤ (1+(n+2 : ℝ)⁻¹)^N :=
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hN hi)).trans h2
    have hprod : 1 + A*(eps+(n+2 : ℝ)⁻¹) ≤
        Real.exp (A*eps) * (1+(n+2 : ℝ)⁻¹)^N := by
      refine (show 1 + A*(eps+(n+2 : ℝ)⁻¹) ≤ (1+A*eps)*(1+A*(n+2 : ℝ)⁻¹) by
        nlinarith [mul_nonneg (mul_nonneg hA he.le) (mul_nonneg hA hi)]).trans ?_
      exact mul_le_mul h1 h2' (by positivity) (Real.exp_pos _).le
    refine (mul_le_mul_of_nonneg_right hprod (hB _).le).trans_eq ?_
    dsimp only [B]
    simp only [Nat.cast_add, Nat.cast_one]
    have hpow : (1+(n+2 : ℝ)⁻¹)^N * ((n : ℝ)+1+1)^N = ((n : ℝ)+2+1)^N := by
      rw [← mul_pow]
      congr 1
      have hn : (n+2 : ℝ) ≠ 0 := by positivity
      rw [show (n : ℝ)+1+1 = (n : ℝ)+2 by ring]
      field_simp
    have hexp : Real.exp (A*eps) * Real.exp (A*eps*((n : ℝ)+1)) =
        Real.exp (A*eps*((n : ℝ)+2)) := by rw [← Real.exp_add]; congr 1; ring
    linear_combination
      (Real.exp (A*eps) * Real.exp (A*eps*((n : ℝ)+1))*C) * hpow +
      (C * ((n : ℝ)+2+1)^N) * hexp
  apply Nat.twoStepInduction
  · rw [boundaryCoefficient_zero, norm_one]
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one, zero_add, one_pow]
    dsimp [C]
    linarith
  · rw [boundaryCoefficient_one eps x y he]
    let q := Real.exp (-eps)
    change ‖((((q^x : ℝ) : ℂ) - ((q^y : ℝ) : ℂ)) / (Real.sqrt (1-q) : ℂ))‖ ≤ B 1
    have hR := norm_boundaryRoot_sub_le he hx hy
    have hQ := eps_div_qStep_le eps he 0
    simp only [Nat.cast_zero, zero_add, inv_one, pow_one] at hQ
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hcmp : 2*(|x|+|y|) ≤ A := le_add_of_nonneg_right (by positivity)
    calc
      _ ≤ eps * (2*(|x|+|y|)) / Real.sqrt (1-Real.exp (-eps)) :=
        div_le_div_of_nonneg_right hR (Real.sqrt_nonneg _)
      _ ≤ 2*A := by
        rw [mul_comm eps, mul_div_assoc]
        have hc := mul_le_mul hcmp hQ (by positivity : 0 ≤ eps / Real.sqrt (1-Real.exp (-eps))) hA
        have hh : A*(eps+1) ≤ 2*A := by nlinarith
        exact hc.trans hh
      _ ≤ B 0 := by simp [B, C]
      _ ≤ B 1 := mono (Nat.zero_le _)
  · intro n hn hn₁
    have hmax : max ‖boundaryCoefficient eps x y (n+1)‖ ‖boundaryCoefficient eps x y n‖ ≤ B (n+1) :=
      max_le hn₁ (hn.trans (mono (Nat.le_succ _)))
    refine (boundaryCoefficient_growth_step he hx hy hxy n).trans ?_
    exact (mul_le_mul_of_nonneg_left hmax (by positivity)).trans (hStep n)

private theorem softEdge_scaled_le {eps : ℝ} (he : 0 < eps) (n : ℕ) :
    eps*(n : ℝ) ≤ |(softEdgePoint eps (n, 0)).1| + 2 * Real.log eps⁻¹ := by
  have hl := mul_le_mul_of_nonneg_left (Int.floor_le (2*eps⁻¹*Real.log eps⁻¹)) he.le
  change eps * (softEdge eps : ℝ) ≤ eps * (2*eps⁻¹*Real.log eps⁻¹) at hl
  have h : eps * (2*eps⁻¹*Real.log eps⁻¹) = 2*Real.log eps⁻¹ := by field_simp
  rw [h] at hl
  have hh := le_abs_self ((softEdgePoint eps (n, 0)).1)
  dsimp only [softEdgePoint] at hh ⊢
  rw [mul_sub] at hh ⊢
  linarith

private theorem edgeExponent_mesh_le {eps : ℝ} (he : 0 < eps) {A : ℝ} (hA : 0 ≤ A) (n : ℕ) :
    Real.exp (A*eps*(n : ℝ)) ≤
      eps ^ (-(2*A)) * Real.exp (A * |(softEdgePoint eps (n, 0)).1|) := by
  have h := mul_le_mul_of_nonneg_left (softEdge_scaled_le he n) hA
  rw [Real.rpow_def_of_pos he, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [Real.log_inv] at h
  linarith

private theorem edgeIndex_mesh_le {eps : ℝ} (he : 0 < eps) (he₁ : eps ≤ 1) (n : ℕ) :
    (n+1 : ℝ) ≤ 3 * eps⁻¹^2 * Real.exp |(softEdgePoint eps (n, 0)).1| := by
  let t := |(softEdgePoint eps (n, 0)).1|
  have ht : 0 ≤ t := abs_nonneg _
  have h := softEdge_scaled_le he n
  have hs := (Real.log_le_sub_one_of_pos (inv_pos.mpr he)).trans (sub_le_self _ zero_le_one)
  have hi : 1 ≤ eps⁻¹ := (one_le_inv₀ he).mpr he₁
  have h' : eps*(n+1 : ℝ) ≤ eps⁻¹*(t+3) := by
    have hd := mul_le_mul_of_nonneg_right hi ht
    dsimp only [t] at hd ⊢
    linarith
  calc
    (n+1 : ℝ) = (eps*(n+1 : ℝ))*eps⁻¹ := by field_simp
    _ ≤ (eps⁻¹*(t+3))*eps⁻¹ := mul_le_mul_of_nonneg_right h' (inv_nonneg.mpr he.le)
    _ ≤ (eps⁻¹*(3*Real.exp t))*eps⁻¹ := by
      gcongr
      nlinarith [Real.add_one_le_exp t]
    _ = _ := by ring

/-- The normalized coefficients have a global polynomial mesh envelope with an exponential
spatial weight. -/
theorem normalized_boundaryCoefficient_global_growth (x y : ℝ) :
    ∃ C K D : ℝ, 0 < C ∧ 0 ≤ K ∧ 0 ≤ D ∧ ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ∀ n : ℕ, ‖boundaryCoefficient eps x y n / boundaryOmega eps x y‖ ≤
        C * eps^(-K) * Real.exp (D * |(softEdgePoint eps (n, 0)).1|) := by
  obtain ⟨C, A, hC, hA, N, hB⟩ := boundaryCoefficient_global_growth x y
  obtain ⟨D, hD, hΩ⟩ := norm_boundaryOmega_inv_growth x y
  refine ⟨C*3^N*D, 2*A+2*N+(2 * |x|+1), A+N, by positivity, by positivity, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0), hB,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with eps he hB h₁ n
  change 0 < eps at he
  change eps < 1 at h₁
  let t := |(softEdgePoint eps (n, 0)).1|
  rw [div_eq_mul_inv, norm_mul]
  calc
    _ ≤ C * Real.exp (A*eps*(n : ℝ)) * (n+1 : ℝ)^N *
        (D * eps^(-(2 * |x|+1))) :=
      mul_le_mul (hB n) (hΩ eps he h₁.le) (norm_nonneg _) (by positivity)
    _ ≤ C * (eps^(-(2*A)) * Real.exp (A*t)) *
        (3 * eps⁻¹^2 * Real.exp t)^N * (D * eps^(-(2 * |x|+1))) := by
      gcongr
      · exact edgeExponent_mesh_le he hA n
      · exact edgeIndex_mesh_le he h₁.le n
    _ = _ := by
      have hh : (eps⁻¹^2)^N = eps ^ (-(2*N : ℝ)) := by
        rw [← pow_mul, ← Real.rpow_natCast, Real.inv_rpow he.le, ← Real.rpow_neg he.le]
        push_cast
        ring
      rw [mul_pow, mul_pow, hh, ← Real.exp_nat_mul]
      have heq : Real.exp ((A + (N : ℝ))*t) = Real.exp (A*t)*Real.exp ((N : ℝ)*t) := by
        rw [add_mul, Real.exp_add]
      rw [heq]
      rw [show -(2*A+2*(N : ℝ)+(2 * |x|+1)) =
        -(2*A) + -(2*(N : ℝ)) + -(2 * |x|+1) by ring,
        Real.rpow_add he, Real.rpow_add he]
      ring

end KPZJT
