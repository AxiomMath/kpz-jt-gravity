module

public import KPZJT.Defs.FiniteScaling
public import KPZJT.Defs.FiniteContour

@[expose] public section

open scoped BigOperators
namespace KPZJT

/-- Manuscript eq:intro-roots, L449–465. Physical roots give physical rates,
including either possible vanishing reverse rate. -/
theorem rootRates_physical {q : ℝ} {R : BoundaryRoots} (h : physicalRoots q R) :
    physicalRates q (rootRates q R) := by
  rcases h with ⟨hq, hq1, hA, hC, hB, hB0, hD, hD0⟩
  have ha : 0 < (1 - q) / ((1 + R.C) * (1 + R.D)) :=
    div_pos (by linarith) (mul_pos (by linarith) (by linarith))
  have hb : 0 < (1 - q) / ((1 + R.A) * (1 + R.B)) :=
    div_pos (by linarith) (mul_pos (by linarith) (by linarith))
  have hg : 0 ≤ -R.C * R.D := by
    rw [neg_mul, ← mul_neg]
    exact mul_nonneg hC (neg_nonneg.mpr hD0)
  have hd : 0 ≤ -R.A * R.B := by
    rw [neg_mul, ← mul_neg]
    exact mul_nonneg hA (neg_nonneg.mpr hB0)
  exact ⟨hq, hq1, ha, hb, mul_nonneg hg ha.le, mul_nonneg hd hb.le⟩

/-- Manuscript S-w-lem:param, L10906–10915. The quadratic roots have the correct
ranges and Viète data, with no strict positivity required of the reverse rate. -/
private theorem rateRoot_data {q x y : ℝ} (hq : q < 1) (hx : 0 < x) (hy : 0 ≤ y) :
    0 ≤ rateRoot q x y true ∧ -1 < rateRoot q x y false ∧
      rateRoot q x y false ≤ 0 ∧
      rateRoot q x y true + rateRoot q x y false = (1 - q - x + y) / x ∧
      rateRoot q x y true * rateRoot q x y false = -y / x := by
  let b := 1 - q - x + y
  let t := Real.sqrt (b ^ 2 + 4 * x * y)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = b ^ 2 + 4 * x * y := Real.sq_sqrt (by positivity)
  have htpos : b ≤ t := by
    by_contra! h
    nlinarith [mul_nonneg hx.le hy, mul_pos (sub_pos.mpr h) (show 0 < b + t by linarith)]
  have htneg : -b ≤ t := by
    by_contra! h
    nlinarith [mul_nonneg hx.le hy, mul_pos (sub_pos.mpr h) (show 0 < -b + t by linarith)]
  have hb : 0 < b + 2 * x := by dsimp [b]; linarith
  have htop : t < b + 2 * x := by
    by_contra! h
    have hm := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ t + (b + 2 * x) by linarith)
    have hd : b + x - y = 1 - q := by dsimp [b]; ring
    nlinarith [mul_pos hx (show 0 < 1 - q by linarith), congrArg (x * ·) hd]
  change 0 ≤ (b + 1 * t) / (2 * x) ∧ -1 < (b + -1 * t) / (2 * x) ∧
    (b + -1 * t) / (2 * x) ≤ 0 ∧
    (b + 1 * t) / (2 * x) + (b + -1 * t) / (2 * x) = b / x ∧
    (b + 1 * t) / (2 * x) * ((b + -1 * t) / (2 * x)) = -y / x
  have hden : 0 < 2 * x := by positivity
  refine ⟨div_nonneg (by linarith) hden.le, (lt_div_iff₀ hden).2 (by linarith),
    div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le, ?_, ?_⟩
  · field_simp
    ring
  · rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hden.ne' hden.ne') hx.ne']
    nlinarith [congrArg (x * ·) ht2]

/-- Manuscript S-w-lem:param, L10906–10915. The rate formula recovers each
physical boundary pair from its two quadratic roots. -/
private theorem rateRoot_recover {q x y : ℝ} (hq : q < 1) (hx : 0 < x) (hy : 0 ≤ y) :
    let c := rateRoot q x y true
    let d := rateRoot q x y false
    (1 - q) / ((1 + c) * (1 + d)) = x ∧ -c * d * x = y := by
  rcases rateRoot_data hq hx hy with ⟨hc, hd, _, hs, hp⟩
  dsimp only
  have hden : 0 < (1 + rateRoot q x y true) * (1 + rateRoot q x y false) :=
    mul_pos (by linarith) (by linarith)
  have hs' := (eq_div_iff hx.ne').mp hs
  have hp' := (eq_div_iff hx.ne').mp hp
  constructor
  · apply (div_eq_iff hden.ne').2
    linarith [show x * ((1 + rateRoot q x y true) * (1 + rateRoot q x y false)) =
      x + (rateRoot q x y true + rateRoot q x y false) * x +
        (rateRoot q x y true * rateRoot q x y false) * x by ring]
  · linarith [show -rateRoot q x y true * rateRoot q x y false * x =
      -(rateRoot q x y true * rateRoot q x y false * x) by ring]

/-- Manuscript S-w-lem:param, L10906–10915. Physical rates yield physical roots
and the complete closed-range rates-to-roots-to-rates round trip. -/
theorem ratesRoots_roundTrip {q : ℝ} {R : BoundaryRates ℝ} (h : physicalRates q R) :
    physicalRoots q (ratesRoots q R) ∧ rootRates q (ratesRoots q R) = R := by
  rcases h with ⟨hq, hq1, hα, hβ, hγ, hδ⟩
  rcases rateRoot_data hq1 hα hγ with ⟨hC, hD, hD0, _, _⟩
  rcases rateRoot_data hq1 hβ hδ with ⟨hA, hB, hB0, _, _⟩
  rcases rateRoot_recover hq1 hα hγ with ⟨ha, hg⟩
  rcases rateRoot_recover hq1 hβ hδ with ⟨hb, hd⟩
  refine ⟨⟨hq, hq1, hA, hC, hB, hB0, hD, hD0⟩, ?_⟩
  cases R
  simp only [rootRates, ratesRoots, ha, hb, hg, hd]

/-- Manuscript S-w-lem:param, L10906–10915.
Conversely, the quadratic discriminant of a physical pair is its squared root gap. -/
private theorem physicalPair_recover {q c d : ℝ} (hq : q < 1) (hc : 0 ≤ c)
    (hd : -1 < d) (hd0 : d ≤ 0) :
    let x := (1 - q) / ((1 + c) * (1 + d))
    let y := -c * d * x
    rateRoot q x y true = c ∧ rateRoot q x y false = d := by
  let den := (1 + c) * (1 + d)
  let x := (1 - q) / den
  let y := -c * d * x
  have hden : 0 < den := mul_pos (by linarith) (by linarith)
  have hx : 0 < x := div_pos (by linarith) hden
  have hxden : x * den = 1 - q := div_mul_cancel₀ _ hden.ne'
  have hb : 1 - q - x + y = x * (c + d) := by
    dsimp [y]
    calc
      1 - q - x + -c * d * x = x * den - x + -c * d * x := by rw [hxden]
      _ = x * (c + d) := by dsimp [den]; ring
  have hs : Real.sqrt ((1 - q - x + y) ^ 2 + 4 * x * y) = x * (c - d) := by
    rw [hb, show (x * (c + d)) ^ 2 + 4 * x * y = (x * (c - d)) ^ 2 by
      dsimp [y]; ring, Real.sqrt_sq (mul_nonneg hx.le (by linarith))]
  change rateRoot q x y true = c ∧ rateRoot q x y false = d
  unfold rateRoot
  dsimp only
  rw [hs, hb]
  have hn : 2 * x ≠ 0 := by positivity
  constructor <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;>
    apply (div_eq_iff hn).2 <;> ring

/-- Manuscript eq:intro-roots and S-w-lem:param, L449–465 and L10906–10915. -/
theorem rootsRates_roundTrip {q : ℝ} {R : BoundaryRoots} (h : physicalRoots q R) :
    ratesRoots q (rootRates q R) = R := by
  rcases h with ⟨_, hq, hA, hC, hB, hB0, hD, hD0⟩
  rcases physicalPair_recover hq hA hB hB0 with ⟨hA', hB'⟩
  rcases physicalPair_recover hq hC hD hD0 with ⟨hC', hD'⟩
  cases R
  simp only [ratesRoots, rootRates, hA', hB', hC', hD']

/-- Manuscript sec:qcontour, L3242–3247. TASEP has the one-factor infinite product. -/
theorem qPochhammer_tasep (a : ℂ) : qPochhammer 0 a = 1 - a := by
  unfold qPochhammer
  rw [tprod_eq_prod (s := {0})]
  · simp
  · intro n hn
    simp only [Finset.mem_singleton] at hn
    simp [zero_pow hn]

/-- Manuscript thm:main-qcontour, L753–763, and eq:intro-roots, L449–465.
All four roots can vanish simultaneously at q = 0, including the single-block case. -/
theorem qContourDomain_oneBlock :
    ∃ R : BoundaryRoots, physicalRoots 0 R ∧ awRegularRoots 0 R ∧
      awRegularTilts (d := 0) 0 R (fun _ => 1) ∧
      rootRates 0 R = ⟨1, 1, 0, 0⟩ := by
  refine ⟨⟨0, 0, 0, 0⟩, ?_⟩
  norm_num [physicalRoots, awRegularRoots, awRegularTilts, qCollision, rootRates]

/-- Manuscript thm:main-qcontour, L753–763. The single-block collision-free
domain is nonempty at every physical value of q. -/
theorem qContourDomain_oneBlock_allQ (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) :
    ∃ R : BoundaryRoots, physicalRoots q R ∧ awRegularRoots q R ∧
      awRegularTilts (d := 0) q R (fun _ => 1) := by
  have h0 : (0 : ℂ) ∉ qCollision q := by
    by_cases h : q = 0
    · simp [qCollision, h]
    · simp only [qCollision, h, ite_false]
      rintro ⟨j, hj⟩
      have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast h
      exact (inv_ne_zero (pow_ne_zero j hqC)) hj
  refine ⟨⟨0, 0, 0, 0⟩, ?_, ?_, ?_⟩
  · norm_num [physicalRoots, hq, hq1]
  · norm_num [awRegularRoots, h0]
  · norm_num [awRegularTilts, h0]

/-- Manuscript eq:intro-roots, L449–465, and S-w-eq:ABCD, L10898–10904.
At q = 0, a vanishing reverse rate permits a zero positive or zero negative root. -/
theorem ratesRoots_tasep_endpoints :
    ratesRoots 0 ⟨2, (1 / 2 : ℝ), 0, 0⟩ = ⟨1, 0, 0, -(1 / 2 : ℝ)⟩ := by
  have h : physicalRoots 0 (⟨1, 0, 0, -(1 / 2 : ℝ)⟩ : BoundaryRoots) := by
    norm_num [physicalRoots]
  have hr : rootRates 0 ⟨1, 0, 0, -(1 / 2 : ℝ)⟩ = ⟨2, (1 / 2 : ℝ), 0, 0⟩ := by
    norm_num [rootRates]
  rw [← hr, rootsRates_roundTrip h]

/-- Manuscript eq:asep-generator, L2694–2701. For one empty site, both injections add. -/
theorem asepGenerator_single_injection (q : ℂ) (R : BoundaryRates ℂ) :
    asepGenerator (N := 1) q R (fun _ => false) (fun _ => true) = R.α + R.δ := by
  have hup : Function.update (fun _ : Fin 1 => false) 0 true = (fun _ => true) := by
    ext i
    fin_cases i
    simp
  have hne : (fun _ : Fin 1 => true) ≠ (fun _ : Fin 1 => false) := by
    intro h
    exact Bool.noConfusion (congrFun h 0)
  simp [asepGenerator, hup, hne]

/-- Manuscript eq:asep-generator, L2694–2701. For one filled site, both removals add. -/
theorem asepGenerator_single_removal (q : ℂ) (R : BoundaryRates ℂ) :
    asepGenerator (N := 1) q R (fun _ => true) (fun _ => false) = R.γ + R.β := by
  have hup : Function.update (fun _ : Fin 1 => true) 0 false = (fun _ => false) := by
    ext i
    fin_cases i
    simp
  have hne : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := by
    intro h
    exact Bool.noConfusion (congrFun h 0)
  simp [asepGenerator, hup, hne]

/-- Manuscript eq:finite-transfer, L2812–2818. A single site forms a nonempty block. -/
theorem finitePartition_single_nonempty : Nonempty (FinitePartition 1 1) := by
  refine ⟨⟨![0, 1], rfl, rfl, ?_⟩⟩
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

/-- Manuscript eq:intro-scaling and eq:root-scaling, L477–481 and L2872–2875. -/
theorem epsilonN_scaling {L : ℝ} {N : ℕ} (hL : 0 ≤ L) (hN : 0 < N) :
    (N : ℝ) * epsilonN L N ^ 2 = 4 * L := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [epsilonN, mul_pow, Real.sq_sqrt (div_nonneg hL hn.le)]
  field_simp
  ring

/-- Manuscript eq:root-scaling, L2871–2877. The scaled family uses physical roots for
every positive mesh size, every real endpoint pair and positive auxiliary exponents. -/
theorem scaledRoots_physical {L : ℝ} {N : ℕ} {u v r s : ℝ}
    (hL : 0 < L) (hN : 0 < N) (hr : 0 < r) (hs : 0 < s) :
    physicalRoots (qN L N) (scaledRoots L N u v r s) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have he : 0 < epsilonN L N := by
    unfold epsilonN
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos hL hn))
  have hq : 0 < qN L N := Real.exp_pos _
  have hq1 : qN L N < 1 := (Real.exp_lt_one_iff).2 (neg_neg_of_pos he)
  refine ⟨hq.le, hq1, (Real.rpow_pos_of_pos hq v).le, (Real.rpow_pos_of_pos hq u).le,
    ?_, neg_nonpos.mpr (Real.rpow_pos_of_pos hq s).le, ?_,
    neg_nonpos.mpr (Real.rpow_pos_of_pos hq r).le⟩
  · exact neg_lt_neg (Real.rpow_lt_one hq.le hq1 hs)
  · exact neg_lt_neg (Real.rpow_lt_one hq.le hq1 hr)

/-- Manuscript eq:tilt-kernel, L2792–2797. The two free-coordinate steps at
q = 0 carry opposite complex height tilts. -/
theorem liftedTilt_tasep_free_steps (s : ℂ) (n : ℕ) (χ : ℤ) :
    liftedTilt 0 s (n, χ) (n, χ + 1) = Complex.exp (-s) ∧
      liftedTilt 0 s (n, χ + 1) (n, χ) = Complex.exp s := by
  have h : χ + 1 ≠ χ := by omega
  have h₂ : χ + 1 + 1 ≠ χ := by omega
  simp [liftedTilt, liftedTMinus, liftedTPlus, oscillatorScale, h, h.symm, h₂]

/-- Manuscript S-w-lem:qgamma, L11005–11008 and L11019–11020. The integer
imaginary translates of a zero of `1 - q^(s+j)` preserve that factor. -/
theorem positiveComplexPow_log_replica {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (z : ℂ) (k : ℤ) :
    positiveComplexPow q (z + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) /
      (-(Real.log q : ℂ))) = positiveComplexPow q z := by
  have hlog : (Real.log q : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_neg hq hq1).ne
  have hshift :
      (Real.log q : ℂ) * ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) /
        (-(Real.log q : ℂ))) = ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    field_simp
  rw [positiveComplexPow, positiveComplexPow, mul_add, hshift, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Manuscript eq:asep-limit-transform, L2943–2952.
The floor prescription includes both endpoints without a rounding adjustment. -/
theorem meshIndex_endpoints {L : ℝ} {d : ℕ} (p : Partition L d) (hL : 0 < L) (N : ℕ) :
    meshIndex p N 0 = 0 ∧ meshIndex p N (Fin.last d) = N := by
  constructor
  · simp [meshIndex, p.left]
  · rw [meshIndex, p.right, mul_div_cancel_right₀ _ hL.ne', Nat.floor_natCast]

/-- Manuscript eq:intro-scaling, L477–488. The interpolation preserves anchoring. -/
theorem interpolatedHeight_anchored {L : ℝ} {N : ℕ} (τ : Configuration N) :
    interpolatedHeight L τ 0 = 0 := by
  simp [interpolatedHeight]

end KPZJT
