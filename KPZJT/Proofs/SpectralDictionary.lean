module

public import KPZJT.Claims.SpectralDictionary

public section

open Set Filter
open scoped Topology

namespace KPZJT

theorem dictionaryNegativeLines_eventually_disjoint (K : Set ℂ) (hK : IsCompact K) :
    ∀ᶠ eps in 𝓝[>] (0 : ℝ), Disjoint K (dictionaryNegativeLines eps) := by
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  have hc : 0 < 2 * Real.pi / (max M 0 + 1) :=
    div_pos (mul_pos two_pos Real.pi_pos) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hc] with eps heps
  refine Set.disjoint_left.2 fun w hw ⟨k, hk⟩ => ?_
  have hodd : (1 : ℝ) ≤ |2 * (k : ℝ) + 1| := by
    exact_mod_cast Int.one_le_abs (z := 2 * k + 1) (by omega)
  have hbound : M < 2 * Real.pi / eps := by
    have h1 := (lt_div_iff₀ (show 0 < max M 0 + 1 by positivity)).1 heps.2
    apply (lt_div_iff₀ heps.1).2
    have hM' : M ≤ max M 0 + 1 := by linarith [le_max_left M 0]
    rw [mul_comm M eps]
    exact (mul_le_mul_of_nonneg_left hM' heps.1.le).trans_lt h1
  have hlarge : 2 * Real.pi / eps ≤ |w.im| := by
    have hs := (div_pos (mul_pos two_pos Real.pi_pos) heps.1).le
    rw [hk, abs_mul, abs_of_nonneg hs]
    exact le_mul_of_one_le_right hs hodd
  exact not_lt_of_ge (hlarge.trans ((Complex.abs_im_le_norm w).trans (hM w hw))) hbound

private theorem dictionaryExp_add (eps : ℝ) (z w : ℂ) :
    dictionaryExp eps (z + w) = dictionaryExp eps z * dictionaryExp eps w := by
  unfold dictionaryExp
  rw [← Complex.exp_add]
  congr 1
  ring

private theorem dictionaryExp_ne_zero (eps : ℝ) (w : ℂ) :
    dictionaryExp eps w ≠ 0 := Complex.exp_ne_zero _

private theorem dictionaryExp_sub (eps : ℝ) (z w : ℂ) :
    dictionaryExp eps (z - w) = dictionaryExp eps z / dictionaryExp eps w := by
  unfold dictionaryExp
  rw [← Complex.exp_sub]
  congr 1
  ring

private theorem dictionaryQ_rpow (eps x : ℝ) :
    ((dictionaryQ eps ^ x : ℝ) : ℂ) = dictionaryExp eps (-2 * (x : ℂ)) := by
  unfold dictionaryQ dictionaryExp
  rw [← Real.exp_mul, Complex.ofReal_exp]
  push_cast
  congr 1
  ring

private theorem dictionaryExp_eq_iff {eps : ℝ} (he : 0 < eps) (z w : ℂ) :
    dictionaryExp eps z = dictionaryExp eps w ↔
      ∃ k : ℤ, z = w + ((4 * Real.pi / eps : ℝ) : ℂ) * Complex.I * (k : ℂ) := by
  rw [dictionaryExp, dictionaryExp, Complex.exp_eq_exp_iff_exists_int]
  have hc : (eps : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
  have hp : (eps : ℂ) * ((4 * Real.pi / eps : ℝ) : ℂ) / 2 = 2 * (Real.pi : ℂ) := by
    push_cast
    field_simp
    ring
  apply exists_congr
  intro k
  have hterm : (eps : ℂ) * (w + ((4 * Real.pi / eps : ℝ) : ℂ) * Complex.I * (k : ℂ)) / 2 =
      (eps : ℂ) * w / 2 + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [← hp]
    ring
  rw [← hterm, div_left_inj₀ (two_ne_zero : (2 : ℂ) ≠ 0), mul_right_inj' hc]

private theorem dictionaryExp_preimage_range {eps : ℝ} (he : 0 < eps)
    (f : ℕ → ℂ) :
    dictionaryExp eps ⁻¹' range (dictionaryExp eps ∘ f) =
      imaginaryPeriodize (4 * Real.pi / eps) (range f) := by
  ext w
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨k, hk⟩ := (dictionaryExp_eq_iff he w (f j)).1 hj.symm
    exact ⟨f j, ⟨j, rfl⟩, k, hk⟩
  · rintro ⟨_, ⟨j, rfl⟩, k, hk⟩
    exact ⟨j, ((dictionaryExp_eq_iff he w (f j)).2 ⟨k, hk⟩).symm⟩

private theorem dictionaryQ_pow (eps : ℝ) (n : ℕ) :
    (dictionaryQ eps : ℂ) ^ n = dictionaryExp eps (-2 * (n : ℂ)) := by
  rw [← Complex.ofReal_pow, ← Real.rpow_natCast, dictionaryQ_rpow]
  simp

private theorem dictionaryExp_neg (eps : ℝ) (z : ℂ) :
    dictionaryExp eps (-z) = (dictionaryExp eps z)⁻¹ := by
  simpa [dictionaryExp] using dictionaryExp_sub eps 0 z

private theorem dictionary_poleString (eps : ℝ) (a : ℂ) :
    qPoleString (dictionaryQ eps) (dictionaryExp eps a) =
      range (dictionaryExp eps ∘ fun n : ℕ => a - 2 * (n : ℂ)) := by
  have hq : dictionaryQ eps ≠ 0 := (Real.exp_pos (-eps)).ne'
  rw [qPoleString, ite_eq_right_iff.mpr fun h => (hq h).elim]
  congr 1
  funext n
  rw [Function.comp_apply, dictionaryQ_pow, ← dictionaryExp_add, sub_eq_add_neg, neg_mul]

private theorem dictionary_preimage_inverted_range {eps : ℝ} (he : 0 < eps)
    (f : ℕ → ℂ) :
    dictionaryExp eps ⁻¹' (Inv.inv '' (range (dictionaryExp eps ∘ f) \ {0})) =
      imaginaryPeriodize (4 * Real.pi / eps) (range fun j => -f j) := by
  have hset : (Inv.inv '' (range (dictionaryExp eps ∘ f) \ {0})) =
      range (dictionaryExp eps ∘ fun j => -f j) := by
    ext w
    constructor
    · rintro ⟨_, ⟨⟨j, rfl⟩, _⟩, rfl⟩
      exact ⟨j, dictionaryExp_neg eps _⟩
    · rintro ⟨j, rfl⟩
      refine ⟨dictionaryExp eps (f j), ⟨⟨j, rfl⟩, ?_⟩, (dictionaryExp_neg eps _).symm⟩
      exact dictionaryExp_ne_zero eps _
  rw [hset, dictionaryExp_preimage_range he]

theorem dictionaryStringCorrespondence_of_pos {eps : ℝ} (he : 0 < eps) (a : ℂ) :
    dictionaryStringCorrespondence eps a := by
  unfold dictionaryStringCorrespondence
  dsimp only
  constructor
  · rw [dictionary_poleString, leftBarnesString, dictionaryExp_preimage_range he]
  · rw [qReciprocalString, dictionary_poleString, dictionary_preimage_inverted_range he,
      rightBarnesString]
    congr 2
    funext n
    ring

private theorem dictionaryExp_halfPeriod {eps : ℝ} (he : 0 < eps) :
    dictionaryExp eps (((2 * Real.pi / eps : ℝ) : ℂ) * Complex.I) = -1 := by
  rw [dictionaryExp, ← Complex.exp_pi_mul_I]
  congr 1
  have hec : (eps : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
  push_cast
  field_simp

theorem dictionaryNegativeStringCorrespondence_of_pos {eps : ℝ} (he : 0 < eps) (a : ℝ) :
    dictionaryNegativeStringCorrespondence eps a := by
  unfold dictionaryNegativeStringCorrespondence
  dsimp only
  let S : ℂ := ((2 * Real.pi / eps : ℝ) : ℂ) * Complex.I
  have hS : dictionaryExp eps ((a : ℂ) + S) = -dictionaryExp eps a := by
    rw [dictionaryExp_add, dictionaryExp_halfPeriod he]
    ring
  rw [← hS]
  constructor
  · rw [dictionary_poleString, dictionaryExp_preimage_range he, leftBarnesString]
  · rw [qReciprocalString, dictionary_poleString, dictionary_preimage_inverted_range he, rightBarnesString]
    ext w
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, k, hk⟩
      refine ⟨_, ⟨j, rfl⟩, k - 1, ?_⟩
      rw [hk]
      dsimp only [S]
      push_cast
      ring
    · rintro ⟨_, ⟨j, rfl⟩, k, hk⟩
      refine ⟨_, ⟨j, rfl⟩, k + 1, ?_⟩
      rw [hk]
      dsimp only [S]
      push_cast
      ring

private theorem dictionaryExp_preimage_signed_range {eps : ℝ} (he : 0 < eps)
    (f : ℕ → ℂ) :
    dictionaryExp eps ⁻¹' (range (dictionaryExp eps ∘ f) ∪ Neg.neg '' range (dictionaryExp eps ∘ f)) =
      imaginaryPeriodize (2 * Real.pi / eps) (range f) := by
  let S : ℂ := ((2 * Real.pi / eps : ℝ) : ℂ) * Complex.I
  let P : ℂ := ((4 * Real.pi / eps : ℝ) : ℂ) * Complex.I
  have hPS : P = 2 * S := by
    dsimp [P, S]
    push_cast
    ring
  have hshift (w : ℂ) : dictionaryExp eps (w + S) = -dictionaryExp eps w := by
    rw [dictionaryExp_add, dictionaryExp_halfPeriod he]
    ring
  ext w
  change dictionaryExp eps w ∈ range (dictionaryExp eps ∘ f) ∪
    Neg.neg '' range (dictionaryExp eps ∘ f) ↔ _
  constructor
  · rintro (⟨j, hj⟩ | ⟨_, ⟨j, rfl⟩, hj⟩)
    · obtain ⟨k, hk⟩ := (dictionaryExp_eq_iff he w (f j)).1 hj.symm
      change w = f j + P * (k : ℂ) at hk
      refine ⟨f j, ⟨j, rfl⟩, 2*k, ?_⟩
      change w = f j + S * ((2*k : ℤ) : ℂ)
      rw [hk, hPS]
      push_cast
      ring
    · change -dictionaryExp eps (f j) = dictionaryExp eps w at hj
      rw [← hshift] at hj
      obtain ⟨k, hk⟩ := (dictionaryExp_eq_iff he w (f j + S)).1 hj.symm
      change w = f j + S + P * (k : ℂ) at hk
      refine ⟨f j, ⟨j, rfl⟩, 2*k+1, ?_⟩
      change w = f j + S * ((2*k+1 : ℤ) : ℂ)
      rw [hk, hPS]
      push_cast
      ring
  · rintro ⟨_, ⟨j, rfl⟩, k, hk⟩
    change w = f j + S * (k : ℂ) at hk
    have hparity : (∃ m : ℤ, k = 2*m) ∨ (∃ m : ℤ, k = 2*m+1) := by
      by_cases h : k % 2 = 0
      · exact Or.inl ⟨k/2, by omega⟩
      · exact Or.inr ⟨k/2, by omega⟩
    rcases hparity with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine Or.inl ⟨j, ((dictionaryExp_eq_iff he w (f j)).2 ⟨m, ?_⟩).symm⟩
      change w = f j + P * (m : ℂ)
      rw [hk, hPS]
      push_cast
      ring
    · refine Or.inr ⟨dictionaryExp eps (f j), ⟨j, rfl⟩, ?_⟩
      rw [← hshift]
      refine ((dictionaryExp_eq_iff he w (f j + S)).2 ⟨m, ?_⟩).symm
      change w = (f j + S) + P * (m : ℂ)
      rw [hk, hPS]
      push_cast
      ring

private theorem dictionary_sqrtQ_pow (eps : ℝ) (j : ℕ) :
    (Real.sqrt (dictionaryQ eps) : ℂ)^j = dictionaryExp eps (-(j : ℂ)) := by
  rw [Real.sqrt_eq_rpow, dictionaryQ_rpow]
  unfold dictionaryExp
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem imaginaryPeriodize_union (p : ℝ) (A B : Set ℂ) :
    imaginaryPeriodize p (A ∪ B) = imaginaryPeriodize p A ∪ imaginaryPeriodize p B := by
  ext w
  constructor
  · rintro ⟨z, hz | hz, k, h⟩
    · exact Or.inl ⟨z, hz, k, h⟩
    · exact Or.inr ⟨z, hz, k, h⟩
  · rintro (⟨z, hz, k, h⟩ | ⟨z, hz, k, h⟩)
    · exact ⟨z, Or.inl hz, k, h⟩
    · exact ⟨z, Or.inr hz, k, h⟩

theorem dictionaryAvoidance_preimage {d : ℕ} {eps : ℝ} (he : 0 < eps)
    (p : BarnesParams (d+1)) (i : Fin d) :
    dictionaryExp eps ⁻¹' awAvoidance (dictionaryQ eps) (fun j => dictionaryExp eps (p.2.2 j)) i.castSucc =
      imaginaryPeriodize (2 * Real.pi / eps) (transitionLattice p i) := by
  let t := fun j => dictionaryExp eps (p.2.2 j)
  let S := fun n : ℕ => -barnesDelta p i + (n : ℂ)
  let T := fun n : ℕ => barnesDelta p i - (n : ℂ)
  have hq : dictionaryQ eps ≠ 0 := (Real.exp_pos (-eps)).ne'
  have hs (n : ℕ) : t i.succ / t i.castSucc * ((Real.sqrt (dictionaryQ eps) : ℂ)^n)⁻¹ =
      (dictionaryExp eps ∘ S) n := by
    rw [dictionary_sqrtQ_pow, ← dictionaryExp_neg, neg_neg]
    dsimp only [t, Function.comp_apply, S, barnesDelta]
    rw [← dictionaryExp_sub, ← dictionaryExp_add]
    congr 1
    ring
  have ht (n : ℕ) : t i.castSucc / t i.succ * (Real.sqrt (dictionaryQ eps) : ℂ)^n =
      (dictionaryExp eps ∘ T) n := by
    rw [dictionary_sqrtQ_pow]
    dsimp only [t, Function.comp_apply, T, barnesDelta]
    rw [← dictionaryExp_sub, ← dictionaryExp_add]
    simp only [sub_eq_add_neg]
  have hi : i.castSucc.val < d := i.isLt
  have hlevel : (⟨i.castSucc.val + 1, Nat.succ_lt_succ hi⟩ : Fin (d+1)) = i.succ := rfl
  have haw : awAvoidance (dictionaryQ eps) t i.castSucc =
      (range (dictionaryExp eps ∘ S) ∪ Neg.neg '' range (dictionaryExp eps ∘ S)) ∪
      (range (dictionaryExp eps ∘ T) ∪ Neg.neg '' range (dictionaryExp eps ∘ T)) := by
    simp only [awAvoidance, hi, dite_true, hq, ite_false]
    rw [hlevel, funext hs, funext ht, union_assoc (range (dictionaryExp eps ∘ S) ∪
      Neg.neg '' range (dictionaryExp eps ∘ S))]
  change dictionaryExp eps ⁻¹' awAvoidance (dictionaryQ eps) t i.castSucc = _
  rw [haw, preimage_union, dictionaryExp_preimage_signed_range he,
    dictionaryExp_preimage_signed_range he, transitionLattice, imaginaryPeriodize_union, union_comm]

theorem dictionaryPole_heads {d : ℕ} (eps u v r s : ℝ) (lam : Fin (d + 1) → ℝ) :
    let R := dictionaryRoots eps u v r s
    let t := fun i => dictionaryExp eps (lam i)
    let p : BarnesParams (d+1) := (u, v, fun i => (lam i : ℂ))
    (R.C : ℂ) / t 0 = dictionaryExp eps (-2 * p.1 - p.2.2 0) ∧
    (∀ i, (R.A : ℂ) * t i = dictionaryExp eps (p.2.2 i - 2 * p.2.1)) ∧
    (∀ (i : Fin d) (w : ℂ),
      t i.castSucc * dictionaryExp eps w / t i.succ = dictionaryExp eps (barnesDelta p i + w) ∧
      t i.castSucc / (t i.succ * dictionaryExp eps w) = dictionaryExp eps (barnesDelta p i - w)) ∧
    (R.D : ℂ) / t 0 = -dictionaryExp eps ((-2 * r - lam 0 : ℝ) : ℂ) ∧
    (∀ i, (R.B : ℂ) * t i = -dictionaryExp eps ((lam i - 2 * s : ℝ) : ℂ)) := by
  dsimp only [dictionaryRoots]
  refine ⟨?_, fun i => ?_, fun i w => ⟨?_, ?_⟩, ?_, fun i => ?_⟩
  · rw [dictionaryQ_rpow, ← dictionaryExp_sub]
  · rw [dictionaryQ_rpow, ← dictionaryExp_add]
    congr 1
    ring
  · rw [← dictionaryExp_add, ← dictionaryExp_sub]
    congr 1
    unfold barnesDelta
    dsimp
    ring
  · rw [← dictionaryExp_add, ← dictionaryExp_sub]
    congr 1
    unfold barnesDelta
    dsimp
    ring
  · rw [Complex.ofReal_neg, neg_div, dictionaryQ_rpow, ← dictionaryExp_sub]
    push_cast
    ring_nf
  · rw [Complex.ofReal_neg, neg_mul, dictionaryQ_rpow, ← dictionaryExp_add]
    push_cast
    ring_nf

theorem dictionaryPoleClaim_of_liftedSides {d : ℕ} {eps : ℝ} (he : 0 < eps)
    (u v r s : ℝ) (lam : Fin (d + 1) → ℝ)
    (h : dictionaryLiftedSides eps (dictionaryRoots eps u v r s)
      (fun i => dictionaryExp eps (lam i))) :
    DictionaryPoleClaim eps u v r s lam := by
  obtain ⟨hC, hA, hT, hD, hB⟩ := dictionaryPole_heads eps u v r s lam
  refine ⟨h, ⟨hC, dictionaryStringCorrespondence_of_pos he _⟩, fun i =>
    ⟨hA i, dictionaryStringCorrespondence_of_pos he _⟩, fun i w =>
    ⟨(hT i w).1, (hT i w).2, dictionaryStringCorrespondence_of_pos he _,
      dictionaryStringCorrespondence_of_pos he _⟩, fun i =>
    dictionaryAvoidance_preimage he ((u : ℂ), (v : ℂ), fun j => (lam j : ℂ)) i,
    ⟨hD, dictionaryNegativeStringCorrespondence_of_pos he _⟩, fun i =>
    ⟨hB i, dictionaryNegativeStringCorrespondence_of_pos he _⟩⟩

private theorem dictionaryQ_collision_iff {eps : ℝ} (he : 0 < eps) (x : ℝ) :
    ((dictionaryQ eps ^ x : ℝ) : ℂ) ∈ qCollision (dictionaryQ eps) ↔
      (x : ℂ) ∈ nonpositiveIntegers := by
  have hq : dictionaryQ eps ≠ 0 := (Real.exp_pos (-eps)).ne'
  simp only [qCollision, hq, ite_false, mem_range, nonpositiveIntegers]
  apply exists_congr
  intro n
  have hn : ((dictionaryQ eps : ℂ)^n)⁻¹ = ((dictionaryQ eps ^ (-(n : ℝ)) : ℝ) : ℂ) := by
    have hp : 0 ≤ dictionaryQ eps := (Real.exp_pos (-eps)).le
    rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, Real.rpow_neg hp, Real.rpow_natCast]
  rw [hn, Complex.ofReal_inj]
  unfold dictionaryQ
  rw [← Real.exp_mul, ← Real.exp_mul, Real.exp_injective.eq_iff,
    mul_right_inj' (neg_ne_zero.mpr he.ne'), ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
    Complex.ofReal_inj]

private theorem dictionaryQ_negative_no_collision (eps x : ℝ) :
    -((dictionaryQ eps ^ x : ℝ) : ℂ) ∉ qCollision (dictionaryQ eps) := by
  have hq : dictionaryQ eps ≠ 0 := (Real.exp_pos (-eps)).ne'
  simp only [qCollision, hq, ite_false, mem_range]
  rintro ⟨n, hn⟩
  have h := congrArg Complex.re hn
  rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_neg] at h
  simp only [Complex.ofReal_re] at h
  exact (not_lt_of_ge (inv_nonneg.mpr (pow_nonneg (Real.exp_pos (-eps)).le _)))
    (h.trans_lt (neg_lt_zero.mpr (Real.rpow_pos_of_pos (Real.exp_pos (-eps)) _)))

theorem dictionaryFiniteRegular_iff {d : ℕ} {eps u v r s : ℝ}
    (he : 0 < eps) (hr : 0 < r) (hs : 0 < s) (lam : Fin (d+1) → ℝ) :
    dictionaryFiniteRegular eps u v r s lam ↔ dictionaryRegular u v r s lam := by
  let q := dictionaryQ eps
  let R := dictionaryRoots eps u v r s
  let t := fun i : Fin (d+1) => dictionaryExp eps (lam i)
  have hq : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he)
  have hphys : physicalRoots q R := by
    have h1 : q ^ s < 1 := Real.rpow_lt_one hq.le hq₁ hs
    have h2 : q ^ r < 1 := Real.rpow_lt_one hq.le hq₁ hr
    change 0 ≤ q ∧ q < 1 ∧ 0 ≤ q^v ∧ 0 ≤ q^u ∧ -1 < -(q^s) ∧
      -(q^s) ≤ 0 ∧ -1 < -(q^r) ∧ -(q^r) ≤ 0
    exact ⟨hq.le, hq₁, Real.rpow_nonneg hq.le _, Real.rpow_nonneg hq.le _,
      neg_lt_neg h1, neg_nonpos.mpr (Real.rpow_nonneg hq.le _),
      neg_lt_neg h2, neg_nonpos.mpr (Real.rpow_nonneg hq.le _)⟩
  have ht (i) : t i = ((q ^ (-lam i/2) : ℝ) : ℂ) := by
    rw [show q = dictionaryQ eps by rfl, dictionaryQ_rpow]
    rw [show t i = dictionaryExp eps (lam i : ℂ) by rfl]
    push_cast
    congr 1
    ring
  have hA : (R.A : ℂ) = ((q^v : ℝ) : ℂ) := rfl
  have hB : (R.B : ℂ) = -((q^s : ℝ) : ℂ) := by simp [R, q, dictionaryRoots]
  have hC : (R.C : ℂ) = ((q^u : ℝ) : ℂ) := rfl
  have hD : (R.D : ℂ) = -((q^r : ℝ) : ℂ) := by simp [R, q, dictionaryRoots]
  have hnon (x : ℝ) : ((q^x : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hq _).ne'
  have hm (a b : ℝ) : ((q^a : ℝ) : ℂ) * ((q^b : ℝ) : ℂ) = ((q^(a+b) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.rpow_add hq]
  have hd (a b : ℝ) : ((q^a : ℝ) : ℂ) / ((q^b : ℝ) : ℂ) = ((q^(a-b) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, Real.rpow_sub hq]
  have hc (x : ℝ) : ((q^x : ℝ) : ℂ) ∉ qCollision q ↔ (x : ℂ) ∉ nonpositiveIntegers :=
    not_congr (dictionaryQ_collision_iff he x)
  have hnc (x : ℝ) : -((q^x : ℝ) : ℂ) ∉ qCollision q :=
    dictionaryQ_negative_no_collision eps x
  change (physicalRoots q R ∧ awRegularRoots q R ∧ awRegularTilts q R t) ↔ _
  rw [and_iff_right hphys]
  unfold awRegularRoots awRegularTilts
  simp only [hA, hB, hC, hD, ht, pow_two, mul_neg, neg_mul, neg_div, neg_neg, hm, hd,
    hnc, hc]
  unfold dictionaryRegular barnesDomain dictionaryNegativeRegular barnesDelta
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, Fin.forall_fin_zero]
  push_cast
  ring_nf
  have hflip (z : ℂ) : -z ∉ nonpositiveIntegers ↔ z ∉ nonnegativeIntegers := by
    apply not_congr
    exact exists_congr fun n => neg_inj
  have hsign (i : Fin d) : -((lam i.castSucc : ℂ) - (lam i.succ : ℂ)) =
      -(lam i.castSucc : ℂ) + (lam i.succ : ℂ) := by ring
  simp only [← hsign, hflip, forall_and, true_and, forall_const]
  tauto

theorem dictionaryRegular_all_meshes {d : ℕ} {u v r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (lam : Fin (d+1) → ℝ) :
    ((∃ eps : ℝ, 0 < eps ∧ dictionaryFiniteRegular eps u v r s lam) ↔
      dictionaryRegular u v r s lam) ∧
    ((∀ eps : ℝ, 0 < eps → dictionaryFiniteRegular eps u v r s lam) ↔
      dictionaryRegular u v r s lam) := by
  refine ⟨⟨fun ⟨eps, he, h⟩ => (dictionaryFiniteRegular_iff he hr hs lam).1 h, fun h => ?_⟩,
    ⟨fun h => (dictionaryFiniteRegular_iff zero_lt_one hr hs lam).1 (h 1 zero_lt_one),
      fun h eps he => (dictionaryFiniteRegular_iff he hr hs lam).2 h⟩⟩
  exact ⟨1, zero_lt_one, (dictionaryFiniteRegular_iff zero_lt_one hr hs lam).2 h⟩

end KPZJT
