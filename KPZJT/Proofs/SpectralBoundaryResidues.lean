module

public import KPZJT.Proofs.SpectralPairing
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Summable

public section

open Filter Set Finset
open scoped Topology BigOperators

namespace KPZJT

private theorem sum_barycentric_pow {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (p : ι → ℝ) (hp : Set.InjOn p s) (m : ℕ) (hm : m < s.card) :
    (∑ j ∈ s, p j ^ m / ∏ k ∈ s.erase j, (p j - p k)) =
      if m = s.card-1 then 1 else 0 := by
  have hd : (Polynomial.X ^ m : Polynomial ℝ).degree < s.card := by
    rw [Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr hm
  simpa only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_X_pow, eq_comm] using
    (Lagrange.coeff_eq_sum hp hd).symm

private theorem geomProduct_split (q a : ℝ) {j N : ℕ} (hj : j ≤ N) :
    (∏ k ∈ range N, (1 - a*q^((k : ℤ)-(j : ℤ)))) =
      (∏ k ∈ range j, (1-a*(q^(k+1))⁻¹)) * ∏ k ∈ range (N-j), (1-a*q^k) := by
  rw [← prod_range_mul_prod_Ico _ hj, prod_Ico_eq_prod_range]
  congr 1
  · rw [← prod_range_reflect]
    apply prod_congr rfl
    intro k hk
    have hkj := mem_range.mp hk
    rw [show ((j-1-k : ℕ) : ℤ)-(j : ℤ) = -((k+1 : ℕ) : ℤ) by omega,
      zpow_neg, zpow_natCast]
  · apply prod_congr rfl
    intro k _
    rw [show ((j+k : ℕ) : ℤ)-(j : ℤ) = (k : ℤ) by push_cast; ring, zpow_natCast]

private theorem geomProduct_erase {q : ℝ} (hq : q ≠ 0) {j N : ℕ} (hj : j < N) :
    (∏ k ∈ (range N).erase j, (1-q^((k : ℤ)-(j : ℤ)))) =
      (-1 : ℝ)^j * (q^(j*(j+1)/2))⁻¹ * qFactorial q j * qFactorial q (N-(j+1)) := by
  have hD : Disjoint (range j) (Ico (j+1) N) :=
    disjoint_left.mpr fun k hk1 hk2 => by
      have h₁ := mem_range.mp hk1
      have h₂ := (mem_Ico.mp hk2).1
      omega
  rw [show (range N).erase j = range j ∪ Ico (j+1) N by
      ext k; simp only [mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega,
    prod_union hD, prod_Ico_eq_prod_range]
  have hTail : (∏ k ∈ range (N-(j+1)), (1-q^(((j+1+k : ℕ) : ℤ)-(j : ℤ)))) =
      qFactorial q (N-(j+1)) := by
    unfold qFactorial
    apply prod_congr rfl
    intro k _
    rw [show ((j+1+k : ℕ) : ℤ)-(j : ℤ) = ((k+1 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]
  rw [hTail]
  congr 1
  have hHead : (∏ k ∈ range j, (1-q^((k : ℤ)-(j : ℤ)))) =
      (∏ k ∈ range j, (1-(q^(k+1))⁻¹)) := by
    rw [← prod_range_reflect]
    apply prod_congr rfl
    intro k hk
    have hkj := mem_range.mp hk
    rw [show ((j-1-k : ℕ) : ℤ)-(j : ℤ) = -((k+1 : ℕ) : ℤ) by omega,
      zpow_neg, zpow_natCast]
  rw [hHead]
  have hFactor (k : ℕ) : 1-(q^(k+1))⁻¹ = (-1 : ℝ) * (q^(k+1))⁻¹ * (1-q^(k+1)) := by
    field_simp [pow_ne_zero _ hq]
    ring
  simp only [hFactor, prod_mul_distrib, prod_const, card_range, qFactorial]
  congr 3
  rw [Finset.prod_inv_distrib, prod_pow_eq_pow_sum]
  have hSum : (∑ k ∈ range j, (k+1)) = j*(j+1)/2 := by
    simpa [sum_range_id, Nat.mul_comm] using (sum_range_succ' (fun i : ℕ => i) j).symm
  rw [hSum]

private def qPochhammerFinReal (q a : ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ range n, (1-a*q^k)

private noncomputable def negativeRootFactors (q a : ℝ) (j : ℕ) : ℝ :=
  ∏ k ∈ range j, (1-a*(q^(k+1))⁻¹)

private noncomputable def truncatedResidue (q a b : ℝ) (N j : ℕ) : ℝ :=
  (-1 : ℝ)^j * q^(j*(j+1)/2) /
    (qFactorial q j * negativeRootFactors q (b/a) j *
      qFactorial q (N-(j+1)) * qPochhammerFinReal q (b/a) (N-j))

private def residueNode (q a b : ℝ) (j : Bool × ℕ) : ℝ :=
  (if j.1 then a else b) * q^j.2

private def residueNodes (N : ℕ) : Finset (Bool × ℕ) := univ.product (range N)

private noncomputable def finiteResidueWeight {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (p : ι → ℝ) (j : ι) : ℝ :=
  (∏ k ∈ s.erase j, (1-p k/p j))⁻¹

private theorem residueNode_ne_zero {q a b : ℝ} (hq : q ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (j : Bool × ℕ) : residueNode q a b j ≠ 0 := by
  unfold residueNode
  exact mul_ne_zero (by split <;> assumption) (pow_ne_zero _ hq)

private theorem residueNode_injective {q a b : ℝ} (hq : 0 < q) (hq' : q < 1)
    (ha : 0 < a) (hb : b < 0) : Function.Injective (residueNode q a b) := by
  rintro ⟨i, j⟩ ⟨k, l⟩ h
  have hpow : Function.Injective (fun n : ℕ => q^n) := (pow_right_strictAnti₀ hq hq').injective
  cases i <;> cases k <;> simp [residueNode, ha.ne', hb.ne] at h
  · exact Prod.ext rfl (hpow h)
  · linarith only [mul_neg_of_neg_of_pos hb (pow_pos hq j), mul_pos ha (pow_pos hq l), h]
  · linarith only [mul_pos ha (pow_pos hq j), mul_neg_of_neg_of_pos hb (pow_pos hq l), h]
  · exact Prod.ext rfl (hpow h)

private theorem geom_div {q : ℝ} (hq : q ≠ 0) (a b : ℝ) (j k : ℕ) :
    b*q^k/(a*q^j) = (b/a)*q^((k : ℤ)-(j : ℤ)) := by
  rw [zpow_sub₀ hq, zpow_natCast, zpow_natCast]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private theorem finiteResidueWeight_geom {q a b : ℝ} (hq : q ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    {N j : ℕ} (hj : j < N) (c : Bool) :
    finiteResidueWeight (residueNodes N) (residueNode q a b) (c,j) =
      truncatedResidue q (if c then a else b) (if c then b else a) N j := by
  let A := if c then a else b
  let B := if c then b else a
  have hA : A ≠ 0 := by cases c <;> assumption
  have hEq : (residueNodes N).erase (c,j) =
      (({c} : Finset Bool).product ((range N).erase j)) ∪ (({!c} : Finset Bool).product (range N)) := by
    ext ⟨u,v⟩
    cases c <;> cases u <;> simp [residueNodes]
  have hDis : Disjoint (({c} : Finset Bool).product ((range N).erase j))
      (({!c} : Finset Bool).product (range N)) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    have h1 := Finset.mem_singleton.mp ((Finset.mem_product.mp hx).1)
    have h2 := Finset.mem_singleton.mp ((Finset.mem_product.mp hy).1)
    cases c <;> simp_all
  have hAeq (k : ℕ) : residueNode q a b (c,k) = A*q^k := rfl
  have hBeq (k : ℕ) : residueNode q a b (!c,k) = B*q^k := by cases c <;> rfl
  rw [finiteResidueWeight, hEq, prod_union hDis]
  simp only [Finset.product_eq_sprod, prod_product]
  rw [Finset.prod_singleton, Finset.prod_singleton]
  simp only [hAeq, hBeq, geom_div hq, div_self hA, one_mul]
  rw [geomProduct_erase hq hj, geomProduct_split q (B/A) hj.le]
  change _ = truncatedResidue q A B N j
  simp only [truncatedResidue, negativeRootFactors, qPochhammerFinReal,
    div_eq_mul_inv, mul_inv, inv_inv, ← inv_pow, inv_neg, inv_one]
  ring

private theorem finiteResidueWeight_eq {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (p : ι → ℝ) {j : ι} (hj : j ∈ s) (hp : p j ≠ 0) :
    finiteResidueWeight s p j = p j^(s.card-1) / ∏ k ∈ s.erase j, (p j-p k) := by
  unfold finiteResidueWeight
  have h (k : ι) : 1-p k/p j = (p j-p k)/p j := by field_simp
  simp_rw [h, prod_div_distrib, prod_const, card_erase_of_mem hj, inv_div]

private theorem finiteResidue_sum_pair {q a b : ℝ} (hq : 0 < q) (hq' : q < 1)
    (ha : 0 < a) (hb : b < 0) {N : ℕ} (hN : 0 < N) :
    (∑ j ∈ range N, (truncatedResidue q a b N j + truncatedResidue q b a N j)) = 1 ∧
    (∑ j ∈ range N,
      (truncatedResidue q a b N j / (a*q^j) + truncatedResidue q b a N j / (b*q^j))) = 0 := by
  let s := residueNodes N
  let p := residueNode q a b
  have hcard : s.card = 2*N := by simp [s, residueNodes]
  have hs : 1 < s.card := by rw [hcard]; omega
  have hI : Set.InjOn p s := (residueNode_injective hq hq' ha hb).injOn
  have hNe (j) : p j ≠ 0 := residueNode_ne_zero hq.ne' ha.ne' hb.ne j
  have h0 := sum_barycentric_pow s p hI (s.card-1) (by omega : s.card-1<s.card)
  have h1 := sum_barycentric_pow s p hI (s.card-2) (by omega : s.card-2<s.card)
  rw [ite_eq_left rfl] at h0
  rw [ite_eq_right (by omega : s.card-2 ≠ s.card-1)] at h1
  have hW (j : Bool × ℕ) (hj : j ∈ s) :
      finiteResidueWeight s p j = p j^(s.card-1) / ∏ k ∈ s.erase j, (p j-p k) :=
    finiteResidueWeight_eq s p hj (hNe j)
  have hW' (j : Bool × ℕ) (hj : j ∈ s) :
      finiteResidueWeight s p j / p j = p j^(s.card-2) / ∏ k ∈ s.erase j, (p j-p k) := by
    rw [hW _ hj, show s.card-1=s.card-2+1 by omega, pow_succ]
    simp only [div_eq_mul_inv]
    linear_combination (p j^(s.card-2) * (∏ k ∈ s.erase j, (p j-p k))⁻¹) *
      mul_inv_cancel₀ (hNe j)
  have e0 : ∑ j ∈ s, finiteResidueWeight s p j = 1 :=
    (sum_congr rfl hW).trans h0
  have e1 : ∑ j ∈ s, finiteResidueWeight s p j / p j = 0 :=
    (sum_congr rfl hW').trans h1
  dsimp only [s, residueNodes, p] at e0 e1
  simp only [Finset.product_eq_sprod, Finset.sum_product, Fintype.sum_bool] at e0 e1
  rw [← Finset.sum_add_distrib] at e0 e1
  refine ⟨?_, ?_⟩
  · rw [← e0]
    apply sum_congr rfl
    intro j hj
    change _ = finiteResidueWeight (residueNodes N) (residueNode q a b) (true, j) +
      finiteResidueWeight (residueNodes N) (residueNode q a b) (false, j)
    simp only [finiteResidueWeight_geom hq.ne' ha.ne' hb.ne (Finset.mem_range.mp hj),
      ite_true, ite_false, Bool.false_eq_true]
  · rw [← e1]
    apply sum_congr rfl
    intro j hj
    change _ = finiteResidueWeight (residueNodes N) (residueNode q a b) (true, j) /
      residueNode q a b (true, j) +
      finiteResidueWeight (residueNodes N) (residueNode q a b) (false, j) /
      residueNode q a b (false, j)
    simp only [finiteResidueWeight_geom hq.ne' ha.ne' hb.ne (Finset.mem_range.mp hj),
      residueNode, ite_true, ite_false, Bool.false_eq_true]

private noncomputable def qPochhammerReal (q a : ℝ) : ℝ := ∏' k : ℕ, (1-a*q^k)

private theorem qPochhammerReal_hasProd {q : ℝ} (hq : 0 < q) (hq' : q < 1) (a : ℝ) :
    HasProd (fun k : ℕ => 1-a*q^k) (qPochhammerReal q a) := by
  apply Multipliable.hasProd
  apply multipliable_one_sub_of_summable
  simpa only [norm_mul, norm_pow, Real.norm_of_nonneg hq.le] using
    (summable_geometric_of_lt_one hq.le hq').mul_left ‖a‖

private theorem qPochhammerReal_nonzero {q : ℝ} (hq : 0 < q) (hq' : q < 1) (a : ℝ)
    (ha : ∀ k : ℕ, 1-a*q^k ≠ 0) : qPochhammerReal q a ≠ 0 := by
  apply tprod_one_add_ne_zero_of_summable (f := fun k : ℕ => -(a*q^k))
  · simpa only [← sub_eq_add_neg] using ha
  · simpa only [norm_neg, norm_mul, norm_pow, Real.norm_of_nonneg hq.le] using
      (summable_geometric_of_lt_one hq.le hq').mul_left ‖a‖

private theorem qPochhammerReal_cast {q : ℝ} (hq : 0 < q) (hq' : q < 1) (a : ℝ) :
    (qPochhammerReal q a : ℂ) = qPochhammer q a := by
  have h := (qPochhammerReal_hasProd hq hq' a).map Complex.ofRealHom Complex.continuous_ofReal
  have hp : HasProd (fun j : ℕ => 1 - (a : ℂ)*(q : ℂ)^j) (qPochhammerReal q a : ℂ) := by
    apply h.congr_fun
    intro j
    change 1 - (a : ℂ)*(q : ℂ)^j = ((1-a*q^j : ℝ) : ℂ)
    push_cast
    rfl
  exact hp.tprod_eq.symm

private theorem qFactorial_tendsto_real {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    Tendsto (qFactorial q) atTop (𝓝 (qPochhammerReal q q)) := by
  have h := (qPochhammerReal_hasProd hq hq' q).tendsto_prod_nat
  unfold qFactorial
  simpa only [← pow_succ'] using h

private theorem qFactorial_limit_pos {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    0 < qPochhammerReal q q := by
  have hn : 0 ≤ qPochhammerReal q q :=
    ge_of_tendsto (qFactorial_tendsto_real hq hq') (.of_forall fun n => (qFactorial_pos hq.le hq' n).le)
  have hne := qPochhammerReal_nonzero hq hq' q (fun n => by
    rw [← pow_succ']
    exact (sub_pos.mpr (pow_lt_one₀ hq.le hq' (Nat.succ_ne_zero n))).ne')
  exact hn.lt_of_ne hne.symm

private theorem one_le_qPochhammerFinReal {q c : ℝ} (hq : 0 ≤ q) (hc : c ≤ 0) (n : ℕ) :
    1 ≤ qPochhammerFinReal q c n :=
  Finset.one_le_prod₀ fun j _ => by
    linarith only [mul_nonpos_of_nonpos_of_nonneg hc (pow_nonneg hq j)]

private theorem one_le_negativeRootFactors {q c : ℝ} (hq : 0 ≤ q) (hc : c ≤ 0) (j : ℕ) :
    1 ≤ negativeRootFactors q c j :=
  Finset.one_le_prod₀ fun k _ => by
    linarith only [mul_nonpos_of_nonpos_of_nonneg hc (inv_nonneg.mpr (pow_nonneg hq (k+1)))]

private theorem one_le_qPochhammerReal {q c : ℝ} (hq : 0 < q) (hq' : q < 1) (hc : c ≤ 0) :
    1 ≤ qPochhammerReal q c :=
  ge_of_tendsto (qPochhammerReal_hasProd hq hq' c).tendsto_prod_nat
    (.of_forall (one_le_qPochhammerFinReal hq.le hc))

private noncomputable def residueWeight (q a b : ℝ) (j : ℕ) : ℝ :=
  (-1 : ℝ)^j * q^(j*(j+1)/2) /
    (qFactorial q j * negativeRootFactors q (b/a) j *
      qPochhammerReal q q * qPochhammerReal q (b/a))

private noncomputable def paddedResidue (q a b : ℝ) (N j : ℕ) : ℝ :=
  if j < N then truncatedResidue q a b N j else 0

private theorem paddedResidue_tendsto {q a b : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hab : b/a ≤ 0) (j : ℕ) :
    Tendsto (fun N => paddedResidue q a b N j) atTop (𝓝 (residueWeight q a b j)) := by
  have hqN : Tendsto (fun N => qFactorial q (N-(j+1))) atTop (𝓝 (qPochhammerReal q q)) :=
    (qFactorial_tendsto_real hq hq').comp (tendsto_sub_atTop_nat (j+1))
  have hcN : Tendsto (fun N => qPochhammerFinReal q (b/a) (N-j)) atTop
      (𝓝 (qPochhammerReal q (b/a))) :=
    ((qPochhammerReal_hasProd hq hq' (b/a)).tendsto_prod_nat).comp (tendsto_sub_atTop_nat j)
  have hdneq : qFactorial q j * negativeRootFactors q (b/a) j *
      qPochhammerReal q q * qPochhammerReal q (b/a) ≠ 0 := by
    exact (mul_pos (mul_pos (mul_pos (qFactorial_pos hq.le hq' j)
      ((by norm_num : (0 : ℝ) < 1).trans_le (one_le_negativeRootFactors hq.le hab j)))
      (qFactorial_limit_pos hq hq'))
      ((by norm_num : (0 : ℝ) < 1).trans_le (one_le_qPochhammerReal hq hq' hab))).ne'
  have h := Filter.Tendsto.div (f := fun (_ : ℕ) => (-1 : ℝ)^j * q^(j*(j+1)/2))
    tendsto_const_nhds ((hqN.const_mul _).mul hcN) hdneq
  apply h.congr'
  filter_upwards [eventually_gt_atTop j] with N hN
  simp [paddedResidue, truncatedResidue, hN, mul_assoc]

private theorem triangular_succ_bound (j : ℕ) : 2*j ≤ j*(j+1)/2+1 := by
  have hSum (k : ℕ) : (∑ n ∈ range k, (n+1)) = k*(k+1)/2 := by
    simpa [sum_range_id, Nat.mul_comm] using (sum_range_succ' (fun i : ℕ => i) k).symm
  cases j with
  | zero => norm_num
  | succ j =>
    rw [← hSum, sum_range_succ']
    have h := Finset.sum_le_sum (f := fun _ : ℕ => 2) (g := fun k => k+1+1)
      (s := range j) (fun k _ => by omega)
    simp [Finset.sum_const, card_range] at h
    omega

private theorem triangular_power_bound {q : ℝ} (hq : 0 < q) (hq' : q < 1) (j : ℕ) :
    q^(j*(j+1)/2) * (q^j)⁻¹ ≤ q^j/q := by
  rw [← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hq _) hq, ← pow_succ,
    ← pow_add, ← two_mul]
  exact pow_right_anti₀ hq.le hq'.le (triangular_succ_bound j)

private theorem paddedResidue_norm_le {q a b C : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hab : b/a ≤ 0) (hC : 0 ≤ C) (hInv : ∀ n, (qFactorial q n)⁻¹ ≤ C) (N j : ℕ) :
    ‖paddedResidue q a b N j‖ ≤ C^2*q^(j*(j+1)/2) := by
  unfold paddedResidue
  split
  · have hfl := qFactorial_pos hq.le hq' j
    have hfr := qFactorial_pos hq.le hq' (N-(j+1))
    have hn := one_le_negativeRootFactors hq.le hab j
    have hp := one_le_qPochhammerFinReal hq.le hab (N-j)
    have hn' : 0 < negativeRootFactors q (b/a) j := zero_lt_one.trans_le hn
    have hp' : 0 < qPochhammerFinReal q (b/a) (N-j) := zero_lt_one.trans_le hp
    simp only [truncatedResidue, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul, abs_of_nonneg (pow_nonneg hq.le _),
      abs_of_pos (mul_pos (mul_pos (mul_pos hfl hn') hfr) hp')]
    calc
      _ = q^(j*(j+1)/2) * (qFactorial q j)⁻¹ *
          (qFactorial q (N-(j+1)))⁻¹ * (negativeRootFactors q (b/a) j)⁻¹ *
          (qPochhammerFinReal q (b/a) (N-j))⁻¹ := by
        simp only [div_eq_mul_inv, mul_inv]
        ring
      _ ≤ q^(j*(j+1)/2) * C * C * 1 * 1 := by
        gcongr
        · exact hInv _
        · exact hInv _
        · exact inv_le_one_of_one_le₀ hn
        · exact inv_le_one_of_one_le₀ hp
      _ = _ := by ring
  · simpa using (by positivity : 0 ≤ C^2*q^(j*(j+1)/2))

private theorem tsum_residue_weighted_limit {q a b M : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hab : b/a ≤ 0) (hM : 0 ≤ M) (w : ℕ → ℝ)
    (hw : ∀ j, ‖w j‖ ≤ M*(q^j)⁻¹) :
    Tendsto (fun N => ∑ j ∈ range N, truncatedResidue q a b N j*w j) atTop
      (𝓝 (∑' j : ℕ, residueWeight q a b j*w j)) ∧
      Summable (fun j => residueWeight q a b j*w j) := by
  obtain ⟨C, hC, hInv⟩ := exists_qFactorial_inv_bound hq.le hq'
  let bdd : ℕ → ℝ := fun j => (C^2*M/q)*q^j
  have hbdd : Summable bdd := (summable_geometric_of_lt_one hq.le hq').mul_left _
  have hp (j : ℕ) : Tendsto (fun N => paddedResidue q a b N j*w j) atTop
      (𝓝 (residueWeight q a b j*w j)) := (paddedResidue_tendsto hq hq' hab j).mul_const _
  have hB (N j : ℕ) : ‖paddedResidue q a b N j*w j‖ ≤ bdd j := by
    rw [norm_mul]
    calc
      _ ≤ (C^2*q^(j*(j+1)/2)) * (M*(q^j)⁻¹) :=
        mul_le_mul (paddedResidue_norm_le hq hq' hab hC hInv N j) (hw j)
          (norm_nonneg _) (by positivity)
      _ = (C^2*M)*(q^(j*(j+1)/2)*(q^j)⁻¹) := by ring
      _ ≤ (C^2*M)*(q^j/q) := mul_le_mul_of_nonneg_left (triangular_power_bound hq hq' j) (by positivity)
      _ = bdd j := by dsimp [bdd]; ring
  have h := tendsto_tsum_of_dominated_convergence hbdd hp (.of_forall hB)
  have hf (N : ℕ) : (∑' j : ℕ, paddedResidue q a b N j*w j) =
      ∑ j ∈ range N, truncatedResidue q a b N j*w j := by
    rw [tsum_eq_sum (s := range N) (fun j hj => by
      simp [paddedResidue, Finset.mem_range.mpr.mt hj])]
    exact sum_congr rfl fun j hj => by simp [paddedResidue, Finset.mem_range.mp hj]
  exact ⟨h.congr fun N => hf N, hbdd.of_norm_bounded fun j =>
    le_of_tendsto ((hp j).norm) (.of_forall fun N => hB N j)⟩

private theorem residueWeight_total {q a b : ℝ} (hq : 0 < q) (hq' : q < 1)
    (ha : 0 < a) (hb : b < 0) :
    ((∑' j, residueWeight q a b j) + ∑' j, residueWeight q b a j) = 1 ∧
    ((∑' j : ℕ, residueWeight q a b j/(a*q^j)) + ∑' j : ℕ, residueWeight q b a j/(b*q^j)) = 0 := by
  have hab : b/a ≤ 0 := div_nonpos_of_nonpos_of_nonneg hb.le ha.le
  have hba : a/b ≤ 0 := div_nonpos_of_nonneg_of_nonpos ha.le hb.le
  have h0 (j : ℕ) : ‖(1 : ℝ)‖ ≤ 1*(q^j)⁻¹ := by
    simp only [norm_one, one_mul]
    exact (one_le_inv₀ (pow_pos hq _)).mpr (pow_le_one₀ hq.le hq'.le)
  have top0 := (tsum_residue_weighted_limit hq hq' hab (by norm_num) (fun _ => 1) h0).1.add
    (tsum_residue_weighted_limit hq hq' hba (by norm_num) (fun _ => 1) h0).1
  simp only [mul_one] at top0
  have h1 (c : ℝ) (j : ℕ) : ‖(c*q^j)⁻¹‖ ≤ ‖c‖⁻¹*(q^j)⁻¹ := by
    rw [norm_inv, norm_mul, norm_pow, Real.norm_of_nonneg hq.le, mul_inv]
  have top1 := (tsum_residue_weighted_limit hq hq' hab (inv_nonneg.mpr (norm_nonneg a))
    (fun j => (a*q^j)⁻¹) (h1 a)).1.add
    (tsum_residue_weighted_limit hq hq' hba (inv_nonneg.mpr (norm_nonneg b))
      (fun j => (b*q^j)⁻¹) (h1 b)).1
  simp only [← div_eq_mul_inv] at top1
  constructor
  · refine tendsto_nhds_unique top0 (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact ((by
      rw [← Finset.sum_add_distrib]
      exact (finiteResidue_sum_pair hq hq' ha hb hN).1) :
        (∑ j ∈ range N, truncatedResidue q a b N j) +
          (∑ j ∈ range N, truncatedResidue q b a N j) = 1).symm
  · refine tendsto_nhds_unique top1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact ((by
      rw [← Finset.sum_add_distrib]
      exact (finiteResidue_sum_pair hq hq' ha hb hN).2) :
        (∑ j ∈ range N, truncatedResidue q a b N j/(a*q^j)) +
          (∑ j ∈ range N, truncatedResidue q b a N j/(b*q^j)) = 0).symm

private theorem summable_residue_moment {q a b : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hab : b/a ≤ 0) (n : ℕ) : Summable (fun j : ℕ => residueWeight q a b j*(a*q^j)^n) := by
  apply (tsum_residue_weighted_limit hq hq' hab (pow_nonneg (norm_nonneg a) n)
    (fun j => (a*q^j)^n) ?_).2
  intro j
  rw [norm_pow, norm_mul, norm_pow, Real.norm_of_nonneg hq.le, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (norm_nonneg a) _)
  exact (pow_le_one₀ (pow_nonneg hq.le _) (pow_le_one₀ hq.le hq'.le)).trans
    ((one_le_inv₀ (pow_pos hq _)).mpr (pow_le_one₀ hq.le hq'.le))

private theorem summable_residue_divMoment {q a b : ℝ} (hq : 0 < q) (hq' : q < 1) (ha : a ≠ 0)
    (hab : b/a ≤ 0) (n : ℕ) :
    Summable (fun j : ℕ => residueWeight q a b j*((a*q^j)^n/(a*q^j))) := by
  cases n with
  | zero =>
    simp only [pow_zero, one_div]
    apply (tsum_residue_weighted_limit hq hq' hab (inv_nonneg.mpr (norm_nonneg a))
      (fun j => (a*q^j)⁻¹) ?_).2
    intro j
    rw [norm_inv, norm_mul, norm_pow, Real.norm_of_nonneg hq.le, mul_inv]
  | succ n =>
    simp_rw [pow_succ, mul_div_cancel_right₀ _ (mul_ne_zero ha (pow_ne_zero _ hq.ne'))]
    exact summable_residue_moment hq hq' hab n

private theorem residueWeight_step {q a b : ℝ} (hq : 0 < q) (hq' : q < 1)
    (ha : a ≠ 0) (hab : b/a ≤ 0) (j : ℕ) :
    residueWeight q a b (j+1) * (1 - a/(a*q^(j+1))) * (1 - b/(a*q^(j+1))) =
      residueWeight q a b j := by
  have hSum (k : ℕ) : (∑ n ∈ range k, (n+1)) = k*(k+1)/2 := by
    simpa [sum_range_id, Nat.mul_comm] using (sum_range_succ' (fun i : ℕ => i) k).symm
  have hT : (j+1)*(j+1+1)/2 = j*(j+1)/2+(j+1) := by
    rw [← hSum (j+1), sum_range_succ, hSum]
  have hNeg : negativeRootFactors q (b/a) (j+1) =
      negativeRootFactors q (b/a) j * (1-(b/a)*(q^(j+1))⁻¹) := by
    simp only [negativeRootFactors, prod_range_succ]
  have hqj := pow_pos hq (j+1)
  have hδ := sub_pos.mpr (pow_lt_one₀ hq.le hq' (Nat.succ_ne_zero j))
  have hn : 0 < 1-(b/a)*(q^(j+1))⁻¹ := by
    linarith only [mul_nonpos_of_nonpos_of_nonneg hab (inv_nonneg.mpr hqj.le)]
  let D := qFactorial q j * negativeRootFactors q (b/a) j *
    qPochhammerReal q q * qPochhammerReal q (b/a)
  have hDen : qFactorial q (j+1) * negativeRootFactors q (b/a) (j+1) *
      qPochhammerReal q q * qPochhammerReal q (b/a) =
        D * (1-q^(j+1)) * (1-(b/a)*(q^(j+1))⁻¹) := by
    rw [qFactorial_succ, hNeg]
    dsimp only [D]
    ring
  have hD : D ≠ 0 := by
    dsimp only [D]
    exact (mul_pos (mul_pos (mul_pos (qFactorial_pos hq.le hq' j)
      (zero_lt_one.trans_le (one_le_negativeRootFactors hq.le hab j)))
      (qFactorial_limit_pos hq hq'))
      (zero_lt_one.trans_le (one_le_qPochhammerReal hq hq' hab))).ne'
  have hA : a/(a*q^(j+1)) = (q^(j+1))⁻¹ := by
    rw [div_mul_eq_div_div, div_self ha, one_div]
  have hB : b/(a*q^(j+1)) = (b/a)*(q^(j+1))⁻¹ := by
    rw [div_mul_eq_div_div, div_eq_mul_inv (b/a)]
  unfold residueWeight
  rw [hDen, hT, pow_add, pow_succ (-1 : ℝ), hA, hB]
  rw [mul_right_comm _ _ (1-(b/a)*(q^(j+1))⁻¹), div_mul_eq_div_div, div_mul_cancel₀ _ hn.ne']
  change _ = _ / D
  field_simp [hD, hqj.ne', hδ.ne', hn.ne']
  ring

private noncomputable def residueMoment (q a b : ℝ) (n : ℕ) : ℝ :=
  ∑' j : ℕ, residueWeight q a b j*(a*q^j)^n

private noncomputable def residueDivMoment (q a b : ℝ) (n : ℕ) : ℝ :=
  ∑' j : ℕ, residueWeight q a b j*((a*q^j)^n/(a*q^j))

private theorem residueMoment_recurrence {q a b : ℝ} (hq : 0 < q) (hq' : q < 1)
    (ha : a ≠ 0) (hab : b/a ≤ 0) (n : ℕ) :
    residueMoment q a b (n+1) - (a+b)*residueMoment q a b n + a*b*residueDivMoment q a b n =
      q^(n+1) * residueMoment q a b (n+1) := by
  let p := fun j : ℕ => a*q^j
  let W := residueWeight q a b
  let G := fun j : ℕ => W j*p j^(n+1) - (a+b)*(W j*p j^n) + a*b*(W j*(p j^n/p j))
  have hS (k : ℕ) : Summable (fun j => W j*p j^k) := summable_residue_moment hq hq' hab k
  have hD : Summable (fun j => W j*(p j^n/p j)) := summable_residue_divMoment hq hq' ha hab n
  have hG : Summable G := ((hS _).sub ((hS _).mul_left _)).add (hD.mul_left _)
  have hEq (j : ℕ) : G j = W j * (1-a/p j) * (1-b/p j) * p j^(n+1) := by
    have hp : p j ≠ 0 := mul_ne_zero ha (pow_ne_zero _ hq.ne')
    simp only [G, pow_succ]
    field_simp [hp]
    ring
  have h0 : G 0 = 0 := by rw [hEq]; simp [p, ha]
  have hstep (j : ℕ) : G (j+1) = q^(n+1) * (W j*p j^(n+1)) := by
    rw [hEq]
    change (residueWeight q a b (j+1) * (1-a/(a*q^(j+1))) * (1-b/(a*q^(j+1)))) * _ = _
    rw [residueWeight_step hq hq' ha hab j]
    dsimp [p]
    rw [pow_succ q, ← mul_assoc, mul_pow]
    ring
  have hGS : (∑' j, G j) =
      residueMoment q a b (n+1)-(a+b)*residueMoment q a b n + a*b*residueDivMoment q a b n := by
    simp only [G, residueMoment, residueDivMoment, p, W]
    rw [(((hS _).sub ((hS _).mul_left _)).tsum_add (hD.mul_left _)),
      (hS _).tsum_sub ((hS _).mul_left _), (hS _).tsum_mul_left, hD.tsum_mul_left]
  rw [← hGS, hG.tsum_eq_zero_add, h0, zero_add]
  simp_rw [hstep, (hS _).tsum_mul_left, residueMoment, W, p]

private theorem residueDivMoment_succ {q a b : ℝ} (hq : q ≠ 0) (ha : a ≠ 0) (n : ℕ) :
    residueDivMoment q a b (n+1) = residueMoment q a b n := by
  unfold residueDivMoment residueMoment
  simp_rw [pow_succ, mul_div_cancel_right₀ _ (mul_ne_zero ha (pow_ne_zero _ hq))]

private theorem residueMoment_pair_rsC {q a b : ℝ} (hq : 0 < q) (hq' : q < 1)
    (ha : 0 < a) (hb : b < 0) (n : ℕ) :
    ((residueMoment q a b n + residueMoment q b a n : ℝ) : ℂ) =
      rsC q a b n / (qFactorial q n : ℂ) := by
  let M := fun k : ℕ => residueMoment q a b k + residueMoment q b a k
  let D := fun k : ℕ => residueDivMoment q a b k + residueDivMoment q b a k
  have H := residueWeight_total hq hq' ha hb
  have hM0 : M 0 = 1 := by simpa only [M, residueMoment, pow_zero, mul_one] using H.1
  have hD0 : D 0 = 0 := by
    simpa only [D, residueDivMoment, pow_zero, ← mul_div_assoc, mul_one] using H.2
  have hRec (k : ℕ) : (1-q^(k+1))*M (k+1) = (a+b)*M k-a*b*D k := by
    dsimp only [M, D]
    linear_combination residueMoment_recurrence hq hq' ha.ne'
      (div_nonpos_of_nonpos_of_nonneg hb.le ha.le) k +
      residueMoment_recurrence hq hq' hb.ne
        (div_nonpos_of_nonneg_of_nonpos ha.le hb.le) k
  have hR0 (a b : ℂ) : rsC q a b 0 = 1 := by simp [rsC, qBinomial, qFactorial]
  have hR1 : rsC q a b 1 = (a : ℂ)+b := by
    rw [rsC_shift hq.le hq' _ _ 0]
    simp only [hR0, mul_one]
  have hF0 : qFactorial q 0 = 1 := by simp [qFactorial]
  have hF1 : qFactorial q 1 = 1-q := by rw [qFactorial_succ q 0, hF0, one_mul, pow_one]
  have hProof (k : ℕ) : ((M k*qFactorial q k : ℝ) : ℂ) = rsC q a b k := by
    induction k using Nat.twoStepInduction with
    | zero => rw [hM0, hF0, hR0, mul_one, Complex.ofReal_one]
    | one =>
      rw [hF1, hR1, ← Complex.ofReal_add, Complex.ofReal_inj]
      have hh := hRec 0
      rw [hD0, hM0, pow_one, mul_zero, sub_zero, mul_one] at hh
      linarith only [hh]
    | more k ih ih' =>
      rw [rsC_recurrence hq.le hq', ← ih, ← ih']
      have hRs : M (k+2)*qFactorial q (k+2) =
          (a+b)*(M (k+1)*qFactorial q (k+1)) -
            (1-q^(k+1))*(a*b)*(M k*qFactorial q k) := by
        have hh := hRec (k+1)
        have hDsucc : D (k+1) = M k := by
          simp only [D, M, residueDivMoment_succ hq.ne' ha.ne', residueDivMoment_succ hq.ne' hb.ne]
        rw [hDsucc] at hh
        rw [qFactorial_succ q (k+1)]
        rw [show qFactorial q (k+1) = qFactorial q k*(1-q^(k+1)) from qFactorial_succ q k]
        linear_combination (qFactorial q k*(1-q^(k+1))) * hh
      have hc := congrArg Complex.ofReal hRs
      push_cast at hc
      simpa only [Complex.ofReal_mul] using hc
  have hqNe : (qFactorial q n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (qFactorial_pos hq.le hq' n).ne'
  rw [eq_div_iff hqNe, ← Complex.ofReal_mul]
  exact hProof n

private noncomputable def residueSeriesTerm (q c : ℝ) (n j : ℕ) : ℝ :=
  (-1 : ℝ)^j * q^(j*(j+1)/2+j*n) / (qFactorial q j*negativeRootFactors q c j)

private theorem residueMoment_eq_series (q a b : ℝ) (n : ℕ) :
    residueMoment q a b n =
      a^n/(qPochhammerReal q q*qPochhammerReal q (b/a)) *
        ∑' j : ℕ, residueSeriesTerm q (b/a) n j := by
  rw [← tsum_mul_left]
  unfold residueMoment
  apply tsum_congr
  intro j
  simp only [residueWeight, residueSeriesTerm, mul_pow, pow_add, pow_mul q j n,
    div_eq_mul_inv, mul_inv]
  ring

private theorem negativeRootFactors_rpow {q : ℝ} (hq : 0 < q) (c : ℝ) (j : ℕ) :
    negativeRootFactors q (-q^c) j = ∏ k ∈ range j, (1+q^(c-(k+1 : ℕ))) := by
  unfold negativeRootFactors
  apply prod_congr rfl
  intro k _
  rw [neg_mul, sub_neg_eq_add, Real.rpow_sub hq, Real.rpow_natCast, div_eq_mul_inv]

private theorem boundaryEdge_eq_series (eps x y : ℝ) (n : ℕ) :
    let q := Real.exp (-eps)
    boundaryEdge eps x y n =
      ((Real.exp (-x*(softEdgePoint eps (n, 0)).1) *
        Real.sqrt (qFactorial q n/(qPochhammer q q).re) *
          ∑' j : ℕ, residueSeriesTerm q (-q^(y-x)) n j : ℝ) : ℂ) := by
  let q := Real.exp (-eps)
  have hq : 0 < q := Real.exp_pos _
  dsimp only [boundaryEdge]
  simp only [Complex.ofReal_mul, Complex.ofReal_tsum]
  congr 1
  apply tsum_congr
  intro j
  rw [residueSeriesTerm, negativeRootFactors_rpow hq]
  push_cast
  rfl

private theorem softEdge_exp_ratio (eps x : ℝ) (n : ℕ) :
    let q := Real.exp (-eps)
    Real.exp (-x*(softEdgePoint eps (n, 0)).1) =
      (q^x)^n / q^(x*(softEdge eps : ℝ)) := by
  dsimp only [softEdgePoint]
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp, ← Real.exp_nat_mul, ← Real.exp_sub]
  congr 1
  ring

theorem boundaryCoefficient_two_edges {eps : ℝ} (he : 0 < eps) (x y : ℝ) (n : ℕ) :
    boundaryCoefficient eps x y n / boundaryOmega eps x y =
      boundaryEdge eps x y n + (-1 : ℂ)^n * boundaryZeta eps x y * boundaryEdge eps y x n := by
  let q := Real.exp (-eps)
  let a := q^x
  let b := -(q^y)
  let U := qPochhammerReal q q
  let V := qPochhammerReal q (b/a)
  let W := qPochhammerReal q (a/b)
  let X := q^(x*(softEdge eps : ℝ))
  let Y := q^(y*(softEdge eps : ℝ))
  let Sx := ∑' j, residueSeriesTerm q (-q^(y-x)) n j
  let Sy := ∑' j, residueSeriesTerm q (-q^(x-y)) n j
  let P := Real.sqrt (qFactorial q n)
  let Q := Real.sqrt U
  have hq : 0 < q := Real.exp_pos _
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he)
  have ha : 0 < a := Real.rpow_pos_of_pos hq _
  have hb : b < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos hq _)
  have hU : 0 < U := qFactorial_limit_pos hq hq'
  have hV : 0 < V := zero_lt_one.trans_le
    (one_le_qPochhammerReal hq hq' (div_nonpos_of_nonpos_of_nonneg hb.le ha.le))
  have hW : 0 < W := zero_lt_one.trans_le
    (one_le_qPochhammerReal hq hq' (div_nonpos_of_nonneg_of_nonpos ha.le hb.le))
  have hX : 0 < X := Real.rpow_pos_of_pos hq _
  have hY : 0 < Y := Real.rpow_pos_of_pos hq _
  have hP : 0 < P := Real.sqrt_pos.mpr (qFactorial_pos hq.le hq' _)
  have hQ : 0 < Q := Real.sqrt_pos.mpr hU
  have hU' : (qPochhammer q q).re = U := by
    rw [← qPochhammerReal_cast hq hq', Complex.ofReal_re]
  have hV' : qPochhammer q (-((q^(y-x) : ℝ) : ℂ)) = V := by
    rw [← Complex.ofReal_neg, ← qPochhammerReal_cast hq hq']
    dsimp only [V]
    rw [show b/a = -q^(y-x) by dsimp [b, a]; rw [neg_div, Real.rpow_sub hq]]
  have hW' : qPochhammer q (-((q^(x-y) : ℝ) : ℂ)) = W := by
    rw [← Complex.ofReal_neg, ← qPochhammerReal_cast hq hq']
    dsimp only [W]
    rw [show a/b = -q^(x-y) by dsimp [b, a]; rw [div_neg, Real.rpow_sub hq]]
  have hPx : boundaryEdge eps x y n = ((a^n/X*(P/Q)*Sx : ℝ) : ℂ) := by
    rw [boundaryEdge_eq_series]
    change ((Real.exp (-x*(softEdgePoint eps (n, 0)).1) *
      Real.sqrt (qFactorial q n/(qPochhammer q q).re) * Sx : ℝ) : ℂ) = _
    rw [hU', Real.sqrt_div (qFactorial_pos hq.le hq' _).le, softEdge_exp_ratio]
  have hPy : boundaryEdge eps y x n = (((-b)^n/Y*(P/Q)*Sy : ℝ) : ℂ) := by
    rw [boundaryEdge_eq_series]
    change ((Real.exp (-y*(softEdgePoint eps (n, 0)).1) *
      Real.sqrt (qFactorial q n/(qPochhammer q q).re) * Sy : ℝ) : ℂ) = _
    rw [hU', Real.sqrt_div (qFactorial_pos hq.le hq' _).le, softEdge_exp_ratio]
    dsimp only [b]
    rw [neg_neg]
  have hA : residueMoment q a b n = a^n/(U*V)*Sx := by
    rw [residueMoment_eq_series]
    congr 1
    rw [show b/a = -q^(y-x) by dsimp [b, a]; rw [neg_div, Real.rpow_sub hq]]
  have hB : residueMoment q b a n = b^n/(U*W)*Sy := by
    rw [residueMoment_eq_series]
    congr 1
    rw [show a/b = -q^(x-y) by dsimp [b, a]; rw [div_neg, Real.rpow_sub hq]]
  have hC : boundaryCoefficient eps x y n =
      (((residueMoment q a b n + residueMoment q b a n)*P : ℝ) : ℂ) := by
    rw [boundaryCoefficient_eq_rsC, ← Complex.ofReal_neg]
    change rsC q (a : ℂ) (b : ℂ) n / (P : ℂ) = _
    rw [Complex.ofReal_mul, residueMoment_pair_rsC hq hq' ha hb]
    have hSq : (P : ℂ)*(P : ℂ) = (qFactorial q n : ℂ) := by
      rw [← Complex.ofReal_mul, Complex.ofReal_inj, Real.mul_self_sqrt (qFactorial_pos hq.le hq' _).le]
    rw [← hSq, div_mul_eq_div_div, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hP.ne')]
  have hOmega : boundaryOmega eps x y = ((X/Q/V : ℝ) : ℂ) := by
    dsimp only [boundaryOmega]
    rw [hU', hV', ← Complex.ofReal_div]
  have hζ : boundaryZeta eps x y = ((Y/X*V/W : ℝ) : ℂ) := by
    dsimp only [boundaryZeta]
    rw [hV', hW', ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_inj]
    dsimp only [Y, X]
    rw [show (y-x)*(softEdge eps : ℝ) = y*(softEdge eps : ℝ)-x*(softEdge eps : ℝ) by ring,
      Real.rpow_sub hq]
  rw [hC, hA, hB, hOmega, hζ, hPx, hPy]
  have hBpow : b^n = (-1 : ℝ)^n*(-b)^n := by rw [← mul_pow, neg_one_mul, neg_neg]
  rw [hBpow]
  norm_cast
  field_simp [hU.ne', hV.ne', hW.ne', hX.ne', hY.ne', hQ.ne']
  ring_nf
  simp only [Q, Real.sq_sqrt hU.le]

end KPZJT
