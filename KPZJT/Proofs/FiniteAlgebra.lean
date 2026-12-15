import KPZJT.Claims.Finite
import Mathlib.Tactic

open scoped BigOperators

namespace KPZJT

theorem occupation_mono {N : ℕ} (τ : Configuration N) : Monotone (occupation τ) := by
  intro k l hkl
  unfold occupation
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i.val < k ∧ τ i = true
  · rw [ite_eq_left hi, ite_eq_left ⟨hi.1.trans_le hkl, hi.2⟩]
  · simp [hi]

theorem discreteHeight_sub_eq {N d : ℕ} (p : FinitePartition N d)
    (τ : Configuration N) (i : Fin d) :
    discreteHeight τ (p.k i.succ) - discreteHeight τ (p.k i.castSucc) =
      -(blockSize p.k i : ℤ) + (2 * blockOccupations τ p.k i : ℕ) := by
  have hk := p.strict.monotone (Fin.castSucc_le_succ i)
  have hocc := occupation_mono τ hk
  simp only [discreteHeight, blockSize, blockOccupations, Int.ofNat_sub hk,
    Int.ofNat_sub hocc, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem awHeightGrading : AWHeightGradingClaim := by
  intro N d _ p q R t _ ht
  unfold stationaryHeightGenerating stationaryOccupationTransform
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  simp_rw [discreteHeight_sub_eq p τ, zpow_add₀ (ht _), zpow_natCast, Finset.prod_mul_distrib]
  ring

private theorem conj_ite (P : Prop) [Decidable P] (x y : ℂ) :
    starRingEnd ℂ (if P then x else y) = if P then starRingEnd ℂ x else starRingEnd ℂ y :=
  apply_ite (starRingEnd ℂ) P x y

private theorem conj_asepGenerator {N : ℕ} (q : ℝ) (R : BoundaryRates ℝ)
    (τ η : Configuration N) :
    starRingEnd ℂ (asepGenerator (q : ℂ) (complexRates R) τ η) =
      asepGenerator (q : ℂ) (complexRates R) τ η := by
  classical
  unfold asepGenerator
  simp only [complexRates, map_add, map_sub, map_mul, map_sum, map_zero, map_one,
    conj_ite, Complex.conj_ofReal]

theorem ofReal_asepGenerator_re {N : ℕ} (q : ℝ) (R : BoundaryRates ℝ)
    (τ η : Configuration N) :
    ((asepGenerator (q : ℂ) (complexRates R) τ η).re : ℂ) =
      asepGenerator (q : ℂ) (complexRates R) τ η :=
  Complex.conj_eq_iff_re.mp (conj_asepGenerator q R τ η)

theorem asepGenerator_row_sum {N : ℕ} (q : ℂ) (R : BoundaryRates ℂ)
    (τ : Configuration N) : ∑ η, asepGenerator q R τ η = 0 := by
  classical
  have hdelta (σ : Configuration N) :
      (∑ η : Configuration N, ((if η = σ then (1 : ℂ) else 0) -
        (if η = τ then 1 else 0))) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
  unfold asepGenerator
  simp only [Finset.sum_add_distrib]
  have hb (η : Configuration N) (i j : Fin N) :
      (if j.val = i.val + 1 then
        (if τ i && !(τ j) then (1 : ℂ) else if τ j && !(τ i) then q else 0) *
          ((if η = Function.update (Function.update τ i (τ j)) j (τ i) then 1 else 0) -
            (if η = τ then 1 else 0)) else 0) =
        (if j.val = i.val + 1 then
          (if τ i && !(τ j) then (1 : ℂ) else if τ j && !(τ i) then q else 0) else 0) *
          ((if η = Function.update (Function.update τ i (τ j)) j (τ i) then 1 else 0) -
            (if η = τ then 1 else 0)) := by
    split_ifs <;> simp
  simp_rw [hb]
  rw [Finset.sum_comm]
  have hbulk : (∑ i : Fin N, ∑ η : Configuration N, ∑ j : Fin N,
      (if j.val = i.val + 1 then
        (if τ i && !(τ j) then (1 : ℂ) else if τ j && !(τ i) then q else 0) else 0) *
        ((if η = Function.update (Function.update τ i (τ j)) j (τ i) then 1 else 0) -
          (if η = τ then 1 else 0))) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hdelta, mul_zero, Finset.sum_const_zero]
  rw [hbulk, Finset.sum_comm, zero_add]
  simp_rw [← Finset.mul_sum, hdelta, mul_zero, Finset.sum_const_zero]

private def bulkRateTo {N : ℕ} (q : ℝ) (τ η : Configuration N) (i j : Fin N) : ℝ :=
  if j.val = i.val + 1 ∧ η = Function.update (Function.update τ i (τ j)) j (τ i) then
    if τ i && !(τ j) then 1 else if τ j && !(τ i) then q else 0
  else 0

private def boundaryRateTo {N : ℕ} (R : BoundaryRates ℝ) (τ η : Configuration N)
    (i : Fin N) : ℝ :=
  if η = Function.update τ i (!(τ i)) then
    (if i.val = 0 then (if τ i then R.γ else R.α) else 0) +
      (if i.val + 1 = N then (if τ i then R.β else R.δ) else 0)
  else 0

private theorem asepGenerator_re_of_ne {N : ℕ} (q : ℝ) (R : BoundaryRates ℝ)
    {τ η : Configuration N} (hne : η ≠ τ) :
    (asepGenerator (q : ℂ) (complexRates R) τ η).re =
      (∑ i : Fin N, ∑ j : Fin N, bulkRateTo q τ η i j) +
        (∑ i : Fin N, boundaryRateTo R τ η i) := by
  unfold asepGenerator
  simp only [hne, ite_false, sub_zero, Complex.add_re, Complex.re_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [bulkRateTo]
    split_ifs <;> simp <;> tauto
  · apply Finset.sum_congr rfl
    intro i _
    simp only [boundaryRateTo, complexRates]
    split_ifs <;> simp

private theorem bulkRateTo_nonneg {N : ℕ} {q : ℝ} (hq : 0 ≤ q)
    (τ η : Configuration N) (i j : Fin N) : 0 ≤ bulkRateTo q τ η i j := by
  unfold bulkRateTo
  split_ifs <;> simp [hq]

private theorem boundaryRateTo_nonneg {N : ℕ} {q : ℝ} {R : BoundaryRates ℝ}
    (hR : physicalRates q R) (τ η : Configuration N) (i : Fin N) :
    0 ≤ boundaryRateTo R τ η i := by
  obtain ⟨_, _, hα, hβ, hγ, hδ⟩ := hR
  unfold boundaryRateTo
  split_ifs <;> positivity

theorem asepGenerator_re_nonneg_of_ne {N : ℕ} {q : ℝ} {R : BoundaryRates ℝ}
    (hR : physicalRates q R) {τ η : Configuration N} (hne : η ≠ τ) :
    0 ≤ (asepGenerator (q : ℂ) (complexRates R) τ η).re := by
  rw [asepGenerator_re_of_ne q R hne]
  exact add_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    bulkRateTo_nonneg hR.1 τ η i j) (Finset.sum_nonneg fun i _ => boundaryRateTo_nonneg hR τ η i)

theorem asepGenerator_re_pos_of_rightHop {N : ℕ} {q : ℝ} {R : BoundaryRates ℝ}
    (hR : physicalRates q R) (τ : Configuration N) (i j : Fin N)
    (hij : j.val = i.val + 1) (hi : τ i = true) (hj : τ j = false) :
    0 < (asepGenerator (q : ℂ) (complexRates R) τ
      (Function.update (Function.update τ i (τ j)) j (τ i))).re := by
  let η := Function.update (Function.update τ i (τ j)) j (τ i)
  have hijne : i ≠ j := by
    intro h
    subst j
    omega
  have hne : η ≠ τ := by
    intro h
    simpa [η, Function.update_of_ne hijne, hi, hj] using congrFun h i
  rw [asepGenerator_re_of_ne q R hne]
  have hleft := Finset.single_le_sum
    (f := fun i' : Fin N => ∑ j' : Fin N, bulkRateTo q τ η i' j')
    (fun i' _ => Finset.sum_nonneg fun j' _ => bulkRateTo_nonneg hR.1 τ η i' j')
    (Finset.mem_univ i)
  have hright := Finset.single_le_sum (f := fun j' : Fin N => bulkRateTo q τ η i j')
    (fun j' _ => bulkRateTo_nonneg hR.1 τ η i j') (Finset.mem_univ j)
  have hone : bulkRateTo q τ η i j = 1 := by simp [bulkRateTo, η, hij, hi, hj]
  have hbulk := hright.trans hleft
  rw [hone] at hbulk
  have hb : 0 ≤ ∑ i : Fin N, boundaryRateTo R τ η i :=
    Finset.sum_nonneg fun i _ => boundaryRateTo_nonneg hR τ η i
  linarith

theorem asepGenerator_re_pos_of_remove {N : ℕ} {q : ℝ} {R : BoundaryRates ℝ}
    (hR : physicalRates q R) (τ : Configuration N) (i : Fin N)
    (hlast : i.val + 1 = N) (hi : τ i = true) :
    0 < (asepGenerator (q : ℂ) (complexRates R) τ (Function.update τ i false)).re := by
  let η := Function.update τ i false
  have hne : η ≠ τ := by
    intro h
    simpa [η, hi] using congrFun h i
  rw [asepGenerator_re_of_ne q R hne]
  have hsum := Finset.single_le_sum (f := fun j : Fin N => boundaryRateTo R τ η j)
    (fun j _ => boundaryRateTo_nonneg hR τ η j) (Finset.mem_univ i)
  have hβ := hR.2.2.2.1
  have hγ := hR.2.2.2.2.1
  have hrate : 0 < boundaryRateTo R τ η i := by
    simp only [boundaryRateTo, η, hi, Bool.not_true, ite_true, hlast]
    split_ifs <;> positivity
  have hbulk : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, bulkRateTo q τ η i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => bulkRateTo_nonneg hR.1 τ η i j
  exact add_pos_of_nonneg_of_pos hbulk (hrate.trans_le hsum)

private theorem conj_treeWeight {N : ℕ} (q : ℝ) (R : BoundaryRates ℝ)
    (τ : Configuration N) :
    starRingEnd ℂ (treeWeight (q : ℂ) (complexRates R) τ) =
      treeWeight (q : ℂ) (complexRates R) τ := by
  classical
  simp only [treeWeight, map_sum, map_prod, map_zero, conj_ite, conj_asepGenerator]

private theorem conj_treeNormalizer (N : ℕ) (q : ℝ) (R : BoundaryRates ℝ) :
    starRingEnd ℂ (treeNormalizer N (q : ℂ) (complexRates R)) =
      treeNormalizer N (q : ℂ) (complexRates R) := by
  simp [treeNormalizer, map_sum, conj_treeWeight]

theorem ofReal_treeWeight_re {N : ℕ} (q : ℝ) (R : BoundaryRates ℝ) (τ : Configuration N) :
    ((treeWeight (q : ℂ) (complexRates R) τ).re : ℂ) =
      treeWeight (q : ℂ) (complexRates R) τ :=
  Complex.conj_eq_iff_re.mp (conj_treeWeight q R τ)

theorem ofReal_treeNormalizer_re (N : ℕ) (q : ℝ) (R : BoundaryRates ℝ) :
    ((treeNormalizer N (q : ℂ) (complexRates R)).re : ℂ) =
      treeNormalizer N (q : ℂ) (complexRates R) :=
  Complex.conj_eq_iff_re.mp (conj_treeNormalizer N q R)

theorem ofReal_asepMass {N : ℕ} (q : ℝ) (R : BoundaryRates ℝ) (τ : Configuration N) :
    (asepMass q R τ : ℂ) =
      treeWeight (q : ℂ) (complexRates R) τ / treeNormalizer N (q : ℂ) (complexRates R) := by
  unfold asepMass
  apply Complex.conj_eq_iff_re.mp
  rw [map_div₀, conj_treeWeight, conj_treeNormalizer]

theorem stationaryHeightTransform_eq_continuedTransferRatio {N d : ℕ} (q : ℝ)
    (R : BoundaryRates ℝ) (k : Fin (d + 1) → ℕ) (s : Fin d → ℂ) :
    stationaryHeightTransform (N := N) q R k s =
      continuedTransferRatio (N := N) q (complexRates R) k s := by
  simp only [stationaryHeightTransform, continuedTransferRatio, ofReal_asepMass, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro τ _
  ring

end KPZJT
