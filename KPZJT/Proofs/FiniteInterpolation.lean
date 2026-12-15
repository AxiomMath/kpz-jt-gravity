import KPZJT.Proofs.FiniteEDTransform
import KPZJT.Proofs.Increments

open Set
open scoped BigOperators

namespace KPZJT

private theorem natFloor_le_of_le {x : ℝ} {N : ℕ} (hx : 0 ≤ x) (hN : x ≤ N) : ⌊x⌋₊ ≤ N := by
  exact_mod_cast ((Nat.floor_le hx).trans hN)

theorem signed_sum_real {N k : ℕ} (τ : Configuration N) (hk : k ≤ N) :
    (discreteHeight τ k : ℝ) = ∑ i : Fin N, if i.val < k then (if τ i then (1:ℝ) else -1) else 0 := by
  rw [← sum_signed_eq_discreteHeight τ hk,Int.cast_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs <;> norm_num

theorem abs_interpolatedHeight_sub_floor {L : ℝ} {N : ℕ} (τ : Configuration N)
    (t : unitInterval) :
    |interpolatedHeight L τ t - (epsilonN L N/2)*((discreteHeight τ ⌊(N:ℝ)*(t:ℝ)⌋₊ : ℤ):ℝ)| ≤ epsilonN L N/2 := by
  let x := (N:ℝ)*(t:ℝ)
  let k := ⌊x⌋₊
  have hx : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) t.2.1
  have hxN : x ≤ N := mul_le_of_le_one_right (Nat.cast_nonneg _) t.2.2
  have hk : k ≤ N := natFloor_le_of_le hx hxN
  have hkx : (k:ℝ) ≤ x := Nat.floor_le hx
  have hxk : x < (k:ℝ)+1 := Nat.lt_floor_add_one _
  let χ (i : Fin N) : ℝ := if τ i then 1 else -1
  let R (i : Fin N) : ℝ := χ i * min 1 (max 0 (x-i.val)) - if i.val < k then χ i else 0
  have hR (i : Fin N) : |R i| ≤ 1 := by
    have he (y : ℝ) : |χ i * y| = |y| := by cases h : τ i <;> simp [χ,h]
    rcases lt_trichotomy i.val k with h|h|h
    · have hix : 1 ≤ x-(i.val:ℝ) := by
        linarith only [hkx,(show (i.val:ℝ)+1 ≤ (k:ℝ) from by exact_mod_cast h)]
      simp [R,h,min_eq_left (hix.trans (le_max_right ..))]
    · simp only [R]
      rw [ite_eq_right (not_lt.mpr h.ge),sub_zero,he,abs_of_nonneg (le_min zero_le_one (le_max_left ..))]
      exact min_le_left ..
    · have hix : x-(i.val:ℝ) ≤ 0 := by
        linarith only [hxk,(show (k:ℝ)+1 ≤ (i.val:ℝ) from by exact_mod_cast h)]
      simp [R,not_lt.mpr h.le,max_eq_left hix]
  have hRzero (i : Fin N) (hi : i.val ≠ k) : R i = 0 := by
    rcases lt_or_gt_of_ne hi with h|h
    · have hix : 1 ≤ x-(i.val:ℝ) := by
        linarith only [hkx,(show (i.val:ℝ)+1 ≤ (k:ℝ) from by exact_mod_cast h)]
      simp [R,h,min_eq_left (hix.trans (le_max_right ..))]
    · have hix : x-(i.val:ℝ) ≤ 0 := by
        linarith only [hxk,(show (k:ℝ)+1 ≤ (i.val:ℝ) from by exact_mod_cast h)]
      simp [R,not_lt.mpr h.le,max_eq_left hix]
  have hsum : |∑ i, R i| ≤ 1 := by
    rcases hk.eq_or_lt with he|hlt
    · have hz : ∑ i, R i = 0 := Finset.sum_eq_zero (fun i _ => hRzero i (by omega))
      rw [hz,abs_zero]; norm_num
    · let i : Fin N := ⟨k,hlt⟩
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
        (fun j _ hj => hRzero j (fun hh => hj (Fin.ext hh)))]
      exact hR i
  have hε : 0 ≤ epsilonN L N/2 := by unfold epsilonN;positivity
  change |(epsilonN L N/2)*(∑ i : Fin N, χ i * min 1 (max 0 (x-i.val))) -
    (epsilonN L N/2)*(discreteHeight τ k:ℝ)| ≤ _
  rw [signed_sum_real τ hk,← mul_sub,← Finset.sum_sub_distrib,abs_mul,abs_of_nonneg hε]
  exact mul_le_of_le_one_right hε hsum

theorem abs_interpolatedHeight_sub_step {L : ℝ} {N d : ℕ} (hL : 0 < L) (τ : Configuration N)
    (p : Partition L d) (i : Fin (d+1)) :
    |interpolatedHeight L τ (p.unitPoint i) - stepHeight L τ (p.x i)| ≤ epsilonN L N/2 := by
  have h := abs_interpolatedHeight_sub_floor (L := L) τ (p.unitPoint i)
  rwa [p.unitPoint_val hL,← mul_div_assoc] at h

end KPZJT
