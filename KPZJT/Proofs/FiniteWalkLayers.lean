import KPZJT.Proofs.FiniteWalkUniform
import KPZJT.Proofs.FiniteInterpolation
import KPZJT.Proofs.FiniteFairWords

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace KPZJT

private def mixWords {N : ℕ} (a b : Configuration N) : Configuration N :=
  fun i => Bool.xor (a i) (b i)

private theorem mixWords_involutive {N : ℕ} (a : Configuration N) : Function.Involutive (mixWords a) := by
  intro b
  funext i
  simp only [mixWords]
  cases a i <;> cases b i <;> rfl

private def layerChoices (N : ℕ) : Configuration N × Configuration N ≃ Configuration N × Configuration N where
  toFun p := (p.1,mixWords p.1 p.2)
  invFun p := (p.1,mixWords p.1 p.2)
  left_inv := fun p => Prod.ext rfl (mixWords_involutive p.1 p.2)
  right_inv := fun p => Prod.ext rfl (mixWords_involutive p.1 p.2)

noncomputable def layerEncode (N : ℕ) : Configuration N × Configuration N ≃ ASEPWalk N :=
  (layerChoices N).trans (edEncodeEquiv N)

theorem layerEncode_preserving (N : ℕ) : MeasurePreserving (layerEncode N)
    ((fairWords N).prod (fairWords N)) (uniformOn univ) := by
  simp only [fairWords,← uniform_univ_prod]
  exact uniform_univ_equiv _

theorem sum_layerEncode_second {E : Type*} [AddCommMonoid E] {N : ℕ}
    (F : ASEPWalk N → E) (τ : Configuration N) :
    (∑ η : Configuration N, F (layerEncode N (τ,η))) = ∑ η : Configuration N, F (edEncode τ η) := by
  let e : Equiv.Perm (Configuration N) := (mixWords_involutive τ).toPerm _
  exact Equiv.sum_comp e (fun η => F (edEncode τ η))

theorem discreteHeight_gap {N : ℕ} (a b : Configuration N) {k : ℕ} (hk : k ≤ N) :
    discreteHeight a k - discreteHeight b k = 2*walkS (layerEncode N (a,b)) k := by
  rw [← sum_signed_eq_discreteHeight a hk,← sum_signed_eq_discreteHeight b hk,
    ← Finset.sum_sub_distrib,walkS,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < k
  · simp only [hi,ite_true,layerEncode,Equiv.trans_apply,layerChoices,edEncodeEquiv,
      Equiv.coe_fn_mk,edEncode,mixWords]
    generalize a i = x
    generalize b i = y
    cases x <;> cases y <;> rfl
  · simp [hi]

noncomputable def walkGridPoint (N k : ℕ) : unitInterval := unitPosition N k

theorem walkGridPoint_val {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) :
    (walkGridPoint N k:ℝ) = (k:ℝ)/N := by
  change max 0 (min 1 (((k:ℕ):ℝ)/((N:ℕ):ℝ))) = _
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hk' : (k:ℝ) ≤ N := by exact_mod_cast hk
  rw [min_eq_right ((div_le_one hN').2 hk'),max_eq_right (div_nonneg (Nat.cast_nonneg _) hN'.le)]

theorem interpolatedHeight_at_grid {L : ℝ} {N k : ℕ} (hN : 0 < N) (hk : k ≤ N)
    (τ : Configuration N) : interpolatedHeight L τ (walkGridPoint N k) =
      (epsilonN L N/2) * (discreteHeight τ k:ℝ) := by
  have hk' : (N:ℝ)*(walkGridPoint N k:ℝ) = k := by
    rw [walkGridPoint_val hN hk, mul_div_cancel₀ _ (by positivity)]
  change (epsilonN L N/2)*(∑ i : Fin N, (if τ i then (1:ℝ) else -1) *
      min 1 (max 0 ((N:ℝ)*(walkGridPoint N k:ℝ)-i.val))) = _
  rw [hk',← sum_signed_eq_discreteHeight τ hk,Int.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < k
  · have he : 1 ≤ (k:ℝ)-(i.val:ℝ) := by
      have h₀ : (i.val:ℝ)+1 ≤ k := by exact_mod_cast hi
      linarith
    simp [hi,min_eq_left (he.trans (le_max_right ..))]
  · have he : (k:ℝ)-(i.val:ℝ) ≤ 0 := sub_nonpos.mpr (by exact_mod_cast le_of_not_gt hi)
    simp [hi,max_eq_left he]

theorem gap_walkGridPoint {L : ℝ} {N k : ℕ} (hN : 0 < N) (hk : k ≤ N)
    (τ η : Configuration N) :
    gap (interpolatedHeight L τ,interpolatedHeight L η) (walkGridPoint N k) =
      epsilonN L N * (walkS (layerEncode N (τ,η)) k : ℝ) := by
  change interpolatedHeight L τ (walkGridPoint N k)-interpolatedHeight L η (walkGridPoint N k) = _
  rw [interpolatedHeight_at_grid hN hk,interpolatedHeight_at_grid hN hk,← mul_sub,← Int.cast_sub,
    discreteHeight_gap τ η hk]
  push_cast
  ring

theorem walkMeshHeight_first {L : ℝ} {N k : ℕ} (hk : k ≤ N) (τ η : Configuration N) :
    walkMeshHeight L (layerEncode N (τ,η)) k = (epsilonN L N/2)*(discreteHeight τ k:ℝ) := by
  change walkMeshHeight L (edEncode τ (mixWords τ η)) k = _
  simp only [walkMeshHeight,← Int.cast_add,walkS_add_walkS'_eq_height τ _ hk]

theorem walkRealPoles_sum_layerEncode {L : ℝ} {N : ℕ} (hN : 0 < N) (τ η : Configuration N) :
    Real.exp (-epsilonN L N * (walkMinimum (layerEncode N (τ,η)):ℝ)) *
      (walkRealPoles (qN L N) (layerEncode N (τ,η))).sum =
    ∑ i : Fin (N+1), Real.exp (-gap (interpolatedHeight L τ,interpolatedHeight L η) (walkGridPoint N i.val)) := by
  let ω := layerEncode N (τ,η)
  rw [walkRealPoles_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h₀ := walkMinimum_le ω i
  have he : (((walkS ω i.val-walkMinimum ω).toNat : ℕ):ℝ) =
      (walkS ω i.val:ℝ)-(walkMinimum ω:ℝ) := by exact_mod_cast (Int.toNat_of_nonneg (sub_nonneg.mpr h₀))
  rw [gap_walkGridPoint hN (Nat.le_of_lt_succ i.isLt), qN,← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  change -epsilonN L N*(walkMinimum ω:ℝ) + (((walkS ω i.val-walkMinimum ω).toNat : ℕ):ℝ)*
      (-epsilonN L N) = -(epsilonN L N*(walkS ω i.val:ℝ))
  rw [he]
  ring

end KPZJT
