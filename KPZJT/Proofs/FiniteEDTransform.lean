import KPZJT.Proofs.FiniteEDPath
import KPZJT.Claims.FiniteLimit
import Mathlib.Analysis.Analytic.Uniqueness

open Set Filter
open scoped BigOperators Topology

namespace KPZJT

theorem sum_signed_eq_discreteHeight {N : ℕ} (τ : Configuration N) {k : ℕ} (hk : k ≤ N) :
    (∑ i : Fin N, if i.val < k then (if τ i then (1:ℤ) else -1) else 0) = discreteHeight τ k := by
  induction N generalizing k with
  | zero => have hk' : k = 0 := Nat.eq_zero_of_le_zero hk; subst k; simp [discreteHeight,occupation]
  | succ N ih =>
    cases k with
    | zero => simp [discreteHeight,occupation]
    | succ k =>
      let tail : Configuration N := fun i => τ i.succ
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.zero_lt_succ, ite_true, Fin.val_succ, Nat.add_lt_add_iff_right]
      rw [show (∑ j : Fin N, if j.val < k then (if τ j.succ then (1:ℤ) else -1) else 0) =
        discreteHeight tail k from ih tail (Nat.le_of_succ_le_succ hk)]
      have hocc : occupation τ (k+1) = (if τ 0 = true then 1 else 0) + occupation tail k := by
        rw [occupation,Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.zero_lt_succ,true_and,Fin.val_succ,Nat.add_lt_add_iff_right]
        rfl
      simp only [discreteHeight,hocc]
      cases τ 0 <;> simp <;> omega

theorem walkS_add_walkS'_eq_height {N : ℕ} (τ c : Configuration N) {k : ℕ} (hk : k ≤ N) :
    walkS (edEncode τ c) k + walkS' (edEncode τ c) k = discreteHeight τ k := by
  rw [walkS,walkS',← Finset.sum_add_distrib, ← sum_signed_eq_discreteHeight τ hk]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < k
  · simp only [hi,ite_true,edEncode]
    generalize hτ : τ i = j
    generalize hc : c i = b
    cases j <;> cases b <;> rfl
  · simp [hi]

theorem meshIndex_le {L : ℝ} {N d : ℕ} (hL : 0 < L) (p : Partition L d)
    (i : Fin (d+1)) : meshIndex p N i ≤ N := by
  have h₀ : 0 ≤ p.x i := p.left ▸ p.strictMono.monotone (Fin.zero_le i)
  have h₁ : p.x i ≤ L := (p.strictMono.monotone (Fin.le_last i)).trans_eq p.right
  have hn : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  unfold meshIndex
  have h := (Nat.floor_le (div_nonneg (mul_nonneg hn h₀) hL.le)).trans
    (div_le_iff₀ hL |>.mpr (mul_le_mul_of_nonneg_left h₁ hn))
  exact_mod_cast h

private theorem walkMeshHeight_eq_stepHeight {L : ℝ} {N d : ℕ} (hL : 0 < L) (p : Partition L d)
    (τ c : Configuration N) (i : Fin (d+1)) :
    walkMeshHeight L (edEncode τ c) (meshIndex p N i) = stepHeight L τ (p.x i) := by
  simp only [walkMeshHeight,stepHeight, ← Int.cast_add]
  rw [walkS_add_walkS'_eq_height τ c (meshIndex_le hL p i)]
  rfl

private noncomputable def edScale {L : ℝ} (N : ℕ) (u v : ℝ) : ℂ :=
  (epsilonN L N : ℂ) * positiveComplexPow ((N : ℝ) / L) ((u : ℂ) + v) /
    ((4 : ℂ)^N * qGamma (qN L N) ((u : ℂ)+v))

set_option maxHeartbeats 600000 in
private theorem asepFiniteNumerator_eq_edWeight {L : ℝ} {N d : ℕ} (hL : 0 < L) (hN : 0 < N)
    (p : Partition L d) {u v : ℝ} (hs : 0 < u+v) (lam : Fin d → ℂ) :
    asepFiniteNumerator p N u v lam = edScale (L := L) N u v *
      (dehpNormalizer N (edWeight (qN L N) ((qN L N)^u) ((qN L N)^v)) *
        scaledStepTransform p N u v lam) := by
  let q := qN L N
  let a := q^u
  let b := q^v
  let s := (u : ℂ)+v
  let W := edWeight q a b
  let Φ (τ : Configuration N) : ℂ := Complex.exp (∑ i,
    lam i * ((stepHeight L τ (p.x i.succ) - stepHeight L τ (p.x i.castSucc) : ℝ) : ℂ))
  have hq : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := (scaledRoots_physical (u := u) (v := v) hL hN zero_lt_one zero_lt_one).2.1
  have ha : 0 < a := Real.rpow_pos_of_pos hq _
  have hb : 0 < b := Real.rpow_pos_of_pos hq _
  have hab : a*b < 1 := (Real.rpow_add hq u v) ▸ Real.rpow_lt_one hq.le hq₁ hs
  have hsC : 0 < s.re := by simpa [s] using hs
  have hstat : dehpNormalizer N W * scaledStepTransform p N u v lam =
      ∑ τ : Configuration N, W (List.ofFn τ) * Φ τ := by
    rw [scaledStepTransform,Finset.mul_sum,scaledRates_eq_edRates hL hN]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    change dehpNormalizer N W * ((asepMass q (edRates q a b) τ : ℂ) * Φ τ) =
      edWeight q a b (List.ofFn τ) * Φ τ
    rw [edWeight_stationary hN hq.le hq₁ ha hb hab, mul_assoc]
  rw [hstat]
  let Ψ (ω : ASEPWalk N) : ℂ := Complex.exp (∑ i,
    lam i * ((walkMeshHeight L ω (meshIndex p N i.succ) -
      walkMeshHeight L ω (meshIndex p N i.castSucc) : ℝ) : ℂ))
  let J (ω : ASEPWalk N) : ℂ :=
    positiveComplexPow q (-s*(walkMinimum ω : ℂ) + (v:ℂ)*(walkS ω N : ℂ)) *
      walkMellinSum q (walkPole q ω) s
  have hΨ (τ c : Configuration N) : Ψ (edEncode τ c) = Φ τ := by
    simp only [Ψ,Φ,walkMeshHeight_eq_stepHeight hL p]
  have hW (τ : Configuration N) : W (List.ofFn τ) = ∑ c : Configuration N, J (edEncode τ c) := by
    change edWeight q a b (List.ofFn τ) = _
    rw [edWeight_eq_pathSum hq.le hq₁.le hb.ne' (mul_nonneg ha.le hb.le) hab]
    exact Finset.sum_congr rfl fun c _ => edPath_tsum_eq_mellin hq hq₁ hs _
  have htotal : (∑ ω : ASEPWalk N, J ω * Ψ ω) =
      ∑ τ : Configuration N, W (List.ofFn τ) * Φ τ := by
    rw [← (edEncodeEquiv N).sum_comp (fun ω => J ω * Ψ ω), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    change (∑ c : Configuration N, J (edEncode τ c) * Ψ (edEncode τ c)) = _
    simp only [hΨ,← Finset.sum_mul,hW]
  have hmel (ω : ASEPWalk N) : positiveComplexPow q (-s*(walkMinimum ω : ℂ) + (v:ℂ)*(walkS ω N : ℂ)) *
      regularizedQMellin q (walkPole q ω) s * Ψ ω = J ω * Ψ ω / qGamma q s := by
    rw [regularizedQMellin_eq_walkMellinSum_div_qGamma hq hq₁ _ hsC]
    simp only [J,div_eq_mul_inv]
    ring
  change (epsilonN L N : ℂ) * positiveComplexPow ((N:ℝ)/L) s *
    (∑ ω : ASEPWalk N, positiveComplexPow q (-s*(walkMinimum ω : ℂ)+(v:ℂ)*(walkS ω N : ℂ)) *
      regularizedQMellin q (walkPole q ω) s * Ψ ω) / (4:ℂ)^N = _
  simp only [hmel, ←Finset.sum_div,htotal,edScale]
  simp only [s,div_eq_mul_inv,mul_inv_rev]
  ring

theorem asepFiniteNumerator_factor_of_sum_pos {L : ℝ} {N d : ℕ} (hL : 0 < L) (hN : 0 < N)
    (p : Partition L d) {u v : ℝ} (hs : 0 < u+v) (lam : Fin d → ℂ) :
    scaledStepTransform p N u v lam * asepFiniteNumerator (oneBlock L hL) N u v 0 =
      asepFiniteNumerator p N u v lam := by
  have hR : physicalRates (qN L N) (scaledRates L N u v 1 1) :=
    rootRates_physical (scaledRoots_physical hL hN zero_lt_one zero_lt_one)
  have hzero : scaledStepTransform (oneBlock L hL) N u v 0 = 1 := by
    simp only [scaledStepTransform,Pi.zero_apply,zero_mul,Finset.sum_const_zero,Complex.exp_zero,mul_one,
      ← Complex.ofReal_sum, sum_asepMass_eq_one hR,Complex.ofReal_one]
  rw [asepFiniteNumerator_eq_edWeight hL hN p hs,asepFiniteNumerator_eq_edWeight hL hN (oneBlock L hL) hs,hzero]
  ring

end KPZJT
