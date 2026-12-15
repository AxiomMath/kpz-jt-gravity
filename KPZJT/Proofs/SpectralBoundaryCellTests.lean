module

public import KPZJT.Proofs.SpectralBoundaryPrincipal
import Mathlib.MeasureTheory.Group.MeasurableEquiv

public section

open Set Filter MeasureTheory Finset
open scoped Topology ENNReal BigOperators

namespace KPZJT

@[expose] noncomputable def testCellProjection (eps : ℝ) (f : ℝ × ℝ → ℂ) (a : ℕ × ℤ) : ℂ :=
  (eps : ℂ)⁻¹ * ∫ z in softEdgeCell eps a, f z

private theorem cell_next_preimage (eps : ℝ) (a : ℕ × ℤ) :
    (fun z : ℝ × ℝ => z + (eps,0)) ⁻¹' softEdgeCell eps (a.1+1,a.2) = softEdgeCell eps a := by
  have h₁ : (softEdgePoint eps (a.1+1,a.2)).1 = (softEdgePoint eps a).1 + eps := by
    simp only [softEdgePoint, Nat.cast_add, Nat.cast_one]
    ring
  have h₂ : (softEdgePoint eps (a.1+1,a.2)).2 = (softEdgePoint eps a).2 := rfl
  ext z
  simp only [Set.mem_preimage, softEdgeCell, mem_prod, Set.mem_Ico, h₁, h₂, Prod.fst_add,
    Prod.snd_add, add_zero, add_le_add_iff_right, add_lt_add_iff_right]

private theorem testCellProjection_shift (eps : ℝ) (f : ℝ × ℝ → ℂ) (a : ℕ × ℤ) :
    testCellProjection eps f (a.1+1,a.2) =
      testCellProjection eps (fun z => f (z+(eps,0))) a := by
  have he := (MeasurableEquiv.addRight (eps, (0 : ℝ))).measurableEmbedding
  have hp := measurePreserving_add_right (volume : Measure (ℝ × ℝ)) (eps,0)
  have h := hp.setIntegral_preimage_emb he f (softEdgeCell eps (a.1+1,a.2))
  rw [cell_next_preimage] at h
  exact congrArg (fun z : ℂ => (eps : ℂ)⁻¹*z) h.symm

private theorem testCellProjection_const_mul (eps : ℝ) (c : ℂ) (f : ℝ × ℝ → ℂ) (a : ℕ × ℤ) :
    testCellProjection eps (fun z => c*f z) a = c * testCellProjection eps f a := by
  rw [testCellProjection, integral_const_mul, testCellProjection]
  ring

private theorem rawDifference_continuous (eps : ℝ) {f : ℝ × ℝ → ℂ} (hf : Continuous f) :
    ∀ k : ℕ, Continuous ((fwdDiff (eps,0))^[k] f) := by
  intro k
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change Continuous (fun z => ((fwdDiff (eps,0))^[k] f) (z+(eps,0)) - ((fwdDiff (eps,0))^[k] f) z)
    exact (ih.comp (continuous_id.add continuous_const)).sub ih

private theorem testCellProjection_diff (eps : ℝ) {f : ℝ × ℝ → ℂ} (hf : Continuous f) :
    latticePhiDifference eps (testCellProjection eps f) =
      fun a => (eps : ℂ)⁻¹ * testCellProjection eps (fwdDiff (eps,0) f) a := by
  funext a
  have hs : IsCompact (closure (softEdgeCell eps a)) := by
    have hc : IsCompact (Icc (softEdgePoint eps a).1 ((softEdgePoint eps a).1+eps) ×ˢ
        Icc (softEdgePoint eps a).2 ((softEdgePoint eps a).2+eps)) := isCompact_Icc.prod isCompact_Icc
    refine hc.of_isClosed_subset isClosed_closure ?_
    exact closure_minimal (Set.prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)
      (isClosed_Icc.prod isClosed_Icc)
  have hInt {g : ℝ × ℝ → ℂ} (hg : Continuous g) : IntegrableOn g (softEdgeCell eps a) :=
    (hg.continuousOn.integrableOn_compact hs).mono_set subset_closure
  have hInt' : IntegrableOn (fun z => f (z+(eps,0))) (softEdgeCell eps a) :=
    hInt (hf.comp (continuous_id.add continuous_const))
  rw [latticePhiDifference, testCellProjection_shift]
  simp only [testCellProjection, fwdDiff, integral_sub hInt' (hInt hf)]
  ring

private theorem testCellProjection_iter_diff (eps : ℝ) {f : ℝ × ℝ → ℂ} (hf : Continuous f)
    (k : ℕ) (a : ℕ × ℤ) :
    ((latticePhiDifference eps)^[k] (testCellProjection eps f)) a =
      ((eps : ℂ)⁻¹)^k * testCellProjection eps ((fwdDiff (eps,0))^[k] f) a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [latticePhiDifference] at *
    simp only [ih, ← mul_sub, mul_div_assoc]
    change (eps : ℂ)⁻¹^k *
      latticePhiDifference eps (testCellProjection eps ((fwdDiff (eps,0))^[k] f)) a = _
    rw [testCellProjection_diff eps (rawDifference_continuous eps hf k), pow_succ]
    ring

private theorem rawDifference_slice (eps : ℝ) (f : ℝ × ℝ → ℂ) (k : ℕ) (z : ℝ × ℝ) :
    ((fwdDiff (eps,0))^[k] f) z = ((fwdDiff eps)^[k] (fun t => f (t,z.2))) z.1 := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', fwdDiff, ih, Prod.snd_add, Prod.fst_add, add_zero]

theorem norm_testCellProjection_differences (f : ℝ × ℝ → ℂ) (hf : f ∈ smoothExpSpace)
    (rho : ℝ) (hρ : 0 ≤ rho) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ eps : ℝ, 0 < eps → eps ≤ 1 →
      ∀ k ≤ M, ∀ a, ‖((latticePhiDifference eps)^[k] (testCellProjection eps f)) a‖ ≤
        eps*C*Real.exp (-rho*(|(softEdgePoint eps a).1|+|(softEdgePoint eps a).2|)) := by
  choose B hB hDf using fun k : ℕ => norm_mixedDerivative_weighted_pointwise hf rho hρ k 0
  let C := (∑ k ∈ range (M+1), B k) * Real.exp (rho*((M : ℝ)+2))
  have hC : 0 ≤ C := by
    exact mul_nonneg (Finset.sum_nonneg fun k _ => hB k) (Real.exp_pos _).le
  refine ⟨C, hC, fun eps he he₁ k hk a => ?_⟩
  let r := |(softEdgePoint eps a).1|+|(softEdgePoint eps a).2|
  have hraw (z : ℝ × ℝ) (hz : z ∈ softEdgeCell eps a) :
      ‖((fwdDiff (eps,0))^[k] f) z‖ ≤ eps^k*(C*Real.exp (-rho*r)) := by
    rw [rawDifference_slice]
    let F := fun j t => mixedDerivative j 0 f (t,z.2)
    change ‖((fwdDiff eps)^[k] (F 0)) z.1‖ ≤ _
    refine norm_fwdDiff_iter_le_of_derivative he.le k F (a := z.1) (b := z.1+(k : ℝ)*eps)
      (fun j _ t _ => mixedDerivative_hasDerivAt_fst hf.1 j 0 t z.2) ?_ z.1 le_rfl le_rfl
    intro t ht
    have h₁ := abs_add_le ((softEdgePoint eps a).1-t) t
    have h₂ := abs_add_le ((softEdgePoint eps a).2-z.2) z.2
    rw [sub_add_cancel] at h₁ h₂
    have h₁' : |(softEdgePoint eps a).1-t| ≤ (M : ℝ)+1 := by
      have H₁ := mul_le_mul_of_nonneg_left he₁ (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      have H₂ : (k : ℝ) ≤ M := Nat.cast_le.mpr hk
      exact abs_le.mpr ⟨by linarith [ht.2, hz.1.2], by linarith [ht.1, hz.1.1]⟩
    have h₂' : |(softEdgePoint eps a).2-z.2| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩
    have hR : r ≤ |t|+|z.2|+(M+2) := by dsimp [r]; linarith
    have he' : -rho*(|t|+|z.2|) ≤ rho*(M+2)+ -rho*r := by nlinarith [mul_le_mul_of_nonneg_left hR hρ]
    have H := Real.exp_le_exp.mpr he'
    rw [Real.exp_add] at H
    have hBk : B k ≤ ∑ j ∈ range (M+1), B j :=
      Finset.single_le_sum (f := B) (fun j _ => hB j) (mem_range.mpr (Nat.lt_succ_of_le hk))
    have hBs : 0 ≤ ∑ j ∈ range (M+1), B j := Finset.sum_nonneg fun j _ => hB j
    exact (hDf k (t,z.2)).trans (by
      simpa only [C, mul_assoc] using mul_le_mul hBk H (Real.exp_pos _).le hBs)
  rw [testCellProjection_iter_diff eps hf.1.continuous k a, norm_mul, norm_pow, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg he.le, testCellProjection, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg he.le]
  have hIntegral := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (f := (fwdDiff (eps,0))^[k] f) (s := softEdgeCell eps a)
    (by rw [volume_softEdgeCell]; simp) hraw
  rw [measureReal_def, volume_softEdgeCell, ENNReal.toReal_pow, ENNReal.toReal_ofReal he.le] at hIntegral
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hIntegral (by positivity))
    (by positivity)).trans_eq ?_
  rw [inv_pow]
  change (eps^k)⁻¹ * (eps⁻¹ * (eps^k * (C * Real.exp (-rho * r)) * eps^2)) =
    eps * C * Real.exp (-rho*r)
  field_simp [he.ne']

theorem norm_testCellProjection_masked_differences (f : ℝ × ℝ → ℂ) (hf : f ∈ smoothExpSpace)
    (rho : ℝ) (hρ : 0 ≤ rho) (M : ℕ) (mask : ℤ → ℂ) (hm : ∀ j, ‖mask j‖ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ eps : ℝ, 0 < eps → eps ≤ 1 →
      ∀ k ≤ M, ∀ a : ℕ × ℤ,
        ‖((latticePhiDifference eps)^[k] (fun b : ℕ × ℤ => mask b.2 * testCellProjection eps f b)) a‖ ≤
        eps*C*Real.exp (-rho*(|(softEdgePoint eps a).1|+|(softEdgePoint eps a).2|)) := by
  obtain ⟨C,hC,hP⟩ := norm_testCellProjection_differences f hf rho hρ M
  refine ⟨C,hC,fun eps he he₁ k hk a => ?_⟩
  have H (j : ℕ) (a : ℕ × ℤ) :
      ((latticePhiDifference eps)^[j] (fun b : ℕ × ℤ => mask b.2 * testCellProjection eps f b)) a =
        mask a.2 * ((latticePhiDifference eps)^[j] (testCellProjection eps f)) a := by
    induction j generalizing a with
    | zero => rfl
    | succ j ih =>
      simp only [Function.iterate_succ_apply', latticePhiDifference, ih]
      ring
  rw [H, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hm a.2)).trans (hP eps he he₁ k hk a)

end KPZJT
