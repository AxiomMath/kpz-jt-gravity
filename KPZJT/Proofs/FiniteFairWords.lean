import KPZJT.Defs.Finite
import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace KPZJT

noncomputable def fairWords (N : ℕ) : Measure (Configuration N) := uniformOn univ

instance isProbabilityMeasure_fairWords (N : ℕ) : IsProbabilityMeasure (fairWords N) := by
  unfold fairWords
  infer_instance

theorem integral_uniform_fintype {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : α → E) :
    (∫ x, f x ∂(uniformOn (univ : Set α))) = ((Fintype.card α:ℝ)⁻¹) • ∑ x, f x := by
  rw [integral_fintype Integrable.of_finite,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Measure.real,uniformOn_univ,Measure.count_singleton,one_div,ENNReal.toReal_inv,ENNReal.toReal_natCast]

theorem uniform_univ_equiv {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (e : α ≃ β) : MeasurePreserving e (uniformOn (univ : Set α)) (uniformOn (univ : Set β)) := by
  have hm : Measurable e := Measurable.of_discrete
  refine ⟨hm,Measure.ext_of_singleton (fun b => ?_)⟩
  have he : e ⁻¹' {b} = {e.symm b} := by
    ext a
    change e a = b ↔ a = e.symm b
    exact e.eq_symm_apply.symm
  rw [Measure.map_apply hm (measurableSet_singleton b),he,
    uniformOn_univ,uniformOn_univ,Measure.count_singleton,Measure.count_singleton,Fintype.card_congr e]

theorem uniform_univ_prod {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α] [MeasurableSingletonClass β] :
    uniformOn (univ : Set (α × β)) = (uniformOn (univ : Set α)).prod (uniformOn (univ : Set β)) := by
  apply Measure.ext_of_singleton
  intro x
  obtain ⟨a,b⟩ := x
  rw [uniformOn_univ,Measure.count_singleton,Fintype.card_prod,Nat.cast_mul, ← singleton_prod_singleton,
    Measure.prod_prod,uniformOn_univ,uniformOn_univ,Measure.count_singleton,Measure.count_singleton]
  have hα : (Fintype.card α:ℝ≥0∞) ≠ 0 := by positivity
  have hβ : (Fintype.card β:ℝ≥0∞) ≠ 0 := by positivity
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  simp [ENNReal.toReal_mul,div_eq_mul_inv,mul_inv_rev,mul_comm]

theorem fairWords_pi (N : ℕ) : fairWords N = Measure.pi fun _ : Fin N => uniformOn (univ : Set Bool) := by
  unfold fairWords
  rw [← uniformOn_pi (f := fun _ : Fin N => (univ : Set Bool))]
  congr 1
  ext x
  simp

def spin (x : Bool) : ℝ := if x then 1 else -1

def spinSum {N : ℕ} (τ : Configuration N) (k : ℕ) : ℝ :=
  ∑ i : Fin N, if i.val < k then spin (τ i) else 0

@[simp] theorem spinSum_zero {N : ℕ} (τ : Configuration N) : spinSum τ 0 = 0 := by simp [spinSum]

theorem spinSum_end {N : ℕ} (τ : Configuration N) : spinSum τ N = ∑ i, spin (τ i) := by
  simp only [spinSum,Fin.isLt,ite_true]

theorem spinSum_opp {N : ℕ} (τ : Configuration N) (k : ℕ) :
    spinSum (fun i => !τ i) k = -spinSum τ k := by
  rw [spinSum,spinSum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hi : i.val < k <;> cases hτ : τ i <;> simp [hi,spin]

def joinWords (m k : ℕ) : Configuration m × Configuration k ≃ Configuration (m+k) where
  toFun x := Fin.addCases x.1 x.2
  invFun τ := (fun i => τ (i.castAdd k),fun i => τ (i.natAdd m))
  left_inv := by intro x; ext <;> simp
  right_inv := by
    intro τ
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

theorem fairWords_join (m k : ℕ) : MeasurePreserving (joinWords m k)
    ((fairWords m).prod (fairWords k)) (fairWords (m+k)) := by
  rw [fairWords,fairWords,← uniform_univ_prod]
  exact uniform_univ_equiv _

theorem spinSum_join_pre {m k : ℕ} (τ : Configuration m) (η : Configuration k) {j : ℕ} (hj : j ≤ m) :
    spinSum (joinWords m k (τ,η)) j = spinSum τ j := by
  rw [spinSum, Fin.sum_univ_add,spinSum]
  have ht (i : Fin k) : ¬ (i.natAdd m).val < j := by simp only [Fin.val_natAdd]; omega
  simp only [ht,ite_false,Finset.sum_const_zero,add_zero,joinWords,Equiv.coe_fn_mk,
    Fin.addCases_left,Fin.val_castAdd]

theorem spinSum_join_post {m k : ℕ} (τ : Configuration m) (η : Configuration k) (j : ℕ) :
    spinSum (joinWords m k (τ,η)) (m+j) = spinSum τ m + spinSum η j := by
  rw [spinSum,Fin.sum_univ_add,spinSum_end,spinSum]
  have h (i : Fin m) : i.val < m+j := i.isLt.trans_le (Nat.le_add_right _ _)
  simp only [joinWords,Equiv.coe_fn_mk,Fin.addCases_left,Fin.addCases_right,Fin.val_castAdd,
    Fin.val_natAdd,h,ite_true,Nat.add_lt_add_iff_left]

theorem spinSum_join_end {m k : ℕ} (τ : Configuration m) (η : Configuration k) :
    spinSum (joinWords m k (τ,η)) (m+k) = spinSum τ m + spinSum η k := by
  simp only [spinSum_end,Fin.sum_univ_add,joinWords,Equiv.coe_fn_mk,Fin.addCases_left,Fin.addCases_right]

theorem fairWords_exp_sum (N : ℕ) (θ : Fin N → ℝ) :
    (∫ τ, Real.exp (∑ i, θ i * spin (τ i)) ∂fairWords N) = ∏ i, Real.cosh (θ i) := by
  simp only [fairWords_pi,Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun i b => Real.exp (θ i * spin b))]
  apply Finset.prod_congr rfl
  intro i _
  rw [integral_uniform_fintype,Fintype.card_bool,Fintype.sum_bool,Real.cosh_eq]
  simp [spin,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem fairWords_exp_spinSum (N : ℕ) (θ : ℝ) :
    (∫ τ, Real.exp (θ*spinSum τ N) ∂fairWords N) = (Real.cosh θ)^N := by
  simp only [spinSum_end,Finset.mul_sum]
  rw [fairWords_exp_sum,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem fairWords_exp_spinSum_le (N : ℕ) (θ : ℝ) :
    (∫ τ, Real.exp (θ*spinSum τ N) ∂fairWords N) ≤ Real.exp ((N:ℝ)*θ^2/2) := by
  rw [fairWords_exp_spinSum,show (N:ℝ)*θ^2/2 = (N:ℝ)*(θ^2/2) by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq θ) N

end KPZJT
