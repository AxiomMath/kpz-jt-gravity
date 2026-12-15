import KPZJT.Proofs.RobinAction
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


variable {T l r A B : ℝ} {f g : ℝ → ℝ}

def Spent (T : ℝ) (f : ℝ → ℝ) (A : ℝ) := Integrable f ∧ T * (∫ s, f s) ≤ A

theorem Spent.add (hf : Spent T f A) (hg : Spent T g B) :
    Spent T (fun t => f t + g t) (A+B) := by
  refine ⟨hf.1.add hg.1,?_⟩
  rw [integral_add hf.1 hg.1,mul_add]
  exact add_le_add hf.2 hg.2

theorem Spent.mul (hf : Spent T f A) {C : ℝ} (hc : 0 ≤ C) :
    Spent T (fun t => C * f t) (C*A) := by
  refine ⟨hf.1.const_mul _,?_⟩
  rw [integral_const_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hf.2 hc

def back (T l r : ℝ) (g : ℝ → ℝ) : ℝ → ℝ :=
  (Ioo l r).indicator fun s => g (T*(r-s))

theorem back_of_mem (T : ℝ) (g : ℝ → ℝ) {s : ℝ} (hs : s ∈ Ioo l r) :
    back T l r g s = g (T*(r-s)) := indicator_of_mem hs _

theorem back_off (T : ℝ) (g : ℝ → ℝ) {s : ℝ} (hs : s ∉ Ioo l r) :
    back T l r g s = 0 := indicator_of_notMem hs _

theorem back_spent (hT : 0 < T) (hl : l ≤ r) (hA : 0 ≤ A)
    (hg : 0 < T*(r-l) → Integrable g (dt (T*(r-l))) ∧ (∫ z, g z ∂dt (T*(r-l))) ≤ A) :
    Spent T (back T l r g) A := by
  rcases hl.eq_or_lt with rfl|hlt
  · simpa [Spent,back] using hA
  have hp := mul_pos hT (sub_pos.mpr hlt)
  obtain ⟨hi,hb⟩ := hg hp
  have hi' := ((ii_dt hp _).mpr hi).comp_mul_left (c := T)
  rw [zero_div,mul_div_cancel_left₀ _ hT.ne'] at hi'
  have hj := hi'.symm.comp_sub_left r
  rw [sub_sub_cancel,sub_zero] at hj
  refine ⟨(integrable_indicator_iff measurableSet_Ioo).mpr
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hl).mp hj),?_⟩
  rw [back,integral_indicator measurableSet_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hl,
    intervalIntegral.integral_comp_sub_left (fun t => g (T*t)),sub_self,
    intervalIntegral.integral_comp_mul_left g hT.ne',mul_zero,int_dt hp,smul_eq_mul,
    mul_inv_cancel_left₀ hT.ne']
  exact hb

theorem ae_avoid (r : ℝ) : ∀ᵐ t : ℝ, t ≠ r := by
  rw [ae_iff]
  simp

end KPZJT.Robin
