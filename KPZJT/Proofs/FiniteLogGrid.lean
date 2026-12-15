import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Set Filter MeasureTheory
open scoped Topology

namespace KPZJT

noncomputable def logGrid (h A y : ℝ) : ℝ := A - h*(⌊(A-y)/h⌋₊:ℝ)

def logCell (h A : ℝ) (k : ℕ) : Set ℝ := Ioc (A-h*(k+1:ℕ)) (A-h*k)

theorem logGrid_measurable (h A : ℝ) : Measurable (logGrid h A) := by
  unfold logGrid
  exact measurable_const.sub (measurable_const.mul
    ((Measurable.of_discrete (f := fun n : ℕ => (n:ℝ))).comp ((measurable_const.sub measurable_id).div_const h).nat_floor))

theorem logGrid_between {h A y : ℝ} (hh : 0 < h) (hy : y ≤ A) :
    y ≤ logGrid h A y ∧ logGrid h A y < y+h := by
  let v := (A-y)/h
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hy) hh.le
  have hf := Nat.floor_le hv
  have hc := Nat.lt_floor_add_one v
  have h₀ := (le_div_iff₀ hh).mp hf
  have h₁ := (div_lt_iff₀ hh).mp hc
  unfold logGrid
  change y ≤ A-h*(⌊v⌋₊:ℝ) ∧ A-h*(⌊v⌋₊:ℝ) < y+h
  constructor <;> nlinarith only [h₀,h₁]

private theorem logGrid_on_cell {h A y : ℝ} (hh : 0 < h) {k : ℕ} (hy : y ∈ logCell h A k) :
    logGrid h A y = A-h*k := by
  have h₀ : (k:ℝ) ≤ (A-y)/h := (le_div_iff₀ hh).mpr (by
    have hz := hy.2
    nlinarith only [hz])
  have h₁ : (A-y)/h < (k:ℝ)+1 := (div_lt_iff₀ hh).mpr (by
    have hz := hy.1
    simp only [Nat.cast_succ] at hz
    nlinarith only [hz])
  rw [logGrid, (Nat.floor_eq_iff (Nat.cast_nonneg (α := ℝ) k |>.trans h₀)).2 ⟨h₀,h₁⟩]

theorem iUnion_logCell {h A : ℝ} (hh : 0 < h) : ⋃ k : ℕ, logCell h A k = Iic A := by
  ext y
  simp only [mem_iUnion,mem_Iic]
  constructor
  · rintro ⟨k,h⟩
    exact h.2.trans (sub_le_self _ (by positivity))
  · intro hy
    let k := ⌊(A-y)/h⌋₊
    have hk : logGrid h A y = A-h*k := rfl
    obtain ⟨h₀,h₁⟩ := logGrid_between hh hy
    rw [hk] at h₀ h₁
    refine ⟨k,?_⟩
    have he := h₁
    change A - h * ((k+1:ℕ):ℝ) < y ∧ y ≤ A-h*k
    exact ⟨by rw [Nat.cast_succ]; nlinarith only [he],h₀⟩

theorem logCell_disjoint {h A : ℝ} (hh : 0 < h) : Pairwise (fun i j => Disjoint (logCell h A i) (logCell h A j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro y hi hj
  have e := (logGrid_on_cell hh hi).symm.trans (logGrid_on_cell hh hj)
  apply hij
  exact_mod_cast (mul_left_cancel₀ hh.ne' (sub_right_inj.mp e))

theorem logGrid_tendsto {h A : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hlim : Tendsto h atTop (𝓝 0)) (hA : Tendsto A atTop atTop) (y : ℝ) :
    Tendsto (fun n => logGrid (h n) (A n) y) atTop (𝓝 y) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hlim.const_add y) ?_ ?_
  · exact (hA.eventually_ge_atTop y).mono fun n hn => (logGrid_between (hh n) hn).1
  · exact (hA.eventually_ge_atTop y).mono fun n hn => (logGrid_between (hh n) hn).2.le

theorem integral_logGrid {h A : ℝ} (hh : 0 < h) (f : ℝ → ℂ)
    (hi : IntegrableOn (fun y => f (logGrid h A y)) (Iic A)) :
    ∫ y in Iic A, f (logGrid h A y) = (h:ℂ) * ∑' k : ℕ, f (A-h*k) := by
  rw [← iUnion_logCell hh] at hi ⊢
  rw [integral_iUnion (s := logCell h A) (fun _ => measurableSet_Ioc) (logCell_disjoint hh) hi, ← tsum_mul_left]
  apply tsum_congr
  intro k
  have heq : EqOn (fun y => f (logGrid h A y)) (fun _ => f (A-h*k)) (logCell h A k) :=
    fun _ hy => congrArg f (logGrid_on_cell hh hy)
  rw [setIntegral_congr_fun (s := logCell h A k) measurableSet_Ioc heq, setIntegral_const, Complex.real_smul]
  have hm : volume.real (logCell h A k) = h := by
    rw [Measure.real,logCell,Real.volume_Ioc,ENNReal.toReal_ofReal]
    · simp only [Nat.cast_succ]; ring
    · simp only [Nat.cast_succ]; linarith
  rw [hm]

theorem Gamma_eq_integral_exp {s : ℂ} (hs : 0 < s.re) :
    Complex.Gamma s = ∫ y : ℝ, Complex.exp (s*(y:ℂ) - (Real.exp y : ℂ)) := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, ← integral_comp_exp]
  apply integral_congr_ae
  filter_upwards with y
  rw [Complex.real_smul, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos y).ne'),
    ← Complex.ofReal_log (Real.exp_nonneg y), Real.log_exp,Complex.ofReal_exp,Complex.ofReal_exp,
    ← Complex.exp_add, ← Complex.exp_add,Complex.ofReal_neg]
  congr 1
  rw [Complex.ofReal_exp]
  ring

end KPZJT
