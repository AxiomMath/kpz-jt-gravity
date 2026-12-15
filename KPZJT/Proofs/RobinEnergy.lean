import KPZJT.Proofs.RobinHolder
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KPZJT.Robin

variable {L t s T : ℝ}

theorem root_pow {x : ℝ} (hx : 0 < x) :
    Real.sqrt x * root4 x = x ^ (3/4:ℝ) := by
  rw [root4,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hx.le,← Real.rpow_add hx]
  norm_num

theorem pow_int {q : ℝ} (hq : -1 < q) (ht : 0 < t) :
    Integrable (fun r => r^q) (dt t) :=
  (ii_dt ht _).mp (intervalIntegral.intervalIntegrable_rpow' hq)

theorem sqrt_integral (ht : 0 < t) :
    ∫ r, r^(-(1/2):ℝ) ∂dt t = 2*Real.sqrt t := by
  rw [← int_dt ht,integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -(1/2))),
    show -(1/2:ℝ)+1=1/2 by norm_num,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,Real.sqrt_zero]
  ring

theorem K_energy (hL : 0 < L) (a b : ℝ) (ht : 0 < t) (hs : 0 < s) (x y : U) :
    ∫ z, K L a b t x z * K L a b s y z = K L a b (t+s) x y := by
  simp_rw [K_symm hL a b hs y]
  exact K_comp hL a b ht hs x y

theorem K_square (hL : 0 < L) (a b : ℝ) (ht : 0 < t) (x : U) :
    ∫ z, K L a b t x z ^ 2 = K L a b (2*t) x x := by
  simp_rw [sq,two_mul,K_energy hL a b ht ht]

theorem K_difference (hL : 0 < L) (a b : ℝ) (ht : 0 < t) (hs : 0 < s) (x y : U) :
    ∫ z, (K L a b t x z - K L a b s y z)^2 =
      K L a b (2*t) x x + K L a b (2*s) y y - 2 * K L a b (t+s) x y := by
  have hx := Regular.spatial (good_K hL a b).reg ht x
  have hy := Regular.spatial (good_K hL a b).reg hs y
  simp_rw [show ∀ x y : ℝ, (x-y)^2=x^2+y^2-2*(x*y) by intros; ring]
  rw [integral_sub,integral_add,integral_const_mul,K_energy hL a b ht hs,K_square hL a b ht,
    K_square hL a b hs] <;> apply intU <;> fun_prop

def pair (L a b d : ℝ) (x y : U) (r : ℝ) := K L a b (2*(r+d)) x y

def energy (L a b s : ℝ) (x y : U) (r : ℝ) :=
  ∫ z, (K L a b r x z - K L a b (r+s) y z)^2

theorem energy_eq (hL : 0 < L) (a b : ℝ) (ht : 0 < t) (hs : 0 ≤ s) (x y : U) :
    energy L a b s x y t = pair L a b 0 x x t + pair L a b s y y t -
      2 * pair L a b (s/2) x y t := by
  rw [energy,K_difference hL a b ht (by positivity)]
  simp only [pair,add_zero,show 2*(t+s/2) = t+(t+s) by ring]

theorem pair_bound (hL : 0 < L) (a b : ℝ) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ d, 0 ≤ d → ∀ t, 0 < t → t+d ≤ T → ∀ x y,
      ‖pair L a b d x y t‖ ≤ C * t^(-(1/2):ℝ) := by
  obtain ⟨C,hC,h⟩ := (good_K hL a b).bound (2*T) (by positivity)
  refine ⟨C,hC,fun d hd t ht htT x y => ?_⟩
  rw [pair,Real.rpow_neg ht.le,← Real.sqrt_eq_rpow,← div_eq_mul_inv]
  exact (h _ (by positivity) (by linarith) _ _).trans (div_le_div_of_nonneg_left hC.le
    (by positivity) (Real.sqrt_le_sqrt (by linarith)))

theorem pair_int (hL : 0 < L) (a b : ℝ) (ht : 0 < t) (hs : 0 ≤ s) (x y : U) :
    Integrable (pair L a b s x y) (dt t) := by
  obtain ⟨C,hC,h⟩ := pair_bound hL a b (show 0 < t+s by positivity)
  refine ((pow_int (by norm_num : (-1:ℝ)< -(1/2)) ht).const_mul C).mono' ?_
    ((aet t).mono fun r hr => h s hs r hr.1 (by linarith [hr.2]) x y)
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
  intro r hr
  exact (Regular.comp (good_K hL a b).reg
    (by fun_prop : ContinuousAt (fun q => 2*(q+s)) r) continuousAt_const continuousAt_const
    (by have := hr.1; positivity)).continuousWithinAt

theorem energy_int (hL : 0 < L) (a b : ℝ) (ht : 0 < t) (hs : 0 ≤ s) (x y : U) :
    Integrable (energy L a b s x y) (dt t) := by
  have hp {d : ℝ} (hd : 0 ≤ d) := pair_int hL a b ht hd
  refine (((hp le_rfl x x).add (hp hs y y)).sub ((hp (by positivity : 0 ≤ s/2) x y).const_mul 2)).congr ?_
  exact (aet t).mono fun r hr => (energy_eq hL a b hr.1 hs _ _).symm

theorem pair_short (hL : 0 < L) (a b : ℝ) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ d, 0 ≤ d → ∀ t, 0 < t → t+d ≤ T → ∀ x y,
      0 ≤ (∫ r, pair L a b d x y r ∂dt t) ∧
      (∫ r, pair L a b d x y r ∂dt t) ≤ C * Real.sqrt t := by
  obtain ⟨C,hC,h⟩ := pair_bound hL a b hT
  refine ⟨C*2,by positivity,fun d hd t ht htT x y => ⟨?_,?_⟩⟩
  · exact integral_nonneg_of_ae ((aet t).mono fun r hr =>
      (K_pos hL a b (by have := hr.1; positivity : 0 < 2*(r+d)) x y).le)
  have hh := norm_integral_le_of_norm_le
    ((pow_int (by norm_num : (-1:ℝ)< -(1/2)) ht).const_mul C)
    ((aet t).mono fun r hr => h d hd r hr.1 (by linarith [hr.2]) x y)
  rw [integral_const_mul,sqrt_integral ht,Real.norm_eq_abs] at hh
  rw [mul_assoc]
  exact (le_abs_self _).trans hh

end KPZJT.Robin
