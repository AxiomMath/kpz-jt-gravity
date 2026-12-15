import KPZJT.Proofs.RobinEnergy
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KPZJT.Robin

variable {L t s T : ℝ}

def pot (L a b t d : ℝ) (x y : U) := ∫ r, pair L a b d x y r ∂dt t

theorem pot_add (hL : 0 < L) (a b : ℝ) (ht : 0 < t) (hs : 0 < s) (x y : U) :
    pot L a b s 0 x y + pot L a b t s x y = pot L a b (t+s) 0 x y := by
  let f := pair L a b 0 x y
  have h0 : IntervalIntegrable f volume 0 s := (ii_dt hs _).mpr (pair_int hL a b hs le_rfl x y)
  have h1 : IntervalIntegrable f volume 0 (t+s) :=
    (ii_dt (add_pos ht hs) _).mpr (pair_int hL a b (add_pos ht hs) le_rfl x y)
  have h : pair L a b s x y = fun r => f (r+s) := by funext r; simp [f,pair]
  rw [pot,pot,pot,h,← int_dt hs,← int_dt ht,← int_dt (add_pos ht hs),
    intervalIntegral.integral_comp_add_right f,zero_add]
  exact intervalIntegral.integral_add_adjacent_intervals h0 (h0.symm.trans h1)

theorem pot_time (hL : 0 < L) (a b : ℝ) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, 0 < t → ∀ d, 0 ≤ d → t+d ≤ T → ∀ x y,
      |pot L a b t d x y - pot L a b t 0 x y| ≤ C * Real.sqrt d := by
  obtain ⟨C,hC,h⟩ := pair_short hL a b hT
  refine ⟨C,hC,fun t ht d hd htT x y => ?_⟩
  rcases hd.eq_or_lt with rfl|hd'
  · simp
  have h0 := h 0 le_rfl d hd' (by linarith) x y
  have h1 := h t ht.le d hd' (by linarith) x y
  have h2 := pot_add hL a b ht hd' x y
  have h3 := pot_add hL a b hd' ht x y
  rw [add_comm d t] at h3
  rw [abs_le]
  unfold pot at *
  constructor <;> linarith

theorem pot_space (hL : 0 < L) (a b : ℝ) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, 0 < t → t ≤ T → ∀ x y z,
      |pot L a b t 0 x z - pot L a b t 0 y z| ≤ C * Real.sqrt (dist x y) := by
  obtain ⟨A,hA,h⟩ := K_spatial hL (show 0 < 2*T by positivity) a b
  let f (r : ℝ) := r^(-(3/4):ℝ)
  let M := ∫ r, f r ∂dt T
  have hi (t : ℝ) (ht : 0 < t) : Integrable f (dt t) := pow_int (by norm_num) ht
  refine ⟨A * (|M|+1),by positivity,fun t ht htT x y z => ?_⟩
  have h0 : (∫ r, f r ∂dt t) ≤ M :=
    setIntegral_mono_set (hi _ hT) ((aet T).mono fun r hr => Real.rpow_nonneg hr.1.le _)
      (ae_of_all _ (fun _ h => Ioo_subset_Ioo_right htT h))
  rw [pot,pot,← integral_sub (pair_int hL a b ht le_rfl _ _) (pair_int hL a b ht le_rfl _ _),
    ← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le ((hi _ ht).const_mul (A * Real.sqrt (dist x y))) ?_) ?_
  · filter_upwards [aet t] with r hr
    have hr' := hr.1
    simp only [pair,add_zero]
    refine (h (2*r) (by positivity) (by linarith [hr.2]) x y z).trans ?_
    unfold f
    rw [Real.rpow_neg hr'.le,← div_eq_mul_inv,root_pow (by positivity)]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow hr'.le (by linarith) (by norm_num))
  rw [integral_const_mul,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by linarith [le_abs_self M] : (∫ r, f r ∂dt t) ≤ |M|+1) hA.le) (by positivity)

theorem pot_symm (hL : 0 < L) (a b : ℝ) (t : ℝ) (x y : U) :
    pot L a b t 0 x y = pot L a b t 0 y x := by
  apply integral_congr_ae
  filter_upwards [aet t] with r hr
  have := hr.1
  exact K_symm hL a b (by positivity : 0 < 2*(r+0)) _ _

theorem energy_bound (hL : 0 < L) (a b : ℝ) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, 0 < t → ∀ d, 0 ≤ d → t+d ≤ T → ∀ x y,
      (∫ r, energy L a b d x y r ∂dt t) ≤ C * (Real.sqrt d + Real.sqrt (dist x y)) := by
  obtain ⟨A,hA,ha⟩ := pot_time hL a b hT
  obtain ⟨B,hB,hb⟩ := pot_space hL a b hT
  refine ⟨3*A+2*B,by positivity,fun t ht d hd htT x y => ?_⟩
  have he : (∫ r, energy L a b d x y r ∂dt t) = pot L a b t 0 x x + pot L a b t d y y -
      2 * pot L a b t (d/2) x y := by
    have hi {s : ℝ} (hs : 0 ≤ s) := pair_int hL a b ht hs
    rw [integral_congr_ae ((aet t).mono fun r hr => energy_eq hL a b hr.1 hd x y),
      integral_sub (f := fun r => pair L a b 0 x x r + pair L a b d y y r) ((hi le_rfl x x).add (hi hd y y)) ((hi (by positivity : 0 ≤ d/2) x y).const_mul 2),
      integral_add (hi le_rfl x x) (hi hd y y),integral_const_mul]
    rfl
  rw [he]
  have h1 := (abs_le.mp (ha _ ht _ hd htT y y)).2
  have h2 := (abs_le.mp (ha _ ht (d/2) (by positivity) (by linarith) x y)).1
  have h3 := (abs_le.mp (hb _ ht (by linarith) x y x)).2
  rw [pot_symm hL a b t y x] at h3
  have h4 := (abs_le.mp (hb _ ht (by linarith) x y y)).1
  nlinarith [Real.sqrt_le_sqrt (by linarith : d/2 ≤ d),Real.sqrt_nonneg d,
    Real.sqrt_nonneg (dist x y)]

end KPZJT.Robin
