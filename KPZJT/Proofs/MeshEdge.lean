import KPZJT.Proofs.Cells
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KPZJT.Mesh

def row (e x : ℝ) : ℤ := ⌊x/e⌋ + softEdge e

def logWeight (e x : ℝ) (j : ℤ) : ℝ := -(e * ((row e x + j : ℤ) : ℝ)) - 2 * Real.log e

def weight (e x : ℝ) (j : ℤ) : ℝ :=
  Real.sqrt (1 - Real.exp (-(e * ((row e x + j : ℤ) : ℝ))))

def defect (e x : ℝ) (j : ℤ) : ℝ := (1 - weight e x j) / e^2

variable {e : ℝ}

theorem logWeight_bounds (he : 0 < e) (x : ℝ) (j : ℤ) :
    -x - e*j ≤ logWeight e x j ∧ logWeight e x j ≤ -x + 2*e - e*j := by
  have h1 := mul_le_mul_of_nonneg_left (Int.floor_le (x/e)) he.le
  have h2 := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (x/e)) he
  have h3 := mul_le_mul_of_nonneg_left (Int.floor_le (2 * e⁻¹ * Real.log e⁻¹)) he.le
  have h4 := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (2 * e⁻¹ * Real.log e⁻¹)) he
  rw [mul_div_cancel₀ _ he.ne'] at h1 h2
  have hh : e * (2 * e⁻¹ * Real.log e⁻¹) = -2 * Real.log e := by
    rw [Real.log_inv]
    field_simp
  rw [hh] at h3 h4
  unfold logWeight row softEdge
  push_cast
  constructor <;> linarith

theorem logWeight_limit (x : ℝ) (j : ℤ) :
    Tendsto (fun e => logWeight e x j) (𝓝[>] 0) (𝓝 (-x)) := by
  have h : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (f := fun e => logWeight e x j) (g := fun e => -x - e*j) (h := fun e => -x + 2*e - e*j)
    ?_ ?_ ?_ ?_
  · simpa using (tendsto_const_nhds (x := -x)).sub (h.mul_const (j : ℝ))
  · simpa using ((h.const_mul 2).const_add (-x)).sub (h.mul_const (j : ℝ))
  · exact (show ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e from self_mem_nhdsWithin).mono fun _ he => (logWeight_bounds he x j).1
  · exact (show ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e from self_mem_nhdsWithin).mono fun _ he => (logWeight_bounds he x j).2

theorem exp_row (he : 0 < e) (x : ℝ) (j : ℤ) :
    Real.exp (-(e * ((row e x + j : ℤ) : ℝ))) = e^2 * Real.exp (logWeight e x j) := by
  rw [logWeight,Real.exp_sub,two_mul,Real.exp_add,Real.exp_log he]
  field_simp

theorem row_limit (x : ℝ) (j : ℤ) :
    Tendsto (fun e => Real.exp (-(e * ((row e x + j : ℤ) : ℝ)))) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl := (h.pow 2).mul (logWeight_limit x j).rexp
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul] at hl
  exact hl.congr' ((show ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e from self_mem_nhdsWithin).mono fun _ he => (exp_row he x j).symm)

theorem row_pos (x : ℝ) : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < row e x := by
  filter_upwards [self_mem_nhdsWithin,(row_limit x 0).eventually (gt_mem_nhds zero_lt_one)]
    with e he hl
  rw [mem_Ioi] at he
  simp only [Int.add_zero,Real.exp_lt_one_iff,neg_lt_zero] at hl
  exact_mod_cast pos_of_mul_pos_right hl he.le

theorem weight_limit (x : ℝ) (j : ℤ) :
    Tendsto (fun e => weight e x j) (𝓝[>] 0) (𝓝 1) := by
  simpa [weight] using ((row_limit x j).const_sub 1).sqrt

theorem weight_le_one (e x : ℝ) (j : ℤ) : weight e x j ≤ 1 := by
  rw [weight, Real.sqrt_le_iff]
  exact ⟨zero_le_one, by linarith [Real.exp_pos (-(e * ((row e x + j : ℤ) : ℝ)))]⟩

theorem defect_nonneg (e x : ℝ) (j : ℤ) : 0 ≤ defect e x j :=
  div_nonneg (sub_nonneg.mpr (weight_le_one ..)) (sq_nonneg _)

theorem defect_eq (he : 0 < e) (x : ℝ) (j : ℤ)
    (h : Real.exp (-(e * ((row e x + j : ℤ) : ℝ))) ≤ 1) :
    defect e x j = Real.exp (logWeight e x j) / (1 + weight e x j) := by
  have h1 : 0 ≤ weight e x j := Real.sqrt_nonneg _
  have h2 : (weight e x j)^2 = 1 - e^2 * Real.exp (logWeight e x j) := by
    rw [weight, Real.sq_sqrt (sub_nonneg.mpr h),exp_row he]
  rw [defect,div_eq_div_iff (by positivity) (by positivity)]
  nlinarith

theorem defect_limit (x : ℝ) (j : ℤ) :
    Tendsto (fun e => defect e x j) (𝓝[>] 0) (𝓝 (Real.exp (-x) / 2)) := by
  have h := (logWeight_limit x j).rexp.div ((weight_limit x j).const_add 1) (by norm_num)
  rw [one_add_one_eq_two] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,(row_limit x j).eventually (gt_mem_nhds zero_lt_one)]
    with e he hl
  exact (defect_eq he x j (le_of_lt hl)).symm

theorem defect_le (he : 0 < e) (he' : e ≤ 1) (x : ℝ) {j : ℤ} (hj : 0 ≤ j) :
    defect e x j ≤ Real.exp (-x + 2) := by
  have h : defect e x j ≤ Real.exp (logWeight e x j) := by
    by_cases hh : Real.exp (-(e * ((row e x + j : ℤ) : ℝ))) ≤ 1
    · rw [defect_eq he x j hh]
      exact div_le_self (Real.exp_pos _).le (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    rw [defect,div_le_iff₀ (by positivity),mul_comm,← exp_row he]
    exact (sub_le_self _ (Real.sqrt_nonneg _)).trans (le_of_not_ge hh)
  apply h.trans
  rw [Real.exp_le_exp]
  linarith [(logWeight_bounds he x j).2,show 0 ≤ e*(j : ℝ) by positivity]

end KPZJT.Mesh
