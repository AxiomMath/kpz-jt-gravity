import KPZJT.Proofs.NoiseCovariance
import Mathlib.Order.Interval.Set.Union
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

def grid (r : U) (n j : ℕ) : U := unitPosition n (j * (r:ℝ))

variable {n j : ℕ} {r s t : U}

theorem grid_val (r : U) (hj : j ≤ n) : (grid r n j : ℝ) = j * (r:ℝ) / n := by
  by_cases hn : n = 0
  · simp [grid,unitPosition,hn]
  have h₁ := r.property.1
  have h₂ : j * (r:ℝ) / n ≤ 1 :=
    (div_le_one (by positivity)).mpr ((mul_le_of_le_one_right (by positivity) r.property.2).trans
      (by exact_mod_cast hj))
  simp [grid,unitPosition,min_eq_right h₂,max_eq_right (show 0 ≤ j * (r:ℝ) / n by positivity)]

theorem grid_end (r : U) (hn : n ≠ 0) : grid r n n = r := by
  apply Subtype.ext
  rw [grid_val r le_rfl]
  field_simp

theorem grid_mono (r : U) (n : ℕ) : Monotone (grid r n) := by
  intro i j hij
  apply Subtype.coe_le_coe.mp
  simp only [grid,unitPosition]
  exact max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) r.property.1) (by positivity)))

theorem grid_le (r : U) (hj : j ≤ n) : grid r n j ≤ r := by
  by_cases hn : n = 0
  · apply Subtype.coe_le_coe.mp
    simpa [grid,unitPosition,hn] using r.property.1
  exact (grid_mono r n hj).trans_eq (grid_end r hn)

theorem grid_next (r : U) (n j : ℕ) : grid r n j ≤ grid r n (j+1) :=
  grid_mono r n (Nat.le_succ _)

theorem grid_next_val (r : U) (n j : ℕ) :
    grid r n (j+1) = unitPosition n (((j:ℝ)+1)*r) := by simp [grid]

def cell (r : U) (n j : ℕ) := Ioc (grid r n j : ℝ) (grid r n (j+1) : ℝ)

def cut (r : U) := Ioc (0:ℝ) (r:ℝ)

theorem cell_sub (r : U) (hj : j ∈ Finset.range n) : cell r n j ⊆ cut r :=
  Ioc_subset_Ioc (grid r n j).property.1 (Subtype.coe_le_coe.mpr (grid_le r (Finset.mem_range.mp hj)))

theorem cell_exists (hn : n ≠ 0) {x : ℝ} (hx : x ∈ cut r) :
    ∃ j ∈ Finset.range n, x ∈ cell r n j := by
  have h0 : (grid r n 0 : ℝ) = 0 := by simp [grid,unitPosition]
  have h := Ioc_subset_biUnion_Ioc n (fun i => (grid r n i : ℝ))
  rw [h0,grid_end r hn] at h
  obtain ⟨j,hj,hx'⟩ := mem_iUnion₂.mp (h hx)
  exact ⟨j,hj,hx'⟩

theorem cell_disj {x : ℝ} (hx : x ∈ cell r n j) {i : ℕ} (hi : i ≠ j) :
    x ∉ cell r n i := by
  intro h
  rcases lt_or_gt_of_ne hi with h'|h'
  · exact hx.1.not_ge (h.2.trans (Subtype.coe_le_coe.mpr (grid_mono r n h')))
  exact h.1.not_ge (hx.2.trans (Subtype.coe_le_coe.mpr (grid_mono r n h')))

abbrev clamp := Geometry.clampUnit

theorem clamp_val {x : ℝ} (hx : x ∈ cut r) : (clamp x : ℝ) = x :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (show x ∈ Set.Icc (0:ℝ) 1 from
    ⟨hx.1.le,hx.2.trans r.property.2⟩))

theorem cell_dist (hj : j ∈ Finset.range n) {x : ℝ} (hx : x ∈ cell r n j) :
    dist (grid r n j) (clamp x) ≤ 1/(n:ℝ) := by
  rw [dist_comm,Subtype.dist_eq,Real.dist_eq,clamp_val (cell_sub r hj hx),
    abs_of_pos (sub_pos.mpr hx.1)]
  have h := Finset.mem_range.mp hj
  calc
    _ ≤ (grid r n (j+1) : ℝ) - grid r n j := by linarith [hx.2]
    _ = (r:ℝ) / n := by rw [grid_val r h,grid_val r h.le,Nat.cast_succ]; ring
    _ ≤ _ := div_le_div_of_nonneg_right r.property.2 (by positivity)

variable {E : Type*} [NormedAddCommGroup E]

def sample (r : U) (f : U → E) (n : ℕ) (x : ℝ) :=
  ∑ j ∈ Finset.range n, (cell r n j).indicator (fun _ => f (grid r n j)) x

theorem sample_eq (f : U → E) (hj : j ∈ Finset.range n) {x : ℝ} (hx : x ∈ cell r n j) :
    sample r f n x = f (grid r n j) := by
  rw [sample,Finset.sum_eq_single_of_mem j hj (fun i _ hi => indicator_of_notMem (cell_disj hx hi) _),
    indicator_of_mem hx]

theorem sample_off (f : U → E) (n : ℕ) {x : ℝ} (hx : x ∉ cut r) : sample r f n x = 0 :=
  Finset.sum_eq_zero fun j hj => indicator_of_notMem (fun h => hx (cell_sub r hj h)) _

theorem sample_bound (r : U) (f : C(U,E)) (n : ℕ) (x : ℝ) : ‖sample r f n x‖ ≤ ‖f‖ := by
  by_cases hn : n = 0
  · simp [hn,sample]
  by_cases hx : x ∈ cut r
  · obtain ⟨j,hj,hx⟩ := cell_exists hn hx
    rw [sample_eq _ hj hx]
    exact f.norm_coe_le_norm _
  rw [sample_off _ _ hx,norm_zero]
  exact norm_nonneg _

theorem sample_limit (r : U) {f : U → E} (hf : Continuous f) (x : ℝ) :
    Tendsto (fun n => sample r f n x) atTop (𝓝 ((cut r).indicator (f ∘ clamp) x)) := by
  by_cases hx : x ∈ cut r
  · rw [indicator_of_mem hx,Function.comp_apply,Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := clamp x)) ε hε
    filter_upwards [eventually_ne_atTop 0,tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const hδ]
      with n hn h
    obtain ⟨j,hj,hx'⟩ := cell_exists hn hx
    rw [sample_eq _ hj hx']
    exact hd ((cell_dist hj hx').trans_lt h)
  simp only [sample_off _ _ hx,indicator_of_notMem hx]
  exact tendsto_const_nhds

end KPZJT.Robin
