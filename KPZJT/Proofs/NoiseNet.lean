import KPZJT.Proofs.NoiseSolve
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


namespace Net

abbrev Box := U × U

def count (n : ℕ) := (2^n : ℕ)^32

def mesh (n : ℕ) : ℝ := (count n : ℝ)⁻¹

theorem count_pos (n : ℕ) : 0 < count n := by unfold count; positivity

theorem mesh_pos (n : ℕ) : 0 < mesh n := inv_pos.mpr (by exact_mod_cast count_pos n)

theorem mesh_pow (n : ℕ) : mesh n = ((1/2:ℝ)^32)^n := by
  simp [mesh,count,← pow_mul,mul_comm n]

theorem mesh_next (n : ℕ) : mesh (n+1) ≤ mesh n := by
  rw [mesh_pow,mesh_pow,pow_succ]
  exact mul_le_of_le_one_right (by positivity) (by norm_num)

theorem mesh_sum : Summable mesh := by
  simp_rw [show mesh = fun n => ((1/2:ℝ)^32)^n from funext mesh_pow]
  exact summable_geometric_of_lt_one (by positivity) (by norm_num)

theorem near (n : ℕ) (x : U) : ∃ j : Fin (count n), dist (grid 1 (count n) j) x ≤ mesh n := by
  by_cases hx : x = 0
  · refine ⟨⟨0,count_pos n⟩,?_⟩
    rw [hx,show grid 1 (count n) 0 = 0 by ext;simp [grid,unitPosition],dist_self]
    exact (mesh_pos n).le
  have h : (x:ℝ) ∈ cut 1 := ⟨lt_of_le_of_ne x.property.1 (by
    intro he; exact hx (Subtype.ext he.symm)),x.property.2⟩
  obtain ⟨j,hj,hj'⟩ := cell_exists (count_pos n).ne' h
  refine ⟨⟨j,Finset.mem_range.mp hj⟩,?_⟩
  have hh := cell_dist hj hj'
  rw [show clamp (x:ℝ) = x from Subtype.ext (clamp_val h),one_div] at hh
  exact hh

abbrev Index (n : ℕ) := Fin (count n) × Fin (count n)

def point (n : ℕ) (i : Index n) : Box := (grid 1 (count n) i.1,grid 1 (count n) i.2)
def index (n : ℕ) (p : Box) : Index n := ((near n p.1).choose,(near n p.2).choose)
def snap (n : ℕ) (p : Box) := point n (index n p)

theorem snap_dist (n : ℕ) (p : Box) : dist (snap n p) p ≤ mesh n :=
  max_le (near n p.1).choose_spec (near n p.2).choose_spec

theorem snap_zero (p : Box) : snap 0 p = (0,0) := by
  have h (i : Fin (count 0)) : grid 1 (count 0) i = 0 := by
    have hi : i.val < 1 := by simpa [count] using i.isLt
    rw [show i.val = 0 by omega]
    ext
    simp [grid,unitPosition]
  exact Prod.ext (h _) (h _)

theorem snap_limit (p : Box) : Tendsto (fun n => snap n p) atTop (𝓝 p) :=
  tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun n => snap_dist n p) mesh_sum.tendsto_atTop_zero)

theorem snap_cross (n : ℕ) (p q : Box) (h : dist p q ≤ mesh n) :
    dist (snap n p) (snap (n+1) q) ≤ 3 * mesh n := by
  linarith [dist_triangle (snap n p) p (snap (n+1) q),dist_triangle p q (snap (n+1) q),
    snap_dist n p,show dist q (snap (n+1) q) ≤ mesh n from
      (dist_comm ..).trans_le ((snap_dist _ _).trans (mesh_next _))]

def term (f : Box → ℝ) (n : ℕ) (i : Index n) (j : Index (n+1)) :=
  if dist (point n i) (point (n+1) j) ≤ 3 * mesh n then
    ‖f (point n i) - f (point (n+1) j)‖^32 else 0

def moves (f : Box → ℝ) (n : ℕ) := (count n : ℝ) * ∑ i, ∑ j, term f n i j

theorem term_nn (f : Box → ℝ) (n : ℕ) (i : Index n) (j : Index (n+1)) :
    0 ≤ term f n i j := by unfold term; split <;> positivity

theorem moves_nn (f : Box → ℝ) (n : ℕ) : 0 ≤ moves f n :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => term_nn ..)

def budget (f : Box → ℝ) := (∑' n, moves f n) ^ ((32:ℝ)⁻¹)

theorem budget_nn (f : Box → ℝ) : 0 ≤ budget f :=
  Real.rpow_nonneg (tsum_nonneg (moves_nn _)) _

theorem budget_pow (f : Box → ℝ) : budget f ^ 32 = ∑' n, moves f n := by
  simpa only [budget,Nat.cast_ofNat] using Real.rpow_inv_natCast_pow (tsum_nonneg (moves_nn f))
    (by decide : 32 ≠ 0)

theorem cross {f : Box → ℝ} (hf : Summable (moves f)) (n : ℕ) (p q : Box)
    (h : dist p q ≤ mesh n) :
    dist (f (snap n p)) (f (snap (n+1) q)) ≤ budget f * (1/2:ℝ)^n := by
  have hi := Finset.single_le_sum (f := fun i => ∑ j, term f n i j)
    (fun _ _ => Finset.sum_nonneg fun _ _ => term_nn ..) (Finset.mem_univ (index n p))
  have hj := Finset.single_le_sum (f := term f n (index n p))
    (fun _ _ => term_nn ..) (Finset.mem_univ (index (n+1) q))
  have hb := (mul_le_mul_of_nonneg_left (hj.trans hi) (Nat.cast_nonneg (α := ℝ) (count n))).trans
    (hf.le_tsum n (fun j _ => moves_nn _ j))
  have hs := snap_cross n p q h
  unfold snap at hs
  rw [term,ite_eq_left hs,show (count n : ℝ) = ((2:ℝ)^n)^32 by simp [count],
    ← mul_pow,← budget_pow] at hb
  rw [dist_eq_norm_sub,one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact le_of_pow_le_pow_left₀ (by decide : 32 ≠ 0) (budget_nn _) hb

end Net
end KPZJT.Robin
