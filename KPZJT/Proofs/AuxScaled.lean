import KPZJT.Proofs.AuxAsymptotic
noncomputable section
open Filter Set
open scoped Topology BigOperators
namespace KPZJT.Aux

variable {q : ℝ} {R : BoundaryRoots} {w : List Bool → ℝ}


variable {L u v r s : ℝ}

theorem tv_left (hL : 0 < L) (hu : 0 < u+v) (hr : 0 < r) (hs : 0 < s)
    (ha : Tendsto (fun N => avg01 (qN L (N+1)) (scaledRoots L (N+1) u v r s) N)
      atTop (𝓝 (1/4))) :
    Tendsto (fun N => tv (qN L (N+1)) (scaledRoots L (N+1) u v r s)
      (scaledRoots L (N+1) u v (r+1) s) (N+1)) atTop (𝓝 0) := by
  choose W hw using fun N : ℕ => (scaled_fan hL hu hr hs (show 0 < N+1 by omega)).word
  refine tv_bound_tendsto (x := u) hL hw ha (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) ?_
  intro N
  let q := qN L (N+1)
  have hq : 0 < q := Real.exp_pos _
  have he : scaledRoots L (N+1) u v (r+1) s =
      {scaledRoots L (N+1) u v r s with D := q * (scaledRoots L (N+1) u v r s).D} := by
    simp only [scaledRoots,Real.rpow_add_one (show qN L (N+1) ≠ 0 from hq.ne'),mul_neg,q,mul_comm]
  rw [he]
  exact (hw N).tv_shift (Real.rpow_pos_of_pos hq u) (N+1)

theorem tv_right (hL : 0 < L) (hu : 0 < u+v) (hr : 0 < r) (hs : 0 < s)
    (ha : Tendsto (fun N => avg01 (qN L (N+1)) (scaledRoots L (N+1) u v r s) N)
      atTop (𝓝 (1/4))) :
    Tendsto (fun N => tv (qN L (N+1)) (scaledRoots L (N+1) u v r s)
      (scaledRoots L (N+1) u v r (s+1)) (N+1)) atTop (𝓝 0) := by
  choose W hw using fun N : ℕ => (scaled_fan hL hu hr hs (show 0 < N+1 by omega)).word
  refine tv_bound_tendsto (x := v) hL hw ha (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) ?_
  intro N
  let q := qN L (N+1)
  have hq : 0 < q := Real.exp_pos _
  have he : scaledRoots L (N+1) u v r (s+1) =
      {scaledRoots L (N+1) u v r s with B := q * (scaledRoots L (N+1) u v r s).B} := by
    simp only [scaledRoots,Real.rpow_add_one (show qN L (N+1) ≠ 0 from hq.ne'),mul_neg,q,mul_comm]
  rw [he]
  exact (hw N).tv_shift_right (Real.rpow_pos_of_pos hq v) (N+1)

end KPZJT.Aux


