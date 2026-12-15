import KPZJT.Proofs.Segments

noncomputable section
open MeasureTheory
open scoped Interval
namespace KPZJT.Partition
variable {L : ℝ} {d : ℕ} (p : Partition L d)

theorem integral_blocks (g : ℝ → ℝ) (hg : Continuous g) :
    ∑ i : Fin d, (∫ x in p.x i.castSucc..p.x i.succ, g x) = ∫ x in (0 : ℝ)..L, g x := by
  let F (i : Fin (d+1)) := ∫ x in (0 : ℝ)..p.x i, g x
  have h (i : Fin d) : (∫ x in p.x i.castSucc..p.x i.succ, g x) =
      F i.succ - F i.castSucc := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  simp_rw [h, Finset.sum_sub_distrib]
  have he := (Fin.sum_univ_succ F).symm.trans (Fin.sum_univ_castSucc F)
  have h0 : F 0 = 0 := by simp [F, p.left]
  have h1 : F (Fin.last d) = ∫ x in (0 : ℝ)..L, g x := by simp [F, p.right]
  rw [h0, zero_add, h1] at he
  rw [he, add_sub_cancel_left]

theorem area_blocks (hL : 0 < L) (f : Profile) :
    pathArea L (-f) = ∑ i : Fin d, Real.exp (-f (p.unitPoint i.castSucc)) *
      pathArea (p.width i) (-p.blockPath i f) := by
  let g (x : ℝ) := Real.exp (-f (Geometry.clampUnit (x/L)))
  have hg : Continuous g := by
    have hc : Continuous Geometry.clampUnit := continuous_projIcc
    unfold g
    fun_prop
  have ht : pathArea L (-f) = ∫ x in (0 : ℝ)..L, g x := by
    unfold g
    rw [intervalIntegral.integral_comp_div
      (fun x => Real.exp (-f (Geometry.clampUnit x))) hL.ne',
      zero_div, div_self hL.ne', smul_eq_mul, Geometry.pathArea_eq_physical_unitArea]
    rfl
  rw [ht, ← p.integral_blocks g hg]
  apply Finset.sum_congr rfl
  intro i _
  have h := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) g
    (p.width i) (p.x i.castSucc)
  rw [mul_zero, add_zero, mul_one, show p.x i.castSucc + p.width i = p.x i.succ by
    simp [width], smul_eq_mul] at h
  rw [← h, Geometry.pathArea_eq_physical_unitArea, mul_left_comm]
  congr 1
  change _ = Real.exp _ * ∫ t in (0 : ℝ)..1, Real.exp (-(p.blockPath i f (Geometry.clampUnit t)))
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  change t ∈ Set.uIcc (0 : ℝ) 1 at ht
  rw [Set.uIcc_of_le zero_le_one] at ht
  have he : Geometry.clampUnit t = ⟨t,ht⟩ := Set.projIcc_of_mem zero_le_one ht
  change g _ = Real.exp _ * Real.exp (-(p.blockPath i f (Geometry.clampUnit t)))
  rw [he, ← Real.exp_add, blockPath_apply]
  unfold g
  congr 1
  change -f _ = _ + -(f (Geometry.clampUnit ((p.x i.castSucc + p.width i * t) / L)) - _)
  ring

end KPZJT.Partition
