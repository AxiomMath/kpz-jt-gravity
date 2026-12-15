import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

open Set Metric
open scoped BigOperators

namespace KPZJT

private theorem contDiff_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i, ContDiff ℝ 1 (g i)) : ContDiff ℝ 1 (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => (0 : ℝ)))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a).add ih

theorem exists_smooth_bounded_interpolant (s : Finset ℝ) (v : ℝ → ℝ) {r M : ℝ}
    (hM : 0 ≤ M) (hs : ∀ x ∈ s, r < |x|) (hv : ∀ x ∈ s, |v x| ≤ M) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ (∀ x ∈ s, f x = v x) ∧
      (∀ x, |x| ≤ r → f x = 0) ∧ (∀ x, |f x| ≤ M) := by
  classical
  let pairs := (s ×ˢ s).filter fun z => z.1 ≠ z.2
  let ds := insert (1 : ℝ) ((s.image fun x => |x| - r) ∪
    pairs.image fun z => dist z.1 z.2)
  have hds : ds.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let η := ds.min' hds
  have hη : 0 < η := by
    have he : η ∈ ds := Finset.min'_mem ds hds
    simp only [ds, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at he
    rcases he with h | ⟨x, hxs, he⟩ | ⟨⟨x,y⟩, hxy, he⟩
    · rw [h]; norm_num
    · rw [← he]
      exact sub_pos.mpr (hs x hxs)
    · rw [← he]
      exact dist_pos.mpr (Finset.mem_filter.mp hxy).2
  have hsep (x y : ℝ) (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) : η ≤ dist x y := by
    apply Finset.min'_le
    apply Finset.mem_insert_of_mem
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
      ⟨(x,y), Finset.mem_filter.mpr ⟨Finset.mk_mem_product hx hy, hne⟩, rfl⟩))
  have hcore (x : ℝ) (hx : x ∈ s) : η ≤ |x| - r := by
    apply Finset.min'_le
    exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨x,hx,rfl⟩)))
  let δ := η/3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let b (x : ℝ) : ContDiffBump x := ⟨δ/2, δ, by positivity, by linarith⟩
  let f (x : ℝ) := ∑ i ∈ s, b i x * v i
  have hAt (x : ℝ) : b x x = 1 :=
    (b x).one_of_mem_closedBall (mem_closedBall_self (by change 0 ≤ δ/2; positivity))
  have hOff (x y : ℝ) (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) : b x y = 0 := by
    apply (b x).zero_of_le_dist
    change δ ≤ dist y x
    have hh := hsep y x hy hx (Ne.symm hne)
    dsimp [δ]
    linarith
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · exact contDiff_finset_sum s (fun i x => b i x * v i)
      fun i => (b i).contDiff.mul contDiff_const
  · intro x hx
    rw [show f x = ∑ i ∈ s, b i x * v i from rfl, Finset.sum_eq_single_of_mem x hx]
    · simp only [hAt, one_mul]
    · intro y hy hne
      simp [hOff y x hy hx hne]
  · intro x hx
    apply Finset.sum_eq_zero
    intro y hy
    have hzero : b y x = 0 := by
      apply (b y).zero_of_le_dist
      change δ ≤ dist x y
      have hxy := norm_sub_norm_le y x
      rw [← dist_eq_norm, dist_comm y x, Real.norm_eq_abs, Real.norm_eq_abs] at hxy
      have hh := hcore y hy
      dsimp [δ]
      linarith
    simp [hzero]
  · intro x
    by_cases he : ∃ i ∈ s, b i x ≠ 0
    · obtain ⟨i, hi, hi₀⟩ := he
      have hothers (j : ℝ) (hj : j ∈ s) (hji : j ≠ i) : b j x = 0 := by
        by_contra hj₀
        have hxi : dist x i < δ := by
          have hmem : x ∈ Function.support (b i : ℝ → ℝ) := hi₀
          simpa only [(b i).support_eq, mem_ball] using hmem
        have hxj : dist x j < δ := by
          have hmem : x ∈ Function.support (b j : ℝ → ℝ) := hj₀
          simpa only [(b j).support_eq, mem_ball] using hmem
        have hle := hsep j i hj hi hji
        have htr := dist_triangle j x i
        rw [dist_comm j x] at htr
        dsimp [δ] at hxi hxj
        linarith
      rw [show f x = ∑ i ∈ s, b i x * v i from rfl, Finset.sum_eq_single_of_mem i hi]
      · rw [abs_mul, abs_of_nonneg (b i).nonneg]
        exact (mul_le_of_le_one_left (abs_nonneg _) (b i).le_one).trans (hv i hi)
      · intro j hj hji
        simp [hothers j hj hji]
    · have hzero : f x = 0 := Finset.sum_eq_zero fun j hj => by
        have hj₀ : b j x = 0 := not_not.mp (fun h => he ⟨j,hj,h⟩)
        simp [hj₀]
      simpa only [hzero, abs_zero] using hM

end KPZJT
