import KPZJT.Proofs.NoiseMatrix
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

open scoped ComplexConjugate
variable {ι : Type*} [Fintype ι] {L T a b t : ℝ} {X Y : RV} {c c' : ℕ → ℝ}

theorem Cyl.hasLeft (h : Cyl X) (hT : 0 < T) (ht : t ∈ Ioc 0 T) :
    ∃ c, leftSlope T X t c ∧ ∀ x, Summable (fun k => c k * tone L k x) := by
  obtain ⟨d,v,hv⟩ := h
  refine ⟨_,(hv.local_left hT ht).slope hv hT,fun x => ?_⟩
  apply summable_of_ne_finset_zero (s := Finset.range d)
  intro k hk
  simp [hv.off _ (le_of_not_gt (mt Finset.mem_range.mpr hk))]

theorem leftSlope.sub (hx : Cyl X) (hy : Cyl Y) (h : leftSlope T X t c) (g : leftSlope T Y t c') :
    leftSlope T (X-Y) t (c-c') := by
  filter_upwards [h,g] with δ hδ hδ'
  intro k
  rw [covariance_sub_left (hx.linear.mem _) (hy.linear.mem _) (inc_mem ..),hδ,hδ',
    Pi.sub_apply,mul_sub]

def polynomial (X : ι → RV) (z : ι → ℂ) (ω : Ω) := ∑ i, z i * phase (X i ω)

theorem poly_sq (X : ι → RV) (z : ι → ℂ) (ω : Ω) (y : ℝ) :
    ↑(‖polynomial X z ω‖^2 * y) =
      ∑ i, ∑ j, z i * conj (z j) * (phase ((X i-X j) ω) * (y:ℂ)) := by
  rw [Complex.ofReal_mul,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  simp only [polynomial,map_sum,Finset.sum_mul,Finset.mul_sum,map_mul,Pi.sub_apply,phase_sub]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem quad_test (X : ι → RV) (z : ι → ℂ) (hx : ∀ i, Cyl (X i))
    (hy : Integrable Y (noiseLaw T)) :
    quad (fun i j => test T (X i-X j) Y) z =
      ∫ ω, ‖polynomial X z ω‖^2 * Y ω ∂noiseLaw T := by
  let g (i j : ι) (ω : Ω) := z i * conj (z j) * (phase ((X i-X j) ω) * Y ω)
  have hi i j : Integrable (g i j) (noiseLaw T) :=
    (test_int ((hx i).sub (hx j)).linear hy).const_mul _
  have he : ↑(∫ ω, ‖polynomial X z ω‖^2 * Y ω ∂noiseLaw T) =
      ∑ i, ∑ j, z i * conj (z j) * test T (X i-X j) Y := by
    rw [← integral_complex_ofReal]
    simp_rw [poly_sq]
    change (∫ ω, ∑ i, ∑ j, g i j ω ∂noiseLaw T) = _
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ fun j _ => hi i j]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  rw [quad,← he,Complex.ofReal_re]

theorem Stable.quadratic {f : Profile} {Z : SHEField} (h : Stable L a b T f Z)
    (hL : 0 < L) (hT : 0 < T) (hf : ∀ x, 0 ≤ f x)
    (X : ι → RV) (z : ι → ℂ) (hx : ∀ i, Cyl (X i)) (ht : t ∈ Icc 0 T) (x : U) :
    0 ≤ ∫ ω, ‖polynomial X z ω‖^2 * Z ω (posTime T t) x ∂noiseLaw T := by
  let M i j := h.motion ((hx i).sub (hx j))
  rw [← quad_test X z hx (h.1.int _ _)]
  refine matrix_positive hL a b hT.le M (fun _ _ => h.motion_cont _) ?_ ?_ z ht x
  · intro w y
    change 0 ≤ quad (fun i j => test T (X i-X j) (fun ω => Z ω (posTime T 0) y)) w
    rw [quad_test X w hx (h.1.int _ _),posTime_zero]
    apply integral_nonneg_of_ae
    filter_upwards [h.1.2.2.1] with ω hω
    rw [hω]
    exact mul_nonneg (sq_nonneg _) (hf y)
  intro u hu
  choose c hc hs using fun i => (hx i).hasLeft (L := L) hT hu
  refine ⟨fun i => drift L (c i),fun i j => ?_⟩
  have he : (fun x => drift L (c i) x - drift L (c j) x) = drift L (c i-c j) := by
    funext y
    simp only [drift,Pi.sub_apply,sub_mul,(hs i y).tsum_sub (hs j y)]
  rw [he]
  exact h.motion_left hL hT _ hu (leftSlope.sub (hx i) (hx j) (hc i) (hc j))

end KPZJT.Robin
