import KPZJT.Proofs.MeshEdge

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace KPZJT.Mesh
open FK

variable {e : ℝ}

theorem cell_dist {a : Site} {x y : Plane} (hx : x ∈ softEdgeCell e a)
    (hy : y ∈ softEdgeCell e a) : dist x y < e := by
  rw [softEdgeCell,mem_prod,mem_Ico,mem_Ico] at hx hy
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,abs_lt,abs_lt]
  constructor <;> constructor <;> linarith

theorem cell_eventually (x : Plane) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∃ a, x ∈ softEdgeCell e a := by
  filter_upwards [self_mem_nhdsWithin,row_pos x.1] with e he hr
  exact ⟨((row e x.1).toNat,⌊x.2/e⌋),(mem_softEdgeCell_iff he _ x).mpr
    ⟨(Int.toNat_of_nonneg hr.le).symm,rfl⟩⟩

def projected (e : ℝ) (f : H) (x : Plane) : ℂ :=
  if 0 < e then cellEmbedding e (cellProjection e f) x else 0

theorem projected_ae (e : ℝ) (f : H) :
    project e f =ᵐ[volume] projected e f := by
  unfold projected
  by_cases he : 0 < e
  · simpa [he] using project_ae he f
  simp only [project,he,dite_false,zero_apply,ite_false]
  exact Lp.coeFn_zero _ _ _

theorem projected_bound (he : 0 < e) {a : Site} {x : Plane} (hx : x ∈ softEdgeCell e a)
    (f : Test Plane) {C : ℝ} (hC : ∀ y ∈ softEdgeCell e a, ‖f y - f x‖ ≤ C) :
    ‖projected e f.vec x - f x‖ ≤ C := by
  have heq : projected e f.vec x - f x =
      (e : ℂ)⁻¹ * ((e : ℂ)⁻¹ * ∫ y in softEdgeCell e a, f y - f x) := by
    have hi : IntegrableOn f.fn (softEdgeCell e a) volume := (f.continuous.integrable_of_hasCompactSupport f.support).integrableOn
      (s := softEdgeCell e a)
    have hn : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
    rw [projected,if_pos he,cellEmbedding_on_cell he _ hx,cellProjection,
      integral_congr_ae (ae_restrict_of_ae f.vec_ae),integral_sub hi
        (integrableOn_const (cell_finite e a)),setIntegral_const,cell_volume he,
      Complex.real_smul,Complex.ofReal_pow]
    field_simp
  rw [heq,norm_mul,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg he.le]
  have h := norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.mpr (cell_finite e a)) hC
  rw [cell_volume he] at h
  simpa [div_eq_mul_inv,mul_comm,mul_assoc,mul_left_comm] using
    (show e⁻¹ * (e⁻¹ * ‖∫ y in softEdgeCell e a, f y - f x‖) ≤ C by
      rw [← div_eq_inv_mul,← div_eq_inv_mul,div_le_iff₀ he,div_le_iff₀ he]
      linarith)

theorem projected_limit (f : Test Plane) (x : Plane) :
    Tendsto (fun e => projected e f.vec x) (𝓝[>] 0) (𝓝 (f x)) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := x))
    (δ/2) (by positivity)
  filter_upwards [cell_eventually x,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds hr)] with e ⟨a,ha⟩ he he'
  rw [dist_eq_norm]
  refine (projected_bound he ha f (C := δ/2) ?_).trans_lt (half_lt_self hδ)
  intro y hy
  rw [← dist_eq_norm]
  exact (h ((cell_dist hy ha).trans he')).le

theorem project_test (f : Test Plane) :
    Tendsto (fun e => project e f.vec) (𝓝[>] 0) (𝓝 f.vec) := by
  obtain ⟨r,hr⟩ := f.support.isBounded.subset_closedBall (0 : Plane)
  obtain ⟨C,hC⟩ := f.support.exists_bound_of_continuous f.continuous
  have hc := isCompact_closedBall (0 : Plane) (r+1)
  refine tendsto_L2_compact (fun e => projected_ae e f.vec) f.vec_ae (projected_limit f)
    hc.measurableSet hc.measure_lt_top.ne (C := C+C) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with e he he' x
  change 0 < e at he
  have hsmall : e < 1 := he'
  by_cases hx : x ∈ Metric.closedBall (0 : Plane) (r+1)
  · rw [indicator_of_mem hx]
    by_cases hm : x ∈ ⋃ a, softEdgeCell e a
    · obtain ⟨a,ha⟩ := mem_iUnion.mp hm
      exact projected_bound he ha f fun y _ => (norm_sub_le _ _).trans (add_le_add (hC y) (hC x))
    rw [projected,if_pos he,cellEmbedding_zero_off_cells he _ hm,zero_sub,norm_neg]
    exact (hC x).trans (le_add_of_nonneg_right ((norm_nonneg _).trans (hC x)))
  rw [indicator_of_notMem hx]
  have hz : ∀ y, dist y x < 1 → f y = 0 := by
    intro y hy
    by_contra hn
    apply hx
    rw [Metric.mem_closedBall]
    have h := Metric.mem_closedBall.mp (hr (subset_tsupport _ hn))
    linarith [dist_triangle x y 0,dist_comm x y]
  by_cases hm : x ∈ ⋃ a, softEdgeCell e a
  · obtain ⟨a,ha⟩ := mem_iUnion.mp hm
    exact projected_bound he ha f fun y hy => by
      rw [hz y ((cell_dist hy ha).trans hsmall),hz x (by simp),sub_zero,norm_zero]
  rw [projected,if_pos he,cellEmbedding_zero_off_cells he _ hm,hz x (by simp),sub_zero,norm_zero]

theorem project_limit (f : H) : Tendsto (fun e => project e f) (𝓝[>] 0) (𝓝 f) := by
  refine ContinuousLinearMap.tendsto_apply_of_dense Test.vec_dense
    (f := project) (g := ContinuousLinearMap.id ℂ H) (C := 1) ?_ ?_ f
  · filter_upwards [self_mem_nhdsWithin] with e he
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x =>
      (project_norm he x).trans_eq (one_mul _).symm
  rintro _ ⟨g,rfl⟩
  exact project_test g

end KPZJT.Mesh
