module

public import KPZJT.Defs.SpectralTransfer
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

public section

open MeasureTheory Set
open scoped ENNReal Function

namespace KPZJT

private theorem floor_eq_iff_mem_mesh {eps : ℝ} (he : 0 < eps) (x : ℝ) (a : ℤ) :
    ⌊x / eps⌋ = a ↔ x ∈ Ico (eps * (a : ℝ)) (eps * (a : ℝ) + eps) := by
  rw [Int.floor_eq_iff, mem_Ico, le_div_iff₀ he, div_lt_iff₀ he]
  rw [mul_comm (a : ℝ), add_mul, one_mul, mul_comm (a : ℝ)]

theorem mem_softEdgeCell_iff {eps : ℝ} (he : 0 < eps) (a : ℕ × ℤ) (z : ℝ × ℝ) :
    z ∈ softEdgeCell eps a ↔ ⌊z.1 / eps⌋ + softEdge eps = (a.1 : ℤ) ∧ ⌊z.2 / eps⌋ = a.2 := by
  rw [softEdgeCell, mem_prod, ← eq_sub_iff_add_eq]
  have hcast : (((a.1 : ℤ) - softEdge eps : ℤ) : ℝ) = (a.1 : ℝ) - (softEdge eps : ℝ) := by
    push_cast
    rfl
  rw [floor_eq_iff_mem_mesh he, floor_eq_iff_mem_mesh he, hcast]
  rfl

theorem cellEmbedding_on_cell {eps : ℝ} (he : 0 < eps) (F : ℕ × ℤ → ℂ)
    {a : ℕ × ℤ} {z : ℝ × ℝ} (hz : z ∈ softEdgeCell eps a) :
    cellEmbedding eps F z = (eps : ℂ)⁻¹ * F a := by
  obtain ⟨hn, hj⟩ := (mem_softEdgeCell_iff he a z).1 hz
  rw [cellEmbedding, hn, hj]
  simp

theorem measurableSet_softEdgeCell (eps : ℝ) (a : ℕ × ℤ) : MeasurableSet (softEdgeCell eps a) :=
  measurableSet_Ico.prod measurableSet_Ico

theorem pairwise_disjoint_softEdgeCell {eps : ℝ} (he : 0 < eps) :
    Pairwise (Disjoint on (softEdgeCell eps)) := by
  intro a b hab
  refine Set.disjoint_left.2 fun z ha hb => hab ?_
  obtain ⟨ha₁, ha₂⟩ := (mem_softEdgeCell_iff he a z).1 ha
  obtain ⟨hb₁, hb₂⟩ := (mem_softEdgeCell_iff he b z).1 hb
  exact Prod.ext (Int.ofNat_inj.mp (ha₁.symm.trans hb₁)) (ha₂.symm.trans hb₂)

theorem volume_softEdgeCell (eps : ℝ) (a : ℕ × ℤ) :
    volume (softEdgeCell eps a) = ENNReal.ofReal eps ^ 2 := by
  change (volume.prod volume) (softEdgeCell eps a) = _
  rw [softEdgeCell, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico, pow_two]
  simp

theorem cellEmbedding_zero_off_cells {eps : ℝ} (he : 0 < eps) (F : ℕ × ℤ → ℂ)
    {z : ℝ × ℝ} (hz : z ∉ ⋃ a, softEdgeCell eps a) : cellEmbedding eps F z = 0 := by
  have hn : ¬ 0 ≤ ⌊z.1 / eps⌋ + softEdge eps := by
    intro h
    let a : ℕ × ℤ := ((⌊z.1 / eps⌋ + softEdge eps).toNat, ⌊z.2 / eps⌋)
    apply hz
    exact mem_iUnion.2 ⟨a, (mem_softEdgeCell_iff he a z).2
      ⟨(Int.toNat_of_nonneg h).symm, rfl⟩⟩
  simp [cellEmbedding, hn]

theorem measurable_cellEmbedding (eps : ℝ) (F : ℕ × ℤ → ℂ) :
    Measurable (cellEmbedding eps F) := by
  let m := fun z : ℝ × ℝ => ⌊z.1 / eps⌋ + softEdge eps
  have hm : Measurable m := by fun_prop
  have hi : Measurable (fun z : ℝ × ℝ => (m z).toNat) :=
    (measurable_of_countable Int.toNat).comp hm
  have hj : Measurable (fun z : ℝ × ℝ => ⌊z.2 / eps⌋) := by fun_prop
  have hF : Measurable (fun z : ℝ × ℝ => F ((m z).toNat, ⌊z.2 / eps⌋)) :=
    (measurable_of_countable F).comp (hi.prodMk hj)
  change Measurable (fun z => if 0 ≤ m z then (eps : ℂ)⁻¹ * F ((m z).toNat, ⌊z.2 / eps⌋) else 0)
  exact Measurable.ite (measurableSet_le measurable_const hm) (hF.const_mul _) measurable_const

theorem lintegral_cellEmbedding_sq {eps : ℝ} (he : 0 < eps) (F : ℕ × ℤ → ℂ) :
    (∫⁻ z, ENNReal.ofReal (‖cellEmbedding eps F z‖ ^ 2)) =
      ∑' a : ℕ × ℤ, ENNReal.ofReal (‖F a‖ ^ 2) := by
  let g := fun z => ENNReal.ofReal (‖cellEmbedding eps F z‖ ^ 2)
  let U := ⋃ a, softEdgeCell eps a
  have hU : MeasurableSet U := MeasurableSet.iUnion (measurableSet_softEdgeCell eps)
  have hoff : (∫⁻ z in Uᶜ, g z) = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem hU.compl] with z hz
    simp [g, cellEmbedding_zero_off_cells he F hz]
  change (∫⁻ z, g z) = _
  rw [← lintegral_add_compl g hU, hoff, add_zero,
    lintegral_iUnion (measurableSet_softEdgeCell eps) (pairwise_disjoint_softEdgeCell he)]
  apply tsum_congr
  intro a
  have hEq : EqOn g (fun _ => ENNReal.ofReal (‖(eps : ℂ)⁻¹ * F a‖ ^ 2))
      (softEdgeCell eps a) := by
    intro z hz
    rw [show g z = ENNReal.ofReal (‖cellEmbedding eps F z‖ ^ 2) by rfl,
      cellEmbedding_on_cell he F hz]
  rw [setLIntegral_congr_fun (measurableSet_softEdgeCell eps a) hEq,
    lintegral_const, Measure.restrict_apply_univ, volume_softEdgeCell, pow_two (ENNReal.ofReal eps),
    ← ENNReal.ofReal_mul he.le, ← ENNReal.ofReal_mul (sq_nonneg ‖(eps : ℂ)⁻¹ * F a‖)]
  congr 1
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg he.le]
  field_simp

end KPZJT
