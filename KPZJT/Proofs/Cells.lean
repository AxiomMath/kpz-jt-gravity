import KPZJT.Proofs.SpectralLattice
import KPZJT.Proofs.TestCalculus

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal InnerProductSpace
namespace KPZJT.Mesh

abbrev H := SpectralL2 Plane
abbrev Site := ℕ × ℤ

variable {e : ℝ}

theorem cell_finite (e : ℝ) (a : Site) : volume (softEdgeCell e a) ≠ ∞ := by
  rw [volume_softEdgeCell]
  finiteness

theorem cell_volume (he : 0 < e) (a : Site) : volume.real (softEdgeCell e a) = e^2 := by
  rw [Measure.real,volume_softEdgeCell,ENNReal.toReal_pow,ENNReal.toReal_ofReal he.le]

def basis (e : ℝ) (a : Site) : H :=
  (e : ℂ)⁻¹ • indicatorConstLp 2 (measurableSet_softEdgeCell e a) (cell_finite e a) (1 : ℂ)

theorem basis_inner (e : ℝ) (f : H) (a : Site) :
    ⟪basis e a,f⟫_ℂ = cellProjection e f a := by
  rw [basis,inner_smul_left,L2.inner_indicatorConstLp_one,map_inv₀,Complex.conj_ofReal]
  rfl

theorem basis_on (he : 0 < e) : Orthonormal ℂ (basis e) := by
  rw [orthonormal_iff_ite]
  intro a b
  rw [basis,basis,inner_smul_left,inner_smul_right,L2.inner_indicatorConstLp_indicatorConstLp _ _ (cell_finite e a) (cell_finite e b),
    map_inv₀,Complex.conj_ofReal]
  by_cases hab : a = b
  · subst b
    rw [inter_self,cell_volume he,Complex.real_smul]
    simp only [RCLike.inner_apply,ite_true,Complex.ofReal_pow,mul_one,map_one]
    have hn : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
    field_simp
  rw [disjoint_iff_inter_eq_empty.mp (pairwise_disjoint_softEdgeCell he hab)]
  simp [hab]

theorem projection_sum (he : 0 < e) (f : H) :
    Summable (fun a => ‖cellProjection e f a‖^2) ∧
    ∑' a, ‖cellProjection e f a‖^2 ≤ ‖f‖^2 := by
  simp_rw [← basis_inner]
  exact ⟨(basis_on he).inner_products_summable f,(basis_on he).tsum_inner_products_le f⟩

theorem mem_iff_sum (F : Site → ℂ) :
    Memℓp F 2 ↔ Summable (fun a => ‖F a‖^2) := by
  rw [memℓp_gen_iff (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp

theorem mem_embed (he : 0 < e) (F : Site → ℂ) :
    MemLp (cellEmbedding e F) 2 volume ↔ Memℓp F 2 := by
  have hm := (measurable_cellEmbedding e F).aestronglyMeasurable (μ := volume)
  rw [memLp_two_iff_integrable_sq_norm hm]
  rw [show Integrable (fun z => ‖cellEmbedding e F z‖^2) volume ↔
    HasFiniteIntegral (fun z => ‖cellEmbedding e F z‖^2) volume from
    ⟨fun h => h.2,fun h => ⟨hm.norm.pow 2,h⟩⟩,hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun _ => sq_nonneg _),lintegral_cellEmbedding_sq he,mem_iff_sum]
  constructor
  · intro h
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal h.ne
  · intro h
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h]
    exact ENNReal.ofReal_lt_top

theorem embed_norm (he : 0 < e) (F : Site → ℂ) {g : H} (hg : g =ᵐ[volume] cellEmbedding e F) :
    ‖g‖^2 = ∑' a, ‖F a‖^2 := by
  have h := (mem_iff_sum F).mp ((mem_embed he F).mp ((Lp.memLp g).ae_eq hg))
  rw [FK.norm_sq_rep g hg,integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    ((measurable_cellEmbedding e F).aestronglyMeasurable.norm.pow 2),
    lintegral_cellEmbedding_sq he,← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ => sq_nonneg _)]

theorem projection_embed (he : 0 < e) {F : Site → ℂ} {g : H} (hg : g =ᵐ[volume] cellEmbedding e F) :
    cellProjection e g = F := by
  funext a
  have heq : g =ᵐ[volume.restrict (softEdgeCell e a)] fun _ => (e : ℂ)⁻¹ * F a := by
    filter_upwards [ae_restrict_of_ae hg,ae_restrict_mem (measurableSet_softEdgeCell e a)] with x hx ha
    rw [hx,cellEmbedding_on_cell he F ha]
  rw [cellProjection,integral_congr_ae heq,setIntegral_const,cell_volume he,Complex.real_smul,
    Complex.ofReal_pow]
  have hn : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  field_simp


theorem mem_projection (he : 0 < e) (f : H) :
    MemLp (cellEmbedding e (cellProjection e f)) 2 volume :=
  (mem_embed he _).mpr ((mem_iff_sum _).mpr (projection_sum he f).1)

theorem embedding_add (e : ℝ) (F G : Site → ℂ) :
    cellEmbedding e (F+G) = cellEmbedding e F + cellEmbedding e G := by
  ext z
  simp only [cellEmbedding,Pi.add_apply,mul_add]
  split <;> simp

theorem embedding_smul (e : ℝ) (c : ℂ) (F : Site → ℂ) :
    cellEmbedding e (c • F) = c • cellEmbedding e F := by
  ext z
  simp only [cellEmbedding,Pi.smul_apply,smul_eq_mul]
  split <;> simp [mul_left_comm]

def projectPos (he : 0 < e) : H →L[ℂ] H := by
  let L : H →ₗ[ℂ] H :=
    { toFun f := (mem_projection he f).toLp _
      map_add' f g := by
        have hh : cellProjection e (f+g) = cellProjection e f + cellProjection e g := by
          ext a
          simp only [← basis_inner,Pi.add_apply,inner_add_right]
        apply Lp.ext
        refine (mem_projection he (f+g)).coeFn_toLp.trans ?_
        rw [hh,embedding_add]
        exact ((Lp.coeFn_add ..).trans ((mem_projection he f).coeFn_toLp.add
          (mem_projection he g).coeFn_toLp)).symm
      map_smul' c f := by
        have hh : cellProjection e (c • f) = c • cellProjection e f := by
          ext a
          simp only [← basis_inner,Pi.smul_apply,inner_smul_right,smul_eq_mul]
        apply Lp.ext
        refine (mem_projection he (c • f)).coeFn_toLp.trans ?_
        rw [hh,embedding_smul]
        exact ((Lp.coeFn_smul c ((mem_projection he f).toLp _)).trans
          ((mem_projection he f).coeFn_toLp.fun_comp (fun z : ℂ => c • z))).symm }
  refine L.mkContinuous 1 fun f => ?_
  rw [one_mul]
  have h : ‖L f‖^2 ≤ ‖f‖^2 :=
    (embed_norm he _ (mem_projection he f).coeFn_toLp).trans_le (projection_sum he f).2
  nlinarith [norm_nonneg f]

def project (e : ℝ) : H →L[ℂ] H := if he : 0 < e then projectPos he else 0

theorem project_ae (he : 0 < e) (f : H) :
    project e f =ᵐ[volume] cellEmbedding e (cellProjection e f) := by
  rw [project,dif_pos he]
  exact (mem_projection he f).coeFn_toLp

theorem project_eq (he : 0 < e) {F : Site → ℂ} {g : H} (hg : g =ᵐ[volume] cellEmbedding e F) :
    project e g = g := by
  apply Lp.ext
  apply (project_ae he g).trans
  rw [projection_embed he hg]
  exact hg.symm

theorem project_norm (he : 0 < e) (f : H) : ‖project e f‖ ≤ ‖f‖ := by
  have h := (embed_norm he _ (project_ae he f)).trans_le (projection_sum he f).2
  nlinarith [norm_nonneg f]

end KPZJT.Mesh
