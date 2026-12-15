import KPZJT.Proofs.TestDomain
noncomputable section
open MeasureTheory Set Filter TauCeti.Semigroups MagneticSchrodinger
open scoped Topology LinearPMap NNReal InnerProductSpace
namespace KPZJT.FK
section Hilbert

variable {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : D →L[ℂ] H} {q : D →L⋆[ℂ] D →L[ℂ] ℂ}
    (hi : Function.Injective ι) (hd : DenseRange ι)

theorem negative_graph (p : H × H) :
    p ∈ (-(formOperator ι q hi hd)).graph ↔
    ∃ x : D, ι x = p.1 ∧ ∀ v, q v x = ⟪ι v,-p.2⟫_ℂ := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨u,hu,h⟩
    obtain ⟨x,hx,hq⟩ := exists_preimage_formOperator hi hd (q := q) u
    rw [LinearPMap.neg_apply] at h
    rw [← h,neg_neg]
    exact ⟨x,hx.trans hu,hq⟩
  · rintro ⟨x,hx,hq⟩
    refine ⟨⟨_,x,hx,-p.2,hq⟩,rfl,?_⟩
    rw [LinearPMap.neg_apply,formOperator_apply_eq hi hd _ hx hq,neg_neg]

variable {a : ℝ} (hc : ∀ x : D, ‖x‖^2 ≤ 2 * ((q x x).re + a * ‖ι x‖^2))
include hc

theorem lift_estimate {p : H × H} {x : D}
    (hx : ι x = p.1) (hq : ∀ v, q v x = ⟪ι v,-p.2⟫_ℂ) :
    ‖x‖^2 ≤ 2 * ‖p.1‖ * ‖a • p.1 - p.2‖ := by
  have h := (Complex.re_le_norm ⟪p.1,a • p.1 - p.2⟫_ℂ).trans (norm_inner_le_norm _ _)
  rw [inner_sub_right, ← Complex.coe_smul,inner_smul_right, Complex.sub_re,
    Complex.re_ofReal_mul,← RCLike.re_to_complex, ← norm_sq_eq_re_inner,Complex.coe_smul] at h
  specialize hc x
  rw [hq,hx,inner_neg_right,Complex.neg_re] at hc
  linarith

theorem closed_negative_graph [CompleteSpace D] :
    (-(formOperator ι q hi hd)).IsClosed := by
  apply IsSeqClosed.isClosed
  intro p y hp hy
  choose x hx he using fun n => (negative_graph hi hd (q := q) (p n)).mp (hp n)
  have h₁ := cauchySeq_iff_tendsto_dist_atTop_0.mp hy.fst_nhds.cauchySeq
  have h₂ := cauchySeq_iff_tendsto_dist_atTop_0.mp
    (((tendsto_const_nhds (x := a)).smul hy.fst_nhds).sub hy.snd_nhds).cauchySeq
  have h₃ := (((tendsto_const_nhds (x := (2 : ℝ))).mul h₁).mul h₂).sqrt
  rw [mul_zero, Real.sqrt_zero] at h₃
  have hC : CauchySeq x := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₃
      (fun _ => dist_nonneg) ?_
    rintro ⟨m,n⟩
    simp only [dist_eq_norm,← sub_sub_sub_comm (a • (p m).1) (a • (p n).1),
      ← smul_sub]
    apply Real.le_sqrt_of_sq_le
    exact lift_estimate hc (p := p m - p n) (x := x m - x n)
      (by rw [map_sub,hx,hx];rfl) (fun v => by
        rw [map_sub,he,he,← inner_sub_right,Prod.snd_sub,neg_sub_neg,neg_sub])
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hC
  apply (negative_graph hi hd y).mpr
  refine ⟨z,tendsto_nhds_unique (ι.continuous.continuousAt.tendsto.comp hz)
    (hy.fst_nhds.congr (fun n => (hx n).symm)),fun v => ?_⟩
  exact tendsto_nhds_unique ((q v).continuous.continuousAt.tendsto.comp hz)
    (((tendsto_const_nhds (x := ι v)).inner (𝕜 := ℂ) hy.snd_nhds.neg).congr
      (fun n => (he n v).symm))

theorem unique_negative_graph {p r : H × H}
    (hp : p ∈ (-(formOperator ι q hi hd)).graph)
    (hr : r ∈ (-(formOperator ι q hi hd)).graph)
    (he : a • p.1 - p.2 = a • r.1 - r.2) : p = r := by
  obtain ⟨x,hx,hq⟩ := (negative_graph hi hd (q := q) (p-r)).mp
    (Submodule.sub_mem _ hp hr)
  have h := lift_estimate hc hx hq
  rw [Prod.fst_sub,Prod.snd_sub,smul_sub,sub_sub_sub_comm,he,sub_self,norm_zero,mul_zero] at h
  have hz : x = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg x])
  rw [hz,map_zero,Prod.fst_sub] at hx
  have h₁ := sub_eq_zero.mp hx.symm
  rw [h₁] at he
  exact Prod.ext h₁ (sub_right_inj.mp he)

end Hilbert


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [FiniteDimensional ℝ E]
    {n : ℕ} (dirs : Fin n → E) (w : E → ℝ) (hw : Continuous w)
    (B : schrodingerFormDomain dirs w hw →L[ℂ] SpectralL2 E)

def driftForm :=
  schrodingerForm dirs w hw + (innerSL ℂ).bilinearComp (schrodingerEmbedding dirs w hw) B

theorem drift_coercive (a : ℝ) (ha : 1 + ‖B‖^2 ≤ a) (x : schrodingerFormDomain dirs w hw) :
    ‖x‖^2 ≤ 2 * ((driftForm dirs w hw B x x).re + a * ‖schrodingerEmbedding dirs w hw x‖^2) := by
  let ι := schrodingerEmbedding dirs w hw
  have h₁ : ‖x‖^2 = (schrodingerForm dirs w hw x x).re + ‖ι x‖^2 := by
    change ‖x.val‖ ^ 2 = (⟪x.val.snd, x.val.snd⟫_ℂ).re + ‖x.val.fst‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2, ← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ), add_comm]
  have h₂ := (Complex.re_le_norm (-⟪ι x,B x⟫_ℂ)).trans ((norm_neg _).le.trans
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (B.le_opNorm x) (norm_nonneg _))))
  rw [Complex.neg_re] at h₂
  change ‖x‖^2 ≤ 2 * ((schrodingerForm dirs w hw x x + ⟪ι x,B x⟫_ℂ).re + a * ‖ι x‖^2)
  rw [Complex.add_re]
  nlinarith only [h₁,h₂,sq_nonneg (‖x‖ - ‖ι x‖ * ‖B‖),sq_nonneg (‖ι x‖ * ‖B‖),
    mul_le_mul_of_nonneg_right ha (sq_nonneg ‖ι x‖)]

end KPZJT.FK
