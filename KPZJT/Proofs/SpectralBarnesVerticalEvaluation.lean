import KPZJT.Proofs.SpectralBarnesChamber

noncomputable section

open Set Filter
open scoped Topology

namespace KPZJT

set_option maxHeartbeats 1000000

private def verticalInterpolation {n : ℕ} (q : BarnesParams n) (z : ℂ) : BarnesParams n :=
  ((q.1.re : ℂ)+z*q.1.im, (q.2.1.re : ℂ)+z*q.2.1.im,
    fun i => ((q.2.2 i).re : ℂ)+z*(q.2.2 i).im)

private theorem verticalInterpolation_I {n : ℕ} (q : BarnesParams n) :
    verticalInterpolation q Complex.I = q := by
  have h (z : ℂ) : (z.re : ℂ)+Complex.I*z.im = z := by
    apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  exact Prod.ext (h q.1) (Prod.ext (h q.2.1) (funext fun i => h (q.2.2 i)))

private theorem verticalInterpolation_real {n : ℕ} (q : BarnesParams n) (z : ℝ) :
    verticalInterpolation q (z : ℂ) =
      (((q.1.re+z*q.1.im : ℝ) : ℂ), ((q.2.1.re+z*q.2.1.im : ℝ) : ℂ),
        fun i => (((q.2.2 i).re+z*(q.2.2 i).im : ℝ) : ℂ)) := by
  unfold verticalInterpolation
  push_cast
  rfl

private theorem verticalInterpolation_chamber {d : ℕ} (q : BarnesParams (d+1)) (z : ℂ) :
    verticalChamber (verticalInterpolation q z) ↔
      0 < (2*q.1+q.2.2 0).re + (2*q.1+q.2.2 0).im*z.re ∧
      0 < (2*q.2.1-q.2.2 (Fin.last d)).re + (2*q.2.1-q.2.2 (Fin.last d)).im*z.re ∧
      (∀ i, 0 < -(barnesDelta q i).re - (barnesDelta q i).im*z.re) := by
  have hi (i : Fin d) : (barnesDelta (verticalInterpolation q z) i).re =
      (barnesDelta q i).re + (barnesDelta q i).im*z.re := by
    simp [barnesDelta,verticalInterpolation,Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.sub_im]
    ring
  have ha : (2*(verticalInterpolation q z).1+(verticalInterpolation q z).2.2 0).re =
      (2*q.1+q.2.2 0).re + (2*q.1+q.2.2 0).im*z.re := by
    simp [verticalInterpolation,Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im]
    ring
  have hb : (2*(verticalInterpolation q z).2.1-(verticalInterpolation q z).2.2 (Fin.last d)).re =
      (2*q.2.1-q.2.2 (Fin.last d)).re + (2*q.2.1-q.2.2 (Fin.last d)).im*z.re := by
    simp [verticalInterpolation,Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.sub_im,Complex.mul_im]
    ring
  simp only [verticalChamber,ha,hb,hi]
  simp_rw [sub_eq_add_neg,← neg_add,neg_pos]

private theorem verticalInterpolation_domain_eq {d : ℕ} (q : BarnesParams (d+1)) :
    {z | verticalChamber (verticalInterpolation q z)} =
      {z | 0 < (2*q.1+q.2.2 0).re+(2*q.1+q.2.2 0).im*z.re} ∩
      {z | 0 < (2*q.2.1-q.2.2 (Fin.last d)).re+(2*q.2.1-q.2.2 (Fin.last d)).im*z.re} ∩
      ⋂ i : Fin d, {z | 0 < -(barnesDelta q i).re-(barnesDelta q i).im*z.re} := by
  ext z
  simp only [verticalInterpolation_chamber,mem_ofPred_eq,mem_inter_iff,mem_iInter,and_assoc]

private theorem convex_positive_affine_real (A B : ℝ) : Convex ℝ {z : ℂ | 0 < A+B*z.re} := by
  intro x hx y hy a b ha hb hab
  have hu : 0 < A+B*x.re := hx
  have hv : 0 < A+B*y.re := hy
  change 0 < A+B*(a • x+b • y).re
  simp only [Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  have he : A+B*(a*x.re+b*y.re) = a*(A+B*x.re)+b*(A+B*y.re) := by
    calc
      _ = (a+b)*A+B*(a*x.re+b*y.re) := by rw [hab,one_mul]
      _ = _ := by ring
  rw [he]
  have h : 0 < a ∨ 0 < b := by
    rcases ha.eq_or_lt with h | h
    · right
      linarith
    · exact Or.inl h
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos h hu) (mul_nonneg hb hv.le)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hu.le) (mul_pos h hv)

/-- The evaluated vertical Barnes integral agrees with the Brownian numerator
throughout the complex vertical chamber. -/
theorem barnesVertical_evaluation {L : ℝ} (hL : 0 < L) {d : ℕ} (p : Partition L (d+1))
    (q : BarnesParams (d+1)) (hq : verticalChamber q) :
    barnesContourValue p.width q (verticalBarnesFamily (d+1)) =
      Complex.Gamma (q.1+q.2.1)*brownianExtension p q := by
  let P := verticalInterpolation q
  let U := {z | verticalChamber (P z)}
  have hP : Differentiable ℂ P := by unfold P verticalInterpolation; fun_prop
  have hUOpen : IsOpen U := by
    unfold U P
    rw [verticalInterpolation_domain_eq]
    apply IsOpen.inter (IsOpen.inter _ _) (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop))
    · exact isOpen_lt continuous_const (by fun_prop)
    · exact isOpen_lt continuous_const (by fun_prop)
  have hUConn : IsPreconnected U := by
    apply Convex.isPreconnected
    unfold U P
    rw [verticalInterpolation_domain_eq]
    refine ((convex_positive_affine_real _ _).inter (convex_positive_affine_real _ _)).inter (convex_iInter fun i => ?_)
    simpa only [sub_eq_add_neg,neg_mul] using
      convex_positive_affine_real (-(barnesDelta q i).re) (-(barnesDelta q i).im)
  have h0 : (0 : ℂ) ∈ U := by
    change verticalChamber (verticalInterpolation q 0)
    rw [verticalInterpolation_chamber]
    simpa only [Complex.zero_re,mul_zero,add_zero,sub_zero,neg_pos,verticalChamber] using hq
  have hI : Complex.I ∈ U := by
    change verticalChamber (verticalInterpolation q Complex.I)
    rwa [verticalInterpolation_I]
  let A := fun z => barnesContourValue p.width (P z) (verticalBarnesFamily (d+1))
  let B := fun z => Complex.Gamma ((P z).1+(P z).2.1)*brownianExtension p (P z)
  have hA : AnalyticOnNhd ℂ A U :=
    (differentiableOn_verticalBarnes_line p.width p.width_pos P hP hUOpen (fun _ hz => hz)).analyticOnNhd hUOpen
  have hB : AnalyticOnNhd ℂ B U := by
    apply DifferentiableOn.analyticOnNhd _ hUOpen
    intro z hz
    have hd₁ := Complex.differentiableAt_Gamma ((P z).1+(P z).2.1)
      (fun n hn => (verticalChamber_mem_barnesDomain hz).2.2.2 ⟨n,hn.symm⟩)
    have hd₂ : DifferentiableAt ℂ (fun z => (P z).1+(P z).2.1) z := by fun_prop
    exact ((hd₁.comp z hd₂).mul ((brownianExtension_differentiable hL p _).comp z (hP z))).differentiableWithinAt
  have hEq (r : ℝ) (hr : (r : ℂ) ∈ U) : A (r : ℂ) = B (r : ℂ) := by
    let u := q.1.re+r*q.1.im
    let v := q.2.1.re+r*q.2.1.im
    let ell := fun i => (q.2.2 i).re+r*(q.2.2 i).im
    have heq := verticalInterpolation_real q r
    change P (r : ℂ) = ((u : ℂ),(v : ℂ),fun i => (ell i : ℂ)) at heq
    have hs := verticalChamber_sum_re_pos hr
    change verticalChamber (P (r : ℂ)) at hr
    rw [heq] at hs hr
    unfold A B
    have hv := barnesVertical_of_liouvilleSpectralExpansion liouvilleSpectralExpansion hL p u v ell hr
    change barnesContourValue p.width ((u : ℂ),(v : ℂ),fun i => (ell i : ℂ))
      (verticalBarnesFamily (d+1)) = _ at hv
    rw [heq,hv]
    rw [(amplitude_bridge_identity hL p _ _ _ hs).2,(zeroMode_evaluation hL p _ _ _ hs).2]
    rfl
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h : Tendsto Complex.ofReal (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto
      rw [Complex.ofReal_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      simp_all
  have hf : ∃ᶠ z in 𝓝[≠] (0 : ℂ), A z = B z := by
    apply ht.frequently
    exact ((ht.mono_right nhdsWithin_le_nhds).eventually (hUOpen.mem_nhds h0)).mono hEq |>.frequently
  have h := hA.eqOn_of_preconnected_of_frequently_eq hB hUConn h0 hf hI
  simpa only [A,B,P,verticalInterpolation_I] using h

end KPZJT
