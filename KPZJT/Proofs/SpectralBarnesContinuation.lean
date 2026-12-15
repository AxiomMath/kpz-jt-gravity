import KPZJT.Proofs.SpectralBarnesParameterIntegral
import KPZJT.Proofs.SpectralBarnesVerticalEvaluation

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace KPZJT
set_option maxHeartbeats 2000000

private theorem isOpen_verticalChamber (d : ℕ) : IsOpen {q : BarnesParams (d+1) | verticalChamber q} := by
  rw [show {q : BarnesParams (d+1) | verticalChamber q} =
    ({q : BarnesParams (d+1) | 0 < (2*q.1+q.2.2 0).re} ∩
    {q : BarnesParams (d+1) | 0 < (2*q.2.1-q.2.2 (Fin.last d)).re} ∩
    ⋂ i : Fin d, {q : BarnesParams (d+1) | (barnesDelta q i).re < 0}) by
      ext q
      simp [verticalChamber,and_assoc]]
  exact (IsOpen.inter (isOpen_lt continuous_const (by fun_prop)) (isOpen_lt continuous_const (by fun_prop))).inter
    (isOpen_iInter_of_finite fun i => isOpen_lt (by unfold barnesDelta; fun_prop) continuous_const)

private theorem exists_verticalChamber (d : ℕ) : ∃ q : BarnesParams (d+1), verticalChamber q := by
  let q : BarnesParams (d+1) := (1,(d : ℂ)+1,fun i => i.val)
  refine ⟨q,?_,?_,fun i => ?_⟩
  · norm_num [q,Complex.mul_re,Complex.add_re]
  · simp only [q,Complex.sub_re,Complex.mul_re,Complex.add_re,Complex.natCast_re,
      Complex.one_re,Complex.one_im,Complex.add_im,Fin.val_last]
    norm_num
    linarith [Nat.cast_nonneg (α := ℝ) d]
  · simp only [barnesDelta,q,Complex.sub_re,Complex.natCast_re,Fin.val_castSucc,Fin.val_succ]
    rw [Nat.cast_add,Nat.cast_one]
    linarith

/-- Contour independence, once established for a fixed partition, extends the evaluated
vertical Barnes integral throughout the nonresonant parameter domain. -/
theorem barnesEvaluation_of_independence {L : ℝ} (hL : 0 < L) {d : ℕ} (p : Partition L (d+1))
    (hInd : ∀ q ∈ barnesDomain d, ∀ C D : BarnesContourFamily (d+1),
        BarnesAdmissible p.width q C → BarnesAdmissible p.width q D →
        barnesContourValue p.width q C = barnesContourValue p.width q D) :
    ∀ q ∈ barnesDomain d, ∀ C, BarnesAdmissible p.width q C →
      barnesContourValue p.width q C = Complex.Gamma (q.1+q.2.1)*brownianExtension p q := by
  classical
  let D := fun q (hq : q ∈ barnesDomain d) => (exists_barnes_admissible p.width p.width_pos q hq).choose
  have hD (q : BarnesParams (d+1)) (hq : q ∈ barnesDomain d) :
      BarnesAdmissible p.width q (D q hq) := (exists_barnes_admissible p.width p.width_pos q hq).choose_spec
  let J := fun q => if hq : q ∈ barnesDomain d then barnesContourValue p.width q (D q hq) else 0
  have hJ (q : BarnesParams (d+1)) (hq : q ∈ barnesDomain d) (C : BarnesContourFamily (d+1))
      (hC : BarnesAdmissible p.width q C) : J q = barnesContourValue p.width q C := by
    rw [show J q = barnesContourValue p.width q (D q hq) by exact dite_eq_left hq]
    exact hInd q hq _ _ (hD q hq) hC
  intro q hq C hC
  obtain ⟨q₀,hq₀⟩ := exists_verticalChamber d
  have h₀ := verticalChamber_mem_barnesDomain hq₀
  let P := barnesParameterLine q₀ q
  let U := P ⁻¹' barnesDomain d
  have hP : Differentiable ℂ P := by unfold P barnesParameterLine; fun_prop
  have hU : IsOpen U := (isOpen_barnesDomain d).preimage hP.continuous
  have hUConn : IsPreconnected U := by
    have h := (barnesParameterLine_exceptional_countable (q := q) h₀).isPathConnected_compl_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)
    have hU' : IsPathConnected U := by simpa only [U,P,compl_compl] using h
    exact hU'.isConnected.isPreconnected
  have hP₀ : P 0 = q₀ := by simp [P,barnesParameterLine]
  have hP₁ : P 1 = q := by simp [P,barnesParameterLine]
  have hU₀ : (0 : ℂ) ∈ U := by change P 0 ∈ barnesDomain d; rwa [hP₀]
  have hU₁ : (1 : ℂ) ∈ U := by change P 1 ∈ barnesDomain d; rwa [hP₁]
  let F := fun z => J (P z)
  let G := fun z => Complex.Gamma ((P z).1+(P z).2.1)*brownianExtension p (P z)
  have hF : AnalyticOnNhd ℂ F U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    obtain ⟨D,r,hr,g,hg,hLoc⟩ := exists_local_barnes_family p.width p.width_pos (P z) hz
    let V := U ∩ P ⁻¹' Metric.ball (P z) r
    have hV : IsOpen V := hU.inter (Metric.isOpen_ball.preimage hP.continuous)
    have hzV : z ∈ V := ⟨hz,show P z ∈ Metric.ball (P z) r from Metric.mem_ball_self hr⟩
    have hD := differentiableOn_barnesContourValue_line p.width D P hV hP hg
      (fun w hw => hLoc (P w) hw.2)
    refine (((hD z hzV).differentiableAt (hV.mem_nhds hzV)).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hV.mem_nhds hzV] with w hw
    exact hJ (P w) hw.1 D (hLoc (P w) hw.2).1
  have hG : AnalyticOnNhd ℂ G U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    have hGood : P z ∈ barnesDomain d := hz
    have hGamma := Complex.differentiableAt_Gamma ((P z).1+(P z).2.1)
      (fun n hn => hGood.2.2.2 ⟨n,hn.symm⟩)
    have hPar : DifferentiableAt ℂ (fun w => (P w).1+(P w).2.1) z := by fun_prop
    exact ((hGamma.comp z hPar).mul ((brownianExtension_differentiable hL p _).comp z (hP z))).differentiableWithinAt
  have hEq : F =ᶠ[𝓝 0] G := by
    have hN : {z : ℂ | verticalChamber (P z)} ∈ 𝓝 0 :=
      ((isOpen_verticalChamber d).preimage hP.continuous).mem_nhds (by change verticalChamber (P 0); rwa [hP₀])
    filter_upwards [hN] with z hz
    have hAdm := verticalBarnesFamily_admissible_of_pos p.width p.width_pos (P z) hz
    exact (hJ (P z) (verticalChamber_mem_barnesDomain hz) _ hAdm).trans
      (barnesVertical_evaluation hL p (P z) hz)
  have hResult := hF.eqOn_of_preconnected_of_eventuallyEq hG hUConn hU₀ hEq hU₁
  change J (P 1) = Complex.Gamma ((P 1).1+(P 1).2.1)*brownianExtension p (P 1) at hResult
  rw [hP₁, hJ q hq C hC] at hResult
  exact hResult

end KPZJT
