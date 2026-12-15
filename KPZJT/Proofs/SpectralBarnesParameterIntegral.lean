import KPZJT.Proofs.SpectralBarnesAdmissible
import KPZJT.Proofs.SpectralHolomorphicIntegral

noncomputable section

open Set MeasureTheory Filter
open scoped Topology BigOperators

namespace KPZJT
set_option maxHeartbeats 2000000

private theorem differentiableAt_barnesPullback_parameter {d : ℕ}
    (tau : Fin (d+1) → ℝ) (C : BarnesContourFamily (d+1)) (s : Fin (d+1) → ℝ)
    {q : ℂ → BarnesParams (d+1)} {z : ℂ} (hd : DifferentiableAt ℂ q z)
    (hq : avoidsBarnesGammaPoles (q z) (C.point s)) :
    DifferentiableAt ℂ (fun p => barnesPullback tau (q p) C s) z := by
  unfold barnesPullback barnesIntegrand
  refine (((?_ : DifferentiableAt ℂ (fun p : ℂ => Complex.exp
      ((∑ i, (tau i : ℂ) * (((q p).2.2 i)^2 + (C.point s i)^2)) / 4)) z).mul_const
      _).mul ?_ |>.mul ?_).mul_const _
  · fun_prop
  · refine DifferentiableAt.fun_finsetProd (𝕜 := ℂ) (f := fun a p =>
      Complex.Gamma ((q p).1 + ((q p).2.2 0 + barnesSign a * C.point s 0) / 2) *
      Complex.Gamma ((q p).2.1 - ((q p).2.2 (Fin.last d) + barnesSign a * C.point s (Fin.last d)) / 2)) ?_
    intro a _
    let A := fun p => (q p).1 + ((q p).2.2 0 + barnesSign a * C.point s 0) / 2
    let B := fun p => (q p).2.1 - ((q p).2.2 (Fin.last d) + barnesSign a * C.point s (Fin.last d)) / 2
    have hA : DifferentiableAt ℂ A z := by unfold A; fun_prop
    have hB : DifferentiableAt ℂ B z := by unfold B; fun_prop
    exact ((Complex.differentiableAt_Gamma (A z) (fun n hn => hq.1 a ⟨n,hn.symm⟩)).comp z hA).mul
      ((Complex.differentiableAt_Gamma (B z) (fun n hn => hq.2.1 a ⟨n,hn.symm⟩)).comp z hB)
  · refine DifferentiableAt.fun_finsetProd (𝕜 := ℂ) (f := fun i p =>
      ∏ a : Bool, ∏ b : Bool, Complex.Gamma (barnesTransitionArg (q p) (C.point s) i a b)) ?_
    intro i _
    refine DifferentiableAt.fun_finsetProd (𝕜 := ℂ) (f := fun a p =>
      ∏ b : Bool, Complex.Gamma (barnesTransitionArg (q p) (C.point s) i a b)) ?_
    intro a _
    refine DifferentiableAt.fun_finsetProd (𝕜 := ℂ) (f := fun b p =>
      Complex.Gamma (barnesTransitionArg (q p) (C.point s) i a b)) ?_
    intro b _
    let A := fun p => barnesTransitionArg (q p) (C.point s) i a b
    have hA : DifferentiableAt ℂ A z := by unfold A barnesTransitionArg barnesDelta; fun_prop
    exact (Complex.differentiableAt_Gamma (A z) (fun n hn => hq.2.2 i a b ⟨n,hn.symm⟩)).comp z hA

/-- The fixed contour integral is holomorphic along any complex parameter curve on
which the family is admissible and the pullbacks share an integrable majorant. -/
theorem differentiableOn_barnesContourValue_line {d : ℕ}
    (tau : Fin (d+1) → ℝ) (C : BarnesContourFamily (d+1)) (q : ℂ → BarnesParams (d+1))
    {U : Set ℂ} (hU : IsOpen U) (hq : Differentiable ℂ q)
    {g : (Fin (d+1) → ℝ) → ℝ} (hg : Integrable g)
    (hData : ∀ z ∈ U, BarnesAdmissible tau (q z) C ∧ ∀ s, ‖barnesPullback tau (q z) C s‖ ≤ g s) :
    DifferentiableOn ℂ (fun z => barnesContourValue tau (q z) C) U := by
  intro z hz
  obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp hU z hz
  have hF : DifferentiableAt ℂ (fun w => ∫ s, barnesPullback tau (q w) C s) z := by
    apply differentiableAt_integral_of_complex_disk_bound hr
      (fun w => barnesPullback_measurable tau (q w) C) hg
    · intro s w hw
      exact (differentiableAt_barnesPullback_parameter tau C s (hq w)
        ((hData w (hrU hw)).1.noGammaPoles s)).differentiableWithinAt
    · exact fun w hw => (hData w (hrU hw)).2
  have hrG (i : Fin d) : DifferentiableAt ℂ (fun w => reciprocalGamma (-barnesDelta (q w) i)) z :=
    (Complex.differentiable_one_div_Gamma _).comp z (by unfold barnesDelta; fun_prop)
  unfold barnesContourValue
  exact (((DifferentiableAt.fun_finsetProd fun i _ => hrG i).const_mul _).mul hF).differentiableWithinAt

end KPZJT
