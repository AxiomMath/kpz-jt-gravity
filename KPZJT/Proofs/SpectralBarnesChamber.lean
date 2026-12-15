import KPZJT.Proofs.SpectralBarnes
import KPZJT.Proofs.SpectralBarnesGrowth
import KPZJT.Proofs.SpectralBarnesVertical
import KPZJT.Proofs.SpectralHolomorphicIntegral
import KPZJT.Proofs.SpectralLiouvilleHeat
import Mathlib.Analysis.Analytic.IsolatedZeros

noncomputable section

open Set MeasureTheory Filter Metric
open scoped Topology BigOperators

namespace KPZJT

set_option maxHeartbeats 1000000

private abbrev NumeratorIndex (d : ℕ) := (Bool ⊕ Bool) ⊕ (Fin d × Bool × Bool)

private def numeratorArg {d : ℕ} (q : BarnesParams (d+1)) (w : Fin (d+1) → ℂ) :
    NumeratorIndex d → ℂ
  | .inl (.inl a) => q.1 + (q.2.2 0 + barnesSign a * w 0)/2
  | .inl (.inr a) => q.2.1 - (q.2.2 (Fin.last d) + barnesSign a * w (Fin.last d))/2
  | .inr (i,a,b) => barnesTransitionArg q w i a b

private def imaginaryCoordinate {n : ℕ} (s : Fin n → ℝ) (i : Fin n) : ℂ := Complex.I*(s i : ℂ)

private theorem numeratorArg_product {d : ℕ} (q : BarnesParams (d+1)) (w : Fin (d+1) → ℂ) :
    (∏ i, Complex.Gamma (numeratorArg q w i)) =
    (∏ a : Bool, Complex.Gamma (q.1 + (q.2.2 0 + barnesSign a * w 0)/2) *
      Complex.Gamma (q.2.1 - (q.2.2 (Fin.last d) + barnesSign a * w (Fin.last d))/2)) *
      (∏ i : Fin d, ∏ a : Bool, ∏ b : Bool, Complex.Gamma (barnesTransitionArg q w i a b)) := by
  simp only [Fintype.prod_sum_type,Fintype.prod_prod_type,numeratorArg,Finset.prod_mul_distrib]

private theorem numeratorArg_re {d : ℕ} (q : BarnesParams (d+1)) (s : Fin (d+1) → ℝ)
    (i : NumeratorIndex d) :
    (numeratorArg q (imaginaryCoordinate s) i).re = (numeratorArg q 0 i).re := by
  rcases i with (a | a) | ⟨i,a,b⟩
  · cases a <;> simp [numeratorArg,imaginaryCoordinate,barnesSign,Complex.mul_re]
  · cases a <;> simp [numeratorArg,imaginaryCoordinate,barnesSign,Complex.mul_re]
  · cases a <;> cases b <;> simp [numeratorArg,barnesTransitionArg,imaginaryCoordinate,barnesSign,Complex.mul_re]

private theorem numeratorArg_positive {d : ℕ} {q : BarnesParams (d+1)} (hq : verticalChamber q)
    (i : NumeratorIndex d) : 0 < (numeratorArg q 0 i).re := by
  rcases i with (a | a) | ⟨i,a,b⟩
  · have h := hq.1
    simp [numeratorArg,Complex.add_re,Complex.mul_re,Complex.div_ofNat_re] at h ⊢
    linarith
  · have h := hq.2.1
    simp [numeratorArg,Complex.sub_re,Complex.mul_re,Complex.div_ofNat_re] at h ⊢
    linarith
  · have h := hq.2.2 i
    simp [numeratorArg,barnesTransitionArg,Complex.div_ofNat_re,Complex.neg_re] at h ⊢
    linarith

private theorem continuous_numeratorArg_left {d : ℕ} (w : Fin (d+1) → ℂ) (i : NumeratorIndex d) :
    Continuous (fun q : BarnesParams (d+1) => numeratorArg q w i) := by
  rcases i with (a | a) | ⟨i,a,b⟩ <;> simp only [numeratorArg,barnesTransitionArg,barnesDelta] <;> fun_prop

private theorem differentiable_numeratorArg_left {d : ℕ} (w : Fin (d+1) → ℂ) (i : NumeratorIndex d) :
    Differentiable ℂ (fun q : BarnesParams (d+1) => numeratorArg q w i) := by
  rcases i with (a | a) | ⟨i,a,b⟩ <;> simp only [numeratorArg,barnesTransitionArg,barnesDelta] <;> fun_prop

private theorem continuous_numeratorArg_right {d : ℕ} (q : BarnesParams (d+1)) (i : NumeratorIndex d) :
    Continuous (fun s : Fin (d+1) → ℝ => numeratorArg q (imaginaryCoordinate s) i) := by
  rcases i with (a | a) | ⟨i,a,b⟩ <;> simp only [numeratorArg,barnesTransitionArg,imaginaryCoordinate] <;> fun_prop

private theorem gamma_ne_pole_of_re_pos {z : ℂ} (hz : 0 < z.re) : ∀ n : ℕ, z ≠ -(n : ℂ) := by
  intro n hn
  rw [hn,Complex.neg_re,Complex.natCast_re] at hz
  exact (not_lt_of_ge (Nat.cast_nonneg n)) (neg_pos.mp hz)

private theorem gamma_measurable : Measurable Complex.Gamma := by
  apply ContinuousOn.measurable_of_countable_compl (s := nonpositiveIntegersᶜ) _
    (by simpa only [compl_compl,nonpositiveIntegers] using Set.countable_range (fun n : ℕ => -(n : ℂ)))
  intro z hz
  exact (Complex.continuousAt_Gamma z fun n hn => hz ⟨n,hn.symm⟩).continuousWithinAt

private theorem gammaReal_continuousOn_pos : ContinuousOn Real.Gamma (Ioi (0 : ℝ)) := by
  intro x hx
  have hc := (Complex.continuousAt_Gamma (x : ℂ) (gamma_ne_pole_of_re_pos (by simpa using hx))).comp
    (f := Complex.ofReal) Complex.continuous_ofReal.continuousAt
  simpa only [Function.comp_def,Complex.Gamma_ofReal,Complex.ofReal_re] using
    (Complex.continuous_re.continuousAt.comp hc).continuousWithinAt

private def verticalGaussianFactor {d : ℕ} (tau : Fin (d+1) → ℝ) (s : Fin (d+1) → ℝ) : ℝ :=
  ∏ i, Real.exp (-(tau i/4)*(s i)^2) * ‖reciprocalGamma (imaginaryCoordinate s i) *
    reciprocalGamma (-imaginaryCoordinate s i)‖

private def verticalExponentialConstant {d : ℕ} (tau : Fin (d+1) → ℝ) (q : BarnesParams (d+1)) : ℝ :=
  Real.exp (((∑ i, (tau i : ℂ) * q.2.2 i^2) / 4).re)

private def verticalConstant {d : ℕ} (tau : Fin (d+1) → ℝ) (q : BarnesParams (d+1)) : ℝ :=
  verticalExponentialConstant tau q * ∏ i, Real.Gamma (numeratorArg q 0 i).re

private theorem verticalPullback_factor {d : ℕ} (tau : Fin (d+1) → ℝ) (q : BarnesParams (d+1))
    (s : Fin (d+1) → ℝ) :
    barnesPullback tau q (verticalBarnesFamily (d+1)) s =
    Complex.exp ((∑ i, (tau i : ℂ) * (q.2.2 i^2+(imaginaryCoordinate s i)^2))/4) *
      (∏ i, reciprocalGamma (imaginaryCoordinate s i)*reciprocalGamma (-imaginaryCoordinate s i)) *
      (∏ i, Complex.Gamma (numeratorArg q (imaginaryCoordinate s) i)) * Complex.I^(d+1) := by
  have hp : (verticalBarnesFamily (d+1)).point s = imaginaryCoordinate s :=
    funext (verticalBarnesFamily_point s)
  rw [barnesPullback,barnesIntegrand,hp,numeratorArg_product]
  simp only [verticalBarnesFamily_derivative, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

private theorem verticalPullback_bound {d : ℕ} (tau : Fin (d+1) → ℝ)
    {q : BarnesParams (d+1)} (hq : verticalChamber q) (s : Fin (d+1) → ℝ) :
    ‖barnesPullback tau q (verticalBarnesFamily (d+1)) s‖ ≤ verticalConstant tau q * verticalGaussianFactor tau s := by
  have hexp : ‖Complex.exp ((∑ i, (tau i : ℂ) * (q.2.2 i^2+(imaginaryCoordinate s i)^2))/4)‖ =
      verticalExponentialConstant tau q * ∏ i, Real.exp (-(tau i/4)*(s i)^2) :=
    vertical_exponential_norm tau s q.2.2
  rw [verticalPullback_factor,norm_mul,norm_pow,Complex.norm_I,one_pow,mul_one,norm_mul,norm_mul,
    hexp,norm_prod,norm_prod]
  have hprod : (∏ i, ‖Complex.Gamma (numeratorArg q (imaginaryCoordinate s) i)‖) ≤
      ∏ i, Real.Gamma (numeratorArg q 0 i).re := by
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    have hr := numeratorArg_re q s i
    have hp := numeratorArg_positive hq i
    rw [← hr] at hp ⊢
    exact norm_Gamma_le_real_of_positive_re hp
  simp only [verticalConstant,verticalExponentialConstant,verticalGaussianFactor,Finset.prod_mul_distrib]
  exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq (by ring)

private theorem continuousOn_verticalConstant {d : ℕ} (t : Fin (d+1) → ℝ) :
    ContinuousOn (verticalConstant t) {q | verticalChamber q} := by
  have hE : Continuous (verticalExponentialConstant t) := by unfold verticalExponentialConstant; fun_prop
  refine hE.continuousOn.mul (continuousOn_finsetProd _ fun i _ => ?_)
  exact gammaReal_continuousOn_pos.comp (Complex.continuous_re.comp (continuous_numeratorArg_left 0 i)).continuousOn
    (fun _ hq => numeratorArg_positive hq i)

theorem verticalPullback_majorized {d : ℕ} (t : Fin (d+1) → ℝ) (ht : ∀ i, 0 < t i)
    {K : Set (BarnesParams (d+1))} (hK : IsCompact K) (hKC : K ⊆ {q | verticalChamber q}) :
    ∃ g : (Fin (d+1) → ℝ) → ℝ, Integrable g volume ∧
      ∀ q ∈ K, ∀ s, ‖barnesPullback t q (verticalBarnesFamily (d+1)) s‖ ≤ g s := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn ((continuousOn_verticalConstant t).mono hKC)
  have hI : Integrable (verticalGaussianFactor t) := by
    let f (i : Fin (d+1)) (r : ℝ) := Real.exp (-(t i/4)*r^2) *
      ‖reciprocalGamma (Complex.I*(r : ℂ)) * reciprocalGamma (-(Complex.I*(r : ℂ)))‖
    have hF (i : Fin (d+1)) : Integrable (f i) (volume : Measure ℝ) :=
      verticalGaussian_integrable (div_pos (ht i) (by norm_num : (0 : ℝ) < 4))
    exact Integrable.fintype_prod (f := f) (μ := fun _ : Fin (d+1) => (volume : Measure ℝ)) hF
  have hNonneg (s : Fin (d+1) → ℝ) : 0 ≤ verticalGaussianFactor t s := by
    unfold verticalGaussianFactor
    exact Finset.prod_nonneg fun i _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  refine ⟨fun s => B*verticalGaussianFactor t s, hI.const_mul B, fun q hq s => ?_⟩
  exact (verticalPullback_bound t (hKC hq) s).trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (hB q hq)) (hNonneg s))

private theorem measurable_verticalPullback {d : ℕ} (t : Fin (d+1) → ℝ) (q : BarnesParams (d+1)) :
    Measurable (barnesPullback t q (verticalBarnesFamily (d+1))) := by
  rw [funext (verticalPullback_factor t q)]
  have hE : Continuous (fun s : Fin (d+1) → ℝ => Complex.exp
      ((∑ i, (t i : ℂ)*(q.2.2 i^2+(imaginaryCoordinate s i)^2))/4)) := by
    unfold imaginaryCoordinate
    fun_prop
  have hR (i : Fin (d+1)) : Measurable (fun s : Fin (d+1) → ℝ =>
      reciprocalGamma (imaginaryCoordinate s i)*reciprocalGamma (-imaginaryCoordinate s i)) := by
    have hW : Continuous (fun s : Fin (d+1) → ℝ => imaginaryCoordinate s i) := by
      unfold imaginaryCoordinate
      fun_prop
    have hG : Continuous reciprocalGamma := Complex.differentiable_one_div_Gamma.continuous
    exact ((hG.comp hW).mul (hG.comp hW.neg)).measurable
  have hG (i : NumeratorIndex d) : Measurable (fun s : Fin (d+1) → ℝ =>
      Complex.Gamma (numeratorArg q (imaginaryCoordinate s) i)) :=
    gamma_measurable.comp (continuous_numeratorArg_right q i).measurable
  exact (((hE.measurable.mul (Finset.measurable_prod _ fun i _ => hR i)).mul
    (Finset.measurable_prod _ fun i _ => hG i)).mul measurable_const)

private theorem differentiableAt_verticalPullback_line {d : ℕ} (t : Fin (d+1) → ℝ)
    (q : ℂ → BarnesParams (d+1)) {z : ℂ} (hd : DifferentiableAt ℂ q z)
    (hz : verticalChamber (q z)) (s : Fin (d+1) → ℝ) :
    DifferentiableAt ℂ (fun w => barnesPullback t (q w) (verticalBarnesFamily (d+1)) s) z := by
  simp_rw [verticalPullback_factor]
  have hE : DifferentiableAt ℂ (fun w => Complex.exp
      ((∑ i, (t i : ℂ)*((q w).2.2 i^2+(imaginaryCoordinate s i)^2))/4)) z := by fun_prop
  have hG (i : NumeratorIndex d) : DifferentiableAt ℂ (fun w =>
      Complex.Gamma (numeratorArg (q w) (imaginaryCoordinate s) i)) z := by
    have hr := numeratorArg_re (q z) s i
    have hp := numeratorArg_positive hz i
    rw [← hr] at hp
    exact (Complex.differentiableAt_Gamma _ (gamma_ne_pole_of_re_pos hp)).comp z
      (((differentiable_numeratorArg_left (imaginaryCoordinate s) i) (q z)).comp z hd)
  exact ((hE.mul_const _).mul (DifferentiableAt.fun_finsetProd fun i _ => hG i)).mul_const _

/-- Restriction of the vertical integral to any holomorphic parameter curve in the chamber. -/
theorem differentiableOn_verticalBarnes_line {d : ℕ} (t : Fin (d+1) → ℝ) (ht : ∀ i, 0 < t i)
    (q : ℂ → BarnesParams (d+1)) (hd : Differentiable ℂ q) {U : Set ℂ} (hU : IsOpen U)
    (hC : MapsTo q U {q | verticalChamber q}) : DifferentiableOn ℂ
      (fun z => barnesContourValue t (q z) (verticalBarnesFamily (d+1))) U := by
  intro z hz
  obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp hU z hz
  let K := q '' closedBall z (r/2)
  have hK : IsCompact K := (isCompact_closedBall _ _).image hd.continuous
  have hSub : closedBall z (r/2) ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans hrU
  have hKC : K ⊆ {q | verticalChamber q} := by
    rintro _ ⟨w,hw,rfl⟩
    exact hC (hSub hw)
  obtain ⟨g,hg,hDom⟩ := verticalPullback_majorized t ht hK hKC
  have hF : DifferentiableAt ℂ
      (fun w => ∫ s, barnesPullback t (q w) (verticalBarnesFamily (d+1)) s) z := by
    apply differentiableAt_integral_of_complex_disk_bound (r := r/2) (half_pos hr)
      (fun w => measurable_verticalPullback t (q w)) hg
    · intro s w hw
      exact (differentiableAt_verticalPullback_line t q (hd w)
        (hC (hSub (ball_subset_closedBall hw))) s).differentiableWithinAt
    · exact fun w hw => hDom _ ⟨w,ball_subset_closedBall hw,rfl⟩
  have hrG (i : Fin d) : DifferentiableAt ℂ (fun w => reciprocalGamma (-barnesDelta (q w) i)) z := by
    exact (Complex.differentiable_one_div_Gamma _).comp z (by unfold barnesDelta; fun_prop)
  unfold barnesContourValue
  exact (((DifferentiableAt.fun_finsetProd fun i _ => hrG i).const_mul _).mul hF).differentiableWithinAt

theorem liouvilleSpectralExpansion : LiouvilleSpectralExpansion := by
  intro t a b ht
  rw [liouvilleKernel_eq_hartmanWatson ht,hartmanWatsonLiouvilleKernel_spectral ht]
  rw [← integral_const_mul]
  simp_rw [liouvilleSpectralWeight_eq]
  apply integral_congr_ae
  exact ae_of_all _ fun s => by ring

end KPZJT
