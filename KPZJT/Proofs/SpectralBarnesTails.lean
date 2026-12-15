import KPZJT.Proofs.SpectralBromwichBounds
import KPZJT.Proofs.BarnesDescent

noncomputable section

open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace KPZJT

/-- Uniform boundedness outside a bounded part of each vertical strip. -/
def HasBoundedStripTails (f : ℂ → ℂ) : Prop :=
  ∀ B ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ R : ℝ,
    ∀ z, |z.re| ≤ B → R ≤ |z.im| → ‖f z‖ ≤ C

theorem HasBoundedStripTails.mul {f g : ℂ → ℂ}
    (hf : HasBoundedStripTails f) (hg : HasBoundedStripTails g) :
    HasBoundedStripTails (fun z => f z * g z) := by
  intro B hB
  obtain ⟨C,hC,R,hf'⟩ := hf B hB
  obtain ⟨D,hD,S,hg'⟩ := hg B hB
  refine ⟨C*D,mul_nonneg hC hD,max R S,fun z hz hi => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hf' z hz ((le_max_left _ _).trans hi)) (hg' z hz ((le_max_right _ _).trans hi))
    (norm_nonneg _) hC

theorem HasGaussianStripDecay.mul_boundedStripTails {f g : ℂ → ℂ}
    (hf : HasGaussianStripDecay f) (hg : HasBoundedStripTails g) :
    HasGaussianStripDecay (fun z => f z * g z) := by
  intro B hB
  obtain ⟨C,hC,a,ha,R,hf'⟩ := hf B hB
  obtain ⟨D,hD,S,hg'⟩ := hg B hB
  refine ⟨C*D,mul_nonneg hC hD,a,ha,max R S,fun z hz hi => ?_⟩
  rw [norm_mul]
  exact (mul_le_mul (hf' z hz ((le_max_left _ _).trans hi)) (hg' z hz ((le_max_right _ _).trans hi))
    (norm_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)).trans_eq (by ring)

theorem HasGaussianStripDecay.mul_boundedStripTails_left {f g : ℂ → ℂ}
    (hf : HasBoundedStripTails f) (hg : HasGaussianStripDecay g) :
    HasGaussianStripDecay (fun z => f z * g z) := by
  simpa only [mul_comm] using hg.mul_boundedStripTails hf

theorem HasBoundedStripTails.of_gaussian {f : ℂ → ℂ}
    (hf : HasGaussianStripDecay f) : HasBoundedStripTails f := by
  intro B hB
  obtain ⟨C,hC,a,ha,R,hf'⟩ := hf B hB
  refine ⟨C,hC,R,fun z hz hi => (hf' z hz hi).trans ?_⟩
  exact mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg ha.le (sq_nonneg z.im)]))

theorem affineGamma_hasBoundedStripTails (A : ℂ) (b : ℝ) (hb : b ≠ 0) :
    HasBoundedStripTails (fun z => Complex.Gamma (A+(b : ℂ)*z)) :=
  fun B hB => affineGamma_bounded_in_strip_tails A b B hb hB

theorem barnesLeftBoundary_hasBoundedStripTails {d : ℕ} (q : BarnesParams (d+1)) :
    HasBoundedStripTails (barnesLeftBoundary q) := by
  unfold barnesLeftBoundary
  simp only [Fintype.prod_bool]
  have h b : HasBoundedStripTails (fun z => Complex.Gamma (q.1+(q.2.2 0+barnesSign b*z)/2)) := by
    let c : ℝ := if b then 1/2 else -1/2
    have hc : c ≠ 0 := by cases b <;> norm_num [c]
    have hArg (z : ℂ) : q.1+(q.2.2 0+barnesSign b*z)/2 = (q.1+q.2.2 0/2)+(c : ℂ)*z := by
      cases b <;> simp [c,barnesSign] <;> ring
    simp_rw [hArg]
    exact affineGamma_hasBoundedStripTails (q.1+q.2.2 0/2) c hc
  exact (h true).mul (h false)

theorem barnesRightBoundary_hasBoundedStripTails {d : ℕ} (q : BarnesParams (d+1)) :
    HasBoundedStripTails (barnesRightBoundary q) := by
  unfold barnesRightBoundary
  simp only [Fintype.prod_bool]
  have h b : HasBoundedStripTails (fun z => Complex.Gamma
      (q.2.1-(q.2.2 (Fin.last d)+barnesSign b*z)/2)) := by
    let c : ℝ := if b then -1/2 else 1/2
    have hc : c ≠ 0 := by cases b <;> norm_num [c]
    have hArg (z : ℂ) : q.2.1-(q.2.2 (Fin.last d)+barnesSign b*z)/2 = (q.2.1-q.2.2 (Fin.last d)/2)+(c : ℂ)*z := by
      cases b <;> simp [c,barnesSign] <;> ring
    simp_rw [hArg]
    exact affineGamma_hasBoundedStripTails (q.2.1-q.2.2 (Fin.last d)/2) c hc
  exact (h true).mul (h false)

theorem barnesTransitionKernel_hasBoundedStripTails {d : ℕ} (q : BarnesParams (d+1)) (i : Fin d) (w : ℂ) :
    HasBoundedStripTails (barnesTransitionKernel q i w) := by
  unfold barnesTransitionKernel
  simp only [Fintype.prod_bool]
  have h a b : HasBoundedStripTails (fun z => Complex.Gamma
      ((-barnesDelta q i+barnesSign a*w+barnesSign b*z)/2)) := by
    let c : ℝ := if b then 1/2 else -1/2
    have hc : c ≠ 0 := by cases b <;> norm_num [c]
    have hArg (z : ℂ) : (-barnesDelta q i+barnesSign a*w+barnesSign b*z)/2 = ((-barnesDelta q i+barnesSign a*w)/2)+(c : ℂ)*z := by
      cases b <;> simp [c,barnesSign] <;> ring
    simp_rw [hArg]
    exact affineGamma_hasBoundedStripTails ((-barnesDelta q i+barnesSign a*w)/2) c hc
  exact ((h true true).mul (h true false)).mul ((h false true).mul (h false false))

theorem barnesGaussianFactor_hasGaussianStripDecay {d : ℕ} (tau : Fin (d+1) → ℝ)
    (q : BarnesParams (d+1)) (i : Fin (d+1)) (htau : 0 < tau i) :
    HasGaussianStripDecay (barnesGaussianFactor tau q i) := by
  intro B hB
  let a := tau i/4
  have ha : 0 < a := by dsimp [a]; positivity
  let C := Real.exp (a*((q.2.2 i)^2).re+2*a*B^2+Real.pi*B+2*B+(1+Real.pi)^2/a)/Real.pi
  refine ⟨C,div_nonneg (Real.exp_pos _).le Real.pi_pos.le,a/4,by positivity,0,fun z hz _ => ?_⟩
  have hf := barnesGaussianEnvelope_bound (B := B) (t := z.im) ha (q.2.2 i) z
    ⟨hz,by simpa only [sub_self,abs_zero] using hB⟩
  rwa [barnesGaussianEnvelope_def] at hf

/-- The factor left after reflection still has a Gaussian bound when multiplied by
an exponential in the imaginary part. -/
theorem norm_barnes_reflected_weight_le {a B M D : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (b z : ℂ) (hz : |z.re| ≤ B) {X : ℂ} (hX : ‖X‖ ≤ D*Real.exp (Real.pi*(M+|z.im|))) :
    ‖((-z)/(Real.pi : ℂ)) * Complex.exp ((a : ℂ)*(b^2+z^2)) * X‖ ≤
      (D/Real.pi)*Real.exp (a*(b^2).re+a*B^2+B+Real.pi*M+(1+Real.pi)^2/(2*a)) *
        Real.exp (-(a/2)*z.im^2) := by
  have hz' : ‖z‖ ≤ Real.exp (B+|z.im|) :=
    (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith [Real.add_one_le_exp (B+|z.im|)])
  have hre : (((a : ℂ)*(b^2+z^2))).re ≤ a*(b^2).re+a*B^2-a*z.im^2 := by
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.add_re,pow_two z]
    have H := pow_le_pow_left₀ (abs_nonneg z.re) hz 2
    rw [sq_abs] at H
    nlinarith only [mul_le_mul_of_nonneg_left H ha.le]
  have hAbs : -(a/2)*z.im^2+(1+Real.pi)*|z.im| ≤ (1+Real.pi)^2/(2*a) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*a)).mpr
    rw [← sq_abs z.im]
    nlinarith only [sq_nonneg (a*|z.im|-(1+Real.pi))]
  simp only [norm_mul,norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,Complex.norm_exp]
  have hProd := mul_le_mul (mul_le_mul
    (div_le_div_of_nonneg_right hz' Real.pi_pos.le) (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le (by positivity))
    hX (norm_nonneg _) (by positivity)
  refine hProd.trans ?_
  rw [show Real.exp (B+|z.im|)/Real.pi * Real.exp (a*(b^2).re+a*B^2-a*z.im^2) *
      (D*Real.exp (Real.pi*(M+|z.im|))) =
      D/Real.pi * (Real.exp (B+|z.im|)*Real.exp (a*(b^2).re+a*B^2-a*z.im^2) *
        Real.exp (Real.pi*(M+|z.im|))) by ring, ← Real.exp_add, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hAbs])) (by positivity)

theorem gaussianStripBound_of_clearance {f : ℂ → ℂ} {S : Set ℂ}
    (hf : ContinuousOn f Sᶜ) (hTail : HasGaussianStripDecay f) {B η : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η) :
    ∃ C ≥ (0 : ℝ), ∃ a > (0 : ℝ), ∀ z, |z.re| ≤ B →
      (∀ p ∈ S, η ≤ dist p z) → ‖f z‖ ≤ C * Real.exp (-a*z.im^2) := by
  obtain ⟨C,hC,a,ha,R,hTail'⟩ := hTail B hB
  let Q := Metric.closedBall (0 : ℂ) (B+|R|) ∩ ⋂ p : S, {z | η ≤ dist (p : ℂ) z}
  have hQC : IsCompact Q := (isCompact_closedBall _ _).inter_right (isClosed_iInter fun p =>
    isClosed_le continuous_const (continuous_const.dist continuous_id))
  have hQS : Q ⊆ Sᶜ := by
    intro z hz hs
    have h := mem_iInter.mp hz.2 (⟨z,hs⟩ : S)
    exact hη.not_ge (by simpa only [mem_ofPred_eq,Subtype.coe_mk,dist_self] using h)
  obtain ⟨D,hD⟩ := hQC.exists_bound_of_continuousOn (hf.mono hQS)
  let M := max C (max D 0 * Real.exp (a*R^2))
  refine ⟨M,hC.trans (le_max_left _ _),a,ha,fun z hz hGap => ?_⟩
  by_cases hi : R ≤ |z.im|
  · exact (hTail' z hz hi).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hI : |z.im| ≤ |R| := (lt_of_not_ge hi).le.trans (le_abs_self _)
    have hZ : z ∈ Q := by
      refine ⟨?_,mem_iInter.mpr fun p => hGap p p.2⟩
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hz hI)
    have hI' : z.im^2 ≤ R^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hI 2
    have hE : 1 ≤ Real.exp (a*R^2) * Real.exp (-a*z.im^2) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith only [mul_le_mul_of_nonneg_left hI' ha.le])
    exact (hD z hZ).trans (((le_max_left D 0).trans
      (le_mul_of_one_le_right (le_max_right D 0) hE)).trans
        ((by rw [← mul_assoc] : max D 0 * (Real.exp (a*R^2) * Real.exp (-a*z.im^2)) =
          (max D 0 * Real.exp (a*R^2))*Real.exp (-a*z.im^2)).le.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)))

end KPZJT
