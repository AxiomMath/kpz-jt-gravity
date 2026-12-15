module

public import KPZJT.Proofs.SpectralBarnesPoleGeometry
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

public section

open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace KPZJT

theorem norm_Gamma_le_real_of_positive_re {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Complex.GammaIntegral, Real.Gamma_eq_integral hz]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re]

private theorem norm_Gamma_le_shift_of_large_im {z : ℂ} (h : 1 ≤ |z.im|) (n : ℕ) :
    ‖Complex.Gamma z‖ ≤ ‖Complex.Gamma (z+(n : ℂ))‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [← add_assoc]
    exact ih.trans (Complex.norm_Gamma_le_norm_Gamma_add_one
      (h.trans (by simpa using Complex.abs_im_le_norm (z+(n : ℂ)))))

theorem exists_norm_Gamma_bdd_on_line (r : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ z : ℂ, z.re = r → 1 ≤ |z.im| → ‖Complex.Gamma z‖ ≤ C := by
  obtain ⟨n,hn⟩ := exists_nat_gt (-r)
  have hp : 0 < r+(n : ℝ) := by linarith
  refine ⟨Real.Gamma (r+(n : ℝ)), (Real.Gamma_pos_of_pos hp).le, fun z hz hi => ?_⟩
  have hg := norm_Gamma_le_shift_of_large_im hi n
  have hp' : 0 < (z+(n : ℂ)).re := by simpa [Complex.add_re, Complex.natCast_re, hz] using hp
  exact hg.trans (by simpa [Complex.add_re, Complex.natCast_re, hz] using
    norm_Gamma_le_real_of_positive_re hp')

/-- Gamma is bounded on a vertical strip with a uniform clearance from its poles. -/
theorem norm_Gamma_bdd_on_strip {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, |z.re| ≤ B →
      (∀ n : ℕ, δ ≤ dist z (-(n : ℂ))) → ‖Complex.Gamma z‖ ≤ C := by
  obtain ⟨N,hN⟩ := exists_nat_gt B
  have hcont : ContinuousOn Real.Gamma (Icc ((N : ℝ)-B) ((N : ℝ)+B)) := by
    intro x hx
    have hx' : 0 < x := (sub_pos.mpr hN).trans_le hx.1
    have hc := Complex.continuousAt_Gamma (x : ℂ) fun n hn => by
      have h := congrArg Complex.re hn
      simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at h
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h := (Complex.continuous_re.continuousAt.comp
      (hc.comp (f := Complex.ofReal) Complex.continuous_ofReal.continuousAt))
    simpa only [Function.comp_def, Complex.Gamma_ofReal, Complex.ofReal_re] using h.continuousWithinAt
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let S : Set ℂ := Metric.closedBall 0 (B+1) ∩ ⋂ n : ℕ, {z | δ ≤ dist z (-(n : ℂ))}
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hcS : ContinuousOn Complex.Gamma S := by
    intro z hz
    have hp := mem_iInter.mp hz.2
    apply ContinuousAt.continuousWithinAt
    refine Complex.continuousAt_Gamma z fun n hn => ?_
    exact hδ.not_ge (by simpa only [mem_ofPred_eq, hn, dist_self] using hp n)
  obtain ⟨D,hD⟩ := hS.exists_bound_of_continuousOn hcS
  refine ⟨max 0 (max A D), le_max_left _ _, fun z hz hgap => ?_⟩
  by_cases hi : 1 ≤ |z.im|
  · have hr := abs_le.mp hz
    have hZ : (z+(N : ℂ)).re ∈ Icc ((N : ℝ)-B) ((N : ℝ)+B) := by
      rw [Complex.add_re, Complex.natCast_re]
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hp := (sub_pos.mpr hN).trans_le hZ.1
    exact (norm_Gamma_le_shift_of_large_im hi N).trans
      ((norm_Gamma_le_real_of_positive_re hp).trans ((le_abs_self _).trans
        ((hA _ hZ).trans ((le_max_left _ _).trans (le_max_right _ _)))))
  · have hz' : z ∈ S := by
      refine ⟨?_, mem_iInter.mpr hgap⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hz (le_of_not_ge hi))
    exact (hD _ hz').trans ((le_max_right _ _).trans (le_max_right _ _))

private theorem eventually_norm_Gamma_affine_line_le (a : ℂ) (c s : ℝ) (hc : c ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, (1+|a.im|)/|c| ≤ |t| →
      ‖Complex.Gamma (a+(c : ℂ)*((s : ℂ)+Complex.I*(t : ℂ)))‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := exists_norm_Gamma_bdd_on_line (a.re+c*s)
  refine ⟨C,hC,fun t ht => ?_⟩
  have hI : 1+|a.im| ≤ |c| * |t| := by
    simpa only [mul_comm |c|] using (div_le_iff₀ (abs_pos.mpr hc)).mp ht
  have HH := abs_sub_le (c*t) (a.im+c*t) 0
  rw [sub_zero, sub_zero, show c*t-(a.im+c*t) = -a.im by ring, abs_neg, abs_mul] at HH
  apply h
  · simp [Complex.add_re, Complex.mul_re]
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, mul_zero, add_zero, zero_add]
    linarith

theorem norm_Gamma_affine_separator_bdd {γ : ℝ → ℂ} {l r : Set ℂ}
    (hγ : IsBromwichSeparator γ l r) (a : ℂ) (c : ℝ) (hc : c ≠ 0)
    (hn : ∀ t, a+(c : ℂ)*γ t ∉ nonpositiveIntegers) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖Complex.Gamma (a+(c : ℂ)*γ t)‖ ≤ C := by
  obtain ⟨T,hT,xLeft,xRight,hLeft,hRight⟩ := hγ.verticalTails
  let R := max T ((1+|a.im|)/|c|)
  have hR : 0 < R := hT.trans_le (le_max_left _ _)
  have hC : Continuous (fun t => Complex.Gamma (a+(c : ℂ)*γ t)) := by
    have hg : Continuous (fun t => a+(c : ℂ)*γ t) := continuous_const.add (continuous_const.mul hγ.continuous)
    exact continuous_iff_continuousAt.mpr fun t =>
      (Complex.continuousAt_Gamma (a+(c : ℂ)*γ t) (fun n h => hn t ⟨n,h.symm⟩)).comp
        (f := fun t => a+(c : ℂ)*γ t) hg.continuousAt
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hC.continuousOn : ContinuousOn _ (Icc (-R) R))
  obtain ⟨CL,hCL,hL⟩ := eventually_norm_Gamma_affine_line_le a c xLeft hc
  obtain ⟨CR,hCR,hRt⟩ := eventually_norm_Gamma_affine_line_le a c xRight hc
  refine ⟨max B (max CL CR), hCL.trans ((le_max_left _ _).trans (le_max_right _ _)), fun t => ?_⟩
  by_cases ht : t ∈ Icc (-R) R
  · exact (hB t ht).trans (le_max_left _ _)
  · have hs : t ≤ -R ∨ R ≤ t := by
      by_contra! H
      exact ht ⟨H.1.le,H.2.le⟩
    rcases hs with ht' | ht'
    · rw [hLeft t (ht'.trans (neg_le_neg (le_max_left _ _)))]
      exact (hL t ((le_max_right _ _).trans (by linarith [neg_le_abs t]))).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · rw [hRight t ((le_max_left _ _).trans ht')]
      exact (hRt t ((le_max_right _ _).trans (ht'.trans (le_abs_self _)))).trans
        ((le_max_right _ _).trans (le_max_right _ _))

theorem reciprocalGamma_pair_formula (w : ℂ) :
    reciprocalGamma w * reciprocalGamma (-w) =
      (-w) * (Complex.sin ((Real.pi : ℂ) * w) / (Real.pi : ℂ)) := by
  unfold reciprocalGamma
  rw [Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (-w), mul_left_comm,
    ← mul_inv, show -w + 1 = 1-w by ring, Complex.Gamma_mul_Gamma_one_sub, inv_div]

theorem complex_norm_sin_le_exp (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  have h := norm_sub_le (Complex.exp (-z*Complex.I)) (Complex.exp (z*Complex.I))
  simp only [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.neg_im,
    Complex.neg_re, mul_zero, zero_sub, mul_one, neg_neg] at h
  apply (div_le_iff₀ two_pos).mpr
  exact h.trans ((add_le_add (Real.exp_le_exp.mpr (le_abs_self z.im))
    (Real.exp_le_exp.mpr (neg_le_abs z.im))).trans_eq (by ring))

theorem isBromwichSeparator_coordinate_bounds {γ : ℝ → ℂ} {l r : Set ℂ}
    (hγ : IsBromwichSeparator γ l r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, |(γ t).re| ≤ B ∧ |(γ t).im-t| ≤ B := by
  obtain ⟨T,hT,xLeft,xRight,hLeft,hRight⟩ := hγ.verticalTails
  have hC : Continuous (fun t : ℝ => (γ t).im-t) :=
    (Complex.continuous_im.comp hγ.continuous).sub continuous_id
  obtain ⟨C₁,hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((Complex.continuous_re.comp hγ.continuous).continuousOn) :
      ContinuousOn (fun t => (γ t).re) (Icc (-T) T))
  obtain ⟨C₂,hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hC.continuousOn : ContinuousOn (fun t => (γ t).im-t) (Icc (-T) T))
  let B := max C₁ (max C₂ (max |xLeft| |xRight|))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B,hB,fun t => ?_⟩
  by_cases ht : t ∈ Icc (-T) T
  · exact ⟨(by simpa only [Real.norm_eq_abs, Function.comp_apply] using hC₁ t ht :
        |(γ t).re| ≤ C₁).trans (le_max_left _ _),
      (by simpa only [Real.norm_eq_abs] using hC₂ t ht : |(γ t).im-t| ≤ C₂).trans
        ((le_max_left _ _).trans (le_max_right _ _))⟩
  · have hs : t ≤ -T ∨ T ≤ t := by
      by_contra! H
      exact ht ⟨H.1.le,H.2.le⟩
    rcases hs with h | h
    · rw [hLeft t h]
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
        one_mul, zero_add, sub_self, abs_zero]
      exact ⟨(le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),hB⟩
    · rw [hRight t h]
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
        one_mul, zero_add, sub_self, abs_zero]
      exact ⟨(le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),hB⟩

@[expose] noncomputable def barnesGaussianEnvelope (B a : ℝ) (b : ℂ) (t : ℝ) : ℝ :=
  (Real.exp (a*(b^2).re+2*a*B^2+Real.pi*B+2*B+(1+Real.pi)^2/a)/Real.pi) *
    Real.exp (-(a/4)*t^2)

theorem barnesGaussianEnvelope_def (B a : ℝ) (b : ℂ) (t : ℝ) :
    barnesGaussianEnvelope B a b t =
      (Real.exp (a*(b^2).re+2*a*B^2+Real.pi*B+2*B+(1+Real.pi)^2/a)/Real.pi) *
        Real.exp (-(a/4)*t^2) := rfl

theorem integrable_barnesGaussianEnvelope (B : ℝ) {a : ℝ} (ha : 0 < a) (b : ℂ) :
    Integrable (barnesGaussianEnvelope B a b) :=
  (integrable_exp_neg_mul_sq (show 0 < a/4 by positivity)).const_mul _

theorem barnesGaussianEnvelope_nonneg (B a : ℝ) (b : ℂ) (t : ℝ) :
    0 ≤ barnesGaussianEnvelope B a b t := by
  unfold barnesGaussianEnvelope
  positivity

theorem barnesGaussianEnvelope_le_of_norm_le {B a M t : ℝ} (ha : 0 ≤ a) {z : ℂ}
    (hM : ‖z‖ ≤ M) :
    barnesGaussianEnvelope B a z t ≤ barnesGaussianEnvelope B a (M : ℂ) t := by
  have hsq : (z^2).re ≤ ((M : ℂ)^2).re := by
    have hr := (Complex.abs_re_le_norm z).trans hM
    have hrsq := pow_le_pow_left₀ (abs_nonneg z.re) hr 2
    rw [sq_abs] at hrsq
    simp only [pow_two,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [hrsq,sq_nonneg z.im]
  unfold barnesGaussianEnvelope
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left hsq ha]

/-- Gaussian decay controls the reciprocal Gamma pair on a bounded deformation of the axis. -/
theorem barnesGaussianEnvelope_bound {B a t : ℝ} (ha : 0 < a) (b : ℂ) (w : ℂ)
    (hW : |w.re| ≤ B ∧ |w.im-t| ≤ B) :
    ‖Complex.exp ((a : ℂ)*(b^2+w^2)) * reciprocalGamma w * reciprocalGamma (-w)‖ ≤
      barnesGaussianEnvelope B a b t := by
  let C := a*(b^2).re+2*a*B^2+Real.pi*B+2*B+(1+Real.pi)^2/a
  change _ ≤ Real.exp C / Real.pi * _
  rw [mul_assoc, reciprocalGamma_pair_formula,
    norm_mul, Complex.norm_exp, norm_mul, norm_neg, norm_div, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hp : |w.im| ≤ |t|+B := by
    have H := abs_sub_le w.im t 0
    simp only [sub_zero] at H
    linarith [hW.2]
  have hn : ‖w‖ ≤ 2*B+|t| := by linarith [Complex.norm_le_abs_re_add_abs_im w, hW.1]
  have hsin := complex_norm_sin_le_exp ((Real.pi : ℂ)*w)
  simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero,
    abs_mul, abs_of_pos Real.pi_pos] at hsin
  have hre : (((a : ℂ)*(b^2+w^2))).re ≤ a*(b^2).re+2*a*B^2-(a/2)*t^2 := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re,
      pow_two w, Complex.mul_re]
    have H₁ : (w.re)^2 ≤ B^2 := by
      rw [← sq_abs w.re]
      exact pow_le_pow_left₀ (abs_nonneg _) hW.1 2
    have H₂ : (w.im-t)^2 ≤ B^2 := by
      rw [← sq_abs (w.im-t)]
      exact pow_le_pow_left₀ (abs_nonneg _) hW.2 2
    have HI : t^2/2-B^2 ≤ (w.im)^2 := by
      nlinarith [sq_nonneg (2*w.im-t)]
    nlinarith [mul_le_mul_of_nonneg_left H₁ ha.le, mul_le_mul_of_nonneg_left HI ha.le]
  have hnorm : ‖w‖ ≤ Real.exp (2*B+|t|) := hn.trans ((by linarith [Real.add_one_le_exp (2*B+|t|)]))
  have hExpo : -(a/2)*t^2+(1+Real.pi)*|t| ≤ (1+Real.pi)^2/a-(a/4)*t^2 := by
    have h : -(a/4)*t^2+(1+Real.pi)*|t| ≤ (1+Real.pi)^2/a := by
      apply (le_div_iff₀ ha).mpr
      rw [← sq_abs t]
      nlinarith only [sq_nonneg (a*|t|/2-(1+Real.pi))]
    linarith
  refine (mul_le_mul (Real.exp_le_exp.mpr hre)
    (mul_le_mul hnorm (div_le_div_of_nonneg_right (hsin.trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp Real.pi_pos.le))) Real.pi_pos.le)
      (by positivity) (by positivity)) (by positivity) (by positivity)).trans ?_
  have heq : Real.exp C / Real.pi * Real.exp (-(a/4)*t^2) =
      Real.exp (C-(a/4)*t^2) / Real.pi := by
    rw [div_mul_eq_mul_div, ← Real.exp_add, sub_eq_add_neg, neg_mul]
  rw [← mul_div_assoc, ← Real.exp_add, ← mul_div_assoc, ← Real.exp_add, heq]
  apply div_le_div_of_nonneg_right (Real.exp_le_exp.mpr _) Real.pi_pos.le
  dsimp [C]
  linarith

/-- Gaussian decay controls the reciprocal Gamma pair on every fixed separator. -/
theorem integrable_barnes_gaussian_reciprocal_pair {γ : ℝ → ℂ} {l r : Set ℂ}
    (hγ : IsBromwichSeparator γ l r) {a : ℝ} (ha : 0 < a) (b : ℂ) :
    Integrable (fun t : ℝ =>
      ‖Complex.exp ((a : ℂ)*(b^2+(γ t)^2)) * reciprocalGamma (γ t) * reciprocalGamma (-(γ t))‖) := by
  obtain ⟨B,hB,hγB⟩ := isBromwichSeparator_coordinate_bounds hγ
  refine (integrable_barnesGaussianEnvelope B ha b).mono' ?_ (ae_of_all _ fun t => ?_)
  · unfold reciprocalGamma
    have hg : Continuous (fun z : ℂ => (Complex.Gamma z)⁻¹) := Complex.differentiable_one_div_Gamma.continuous
    exact ((show Continuous (fun t : ℝ => Complex.exp ((a : ℂ)*(b^2+(γ t)^2))) by
      have := hγ.continuous
      fun_prop).mul (hg.comp hγ.continuous) |>.mul (hg.comp hγ.continuous.neg)).norm.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact barnesGaussianEnvelope_bound ha b (γ t) (hγB t)

theorem affineGamma_bounded_in_strip_tails (A : ℂ) (b B : ℝ) (hb : b ≠ 0) (hB : 0 ≤ B) :
    ∃ C ≥ (0 : ℝ), ∃ R : ℝ, ∀ z, |z.re| ≤ B → R ≤ |z.im| →
      ‖Complex.Gamma (A+(b : ℂ)*z)‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := norm_Gamma_bdd_on_strip (B := |A.re| + |b| * B) (δ := 1) (by positivity) zero_lt_one
  refine ⟨C,hC,(1 + |A.im|) / |b|,fun z hz hi => h _ ?_ ?_⟩
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact (abs_add_le _ _).trans (by rw [abs_mul]; gcongr)
  · intro n
    have hD : 1 + |A.im| ≤ |b| * |z.im| := by
      have h0 := (div_le_iff₀ (abs_pos.mpr hb)).mp hi
      linarith only [h0]
    have hT := abs_sub_le (b*z.im) (-A.im) 0
    simp only [sub_zero,abs_neg,abs_mul] at hT
    refine (show 1 ≤ |(A+(b : ℂ)*z - -(n : ℂ)).im| by
      simp only [Complex.sub_im,Complex.neg_im,Complex.natCast_im,neg_zero,sub_zero,
        Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      rw [add_comm A.im]
      rw [sub_neg_eq_add] at hT
      linarith only [hD,hT]).trans ?_
    rw [dist_eq_norm]
    exact Complex.abs_im_le_norm _

theorem reciprocalGamma_exp_bound (B : ℝ) (hB : 0 ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ z, |z.re| ≤ B →
      ‖reciprocalGamma z‖ ≤ C * Real.exp (Real.pi * |z.im|) := by
  obtain ⟨A,hA,hA'⟩ := norm_Gamma_bdd_on_strip (B := B+1) (δ := 1) (by positivity) zero_lt_one
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0 : ℂ) (B+1)).exists_bound_of_continuousOn
    Complex.differentiable_one_div_Gamma.continuous.continuousOn
  let C := max (A/Real.pi) (max D 0)
  have hC : 0 ≤ C := (le_max_right D 0).trans (le_max_right _ _)
  refine ⟨C,hC,fun z hz => ?_⟩
  by_cases hi : 1 ≤ |z.im|
  · have hstrip : |(1-z).re| ≤ B+1 := by
      rw [Complex.sub_re,Complex.one_re]
      linarith only [abs_sub 1 z.re,hz,abs_one (α := ℝ)]
    have hgap (n : ℕ) : 1 ≤ dist (1-z) (-(n : ℂ)) := by
      rw [dist_eq_norm]
      refine hi.trans ?_
      simpa only [Complex.sub_im,Complex.one_im,Complex.neg_im,Complex.natCast_im,neg_zero,sub_zero,
        zero_sub,abs_neg] using Complex.abs_im_le_norm ((1-z)-(-(n : ℂ)))
    have hg := hA' (1-z) hstrip hgap
    have hno (n : ℕ) : 1-z ≠ -(n : ℂ) := fun h =>
      one_pos.not_ge (by simpa only [h,dist_self] using hgap n)
    have hInv : reciprocalGamma z = Complex.Gamma (1-z) * Complex.sin ((Real.pi : ℂ)*z)/(Real.pi : ℂ) := by
      have h := congrArg Inv.inv (Complex.Gamma_mul_Gamma_one_sub z)
      simp only [mul_inv,inv_div] at h
      unfold reciprocalGamma
      have hG := Complex.Gamma_ne_zero hno
      calc
        (Complex.Gamma z)⁻¹ = (Complex.Gamma z)⁻¹ * (Complex.Gamma (1-z))⁻¹ *
            Complex.Gamma (1-z) := by rw [mul_assoc,inv_mul_cancel₀ hG,mul_one]
        _ = Complex.Gamma (1-z) * Complex.sin ((Real.pi : ℂ)*z)/(Real.pi : ℂ) := by rw [h]; ring
    rw [hInv,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
    have hSin := complex_norm_sin_le_exp ((Real.pi : ℂ)*z)
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      abs_mul,abs_of_pos Real.pi_pos] at hSin
    refine (div_le_div_of_nonneg_right (mul_le_mul hg hSin (norm_nonneg _) hA) Real.pi_pos.le).trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have hz' : z ∈ Metric.closedBall 0 (B+1) := by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)
    have hD' : ‖reciprocalGamma z‖ ≤ D := hD z hz'
    have hExp : 1 ≤ Real.exp (Real.pi * |z.im|) := Real.one_le_exp (by positivity)
    exact hD'.trans (((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_mul_of_one_le_right hC hExp))


end KPZJT
