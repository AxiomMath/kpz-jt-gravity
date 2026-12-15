import KPZJT.Proofs.GeometryOscillatorEndpointKernels
import KPZJT.Proofs.GeometryOscillatorLaplaceHeat

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Complex
open scoped ENNReal Topology

namespace KPZJT.Geometry

private theorem integrable_endpoint_character {μ : Measure ℝ} [IsFiniteMeasure μ] (ξ : ℝ) :
    Integrable (fun x : ℝ => Complex.exp ((ξ*x : ℝ)*I)) μ := by
  refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => ?_)
  exact (Complex.norm_exp_ofReal_mul_I (ξ*x)).le

private theorem charFun_re_endpoint {μ : Measure ℝ} [IsFiniteMeasure μ] (ξ : ℝ) :
    (charFun μ ξ).re = ∫ x, Real.cos (ξ*x) ∂μ := by
  have h := (integral_re (integrable_endpoint_character (μ := μ) ξ)).symm
  change (∫ x, Complex.exp ((ξ*x : ℝ)*I) ∂μ).re =
    ∫ x, (Complex.exp ((ξ*x : ℝ)*I)).re ∂μ at h
  simp only [charFun_apply_real, ← Complex.ofReal_mul]
  exact h.trans (integral_congr_ae (ae_of_all _ fun x => Complex.exp_ofReal_mul_I_re (ξ*x)))

private theorem charFun_im_endpoint {μ : Measure ℝ} [IsFiniteMeasure μ] (ξ : ℝ) :
    (charFun μ ξ).im = ∫ x, Real.sin (ξ*x) ∂μ := by
  have h := (integral_im (integrable_endpoint_character (μ := μ) ξ)).symm
  change (∫ x, Complex.exp ((ξ*x : ℝ)*I) ∂μ).im =
    ∫ x, (Complex.exp ((ξ*x : ℝ)*I)).im ∂μ at h
  simp only [charFun_apply_real, ← Complex.ofReal_mul]
  exact h.trans (integral_congr_ae (ae_of_all _ fun x => Complex.exp_ofReal_mul_I_im (ξ*x)))

private theorem charFun_gaussianReal_factor {t : ℝ} (ht : 0 ≤ t) (b ξ : ℝ) :
    charFun (gaussianReal b t.toNNReal) ξ =
      (Real.exp (-t*(ξ^2/2)) : ℂ) * Complex.exp ((ξ*b : ℝ)*I) := by
  rw [charFun_gaussianReal, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  rw [Real.coe_toNNReal _ ht]
  ring

private theorem oscillatorHeatAverage_cos {t : ℝ} (ht : 0 ≤ t) (b ξ : ℝ) :
    oscillatorHeatAverage t (fun x => Real.cos (ξ*x)) b = Real.exp (-t*(ξ^2/2))*Real.cos (ξ*b) := by
  have h := congrArg Complex.re (charFun_gaussianReal_factor ht b ξ)
  rw [charFun_re_endpoint, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re] at h
  have hMeas : Measurable (fun x => Real.cos (ξ*x)) := by fun_prop
  have he := integral_oscillatorEndpointHeatKernel t 0 b hMeas
  change (∫ x, Real.cos (ξ*x) ∂gaussianReal b (t-0).toNNReal) = oscillatorHeatAverage (t-0) _ b at he
  rw [sub_zero] at he
  exact he.symm.trans h

private theorem oscillatorHeatAverage_sin {t : ℝ} (ht : 0 ≤ t) (b ξ : ℝ) :
    oscillatorHeatAverage t (fun x => Real.sin (ξ*x)) b = Real.exp (-t*(ξ^2/2))*Real.sin (ξ*b) := by
  have h := congrArg Complex.im (charFun_gaussianReal_factor ht b ξ)
  rw [charFun_im_endpoint, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im] at h
  have hMeas : Measurable (fun x => Real.sin (ξ*x)) := by fun_prop
  have he := integral_oscillatorEndpointHeatKernel t 0 b hMeas
  change (∫ x, Real.sin (ξ*x) ∂gaussianReal b (t-0).toNNReal) = oscillatorHeatAverage (t-0) _ b at he
  rw [sub_zero] at he
  exact he.symm.trans h

private theorem endpointCosine_data (ξ : ℝ) :
    ContDiff ℝ 2 (fun x => Real.cos (ξ*x)) ∧
      (∀ b : ℝ, ‖Real.cos (ξ*b)‖ ≤ 1+|ξ|+ξ^2 ∧
        ‖deriv (fun x => Real.cos (ξ*x)) b‖ ≤ 1+|ξ|+ξ^2 ∧
        ‖deriv (deriv (fun x => Real.cos (ξ*x))) b‖ ≤ 1+|ξ|+ξ^2) ∧
      ∀ b : ℝ, deriv (deriv (fun x => Real.cos (ξ*x))) b = -ξ^2*Real.cos (ξ*b) := by
  have h₁ (b : ℝ) : deriv (fun x => Real.cos (ξ*x)) b = -Real.sin (ξ*b)*ξ := by
    simpa only [Function.comp_def,id_eq,mul_one] using
      ((Real.hasDerivAt_cos (ξ*b)).comp b ((hasDerivAt_id b).const_mul ξ)).deriv
  have h₂ (b : ℝ) : deriv (deriv (fun x => Real.cos (ξ*x))) b = -ξ^2*Real.cos (ξ*b) := by
    rw [funext h₁]
    have h := (((Real.hasDerivAt_sin (ξ*b)).comp b ((hasDerivAt_id b).const_mul ξ)).neg.mul_const ξ)
    refine (h.congr_deriv ?_).deriv
    ring
  refine ⟨by fun_prop, fun b => ?_, h₂⟩
  have hS : ‖Real.sin (ξ*b)‖ ≤ 1 := Real.abs_sin_le_one _
  have hC : ‖Real.cos (ξ*b)‖ ≤ 1 := Real.abs_cos_le_one _
  rw [h₁,h₂]
  refine ⟨hC.trans (by linarith [abs_nonneg ξ,sq_nonneg ξ]), ?_,?_⟩
  · rw [norm_mul,norm_neg,Real.norm_eq_abs ξ]
    exact (mul_le_of_le_one_left (abs_nonneg _) hS).trans (by linarith [sq_nonneg ξ])
  · rw [norm_mul,norm_neg,Real.norm_of_nonneg (sq_nonneg ξ)]
    exact (mul_le_of_le_one_right (sq_nonneg _) hC).trans (by linarith [abs_nonneg ξ])

private theorem endpointSine_data (ξ : ℝ) :
    ContDiff ℝ 2 (fun x => Real.sin (ξ*x)) ∧
      (∀ b : ℝ, ‖Real.sin (ξ*b)‖ ≤ 1+|ξ|+ξ^2 ∧
        ‖deriv (fun x => Real.sin (ξ*x)) b‖ ≤ 1+|ξ|+ξ^2 ∧
        ‖deriv (deriv (fun x => Real.sin (ξ*x))) b‖ ≤ 1+|ξ|+ξ^2) ∧
      ∀ b : ℝ, deriv (deriv (fun x => Real.sin (ξ*x))) b = -ξ^2*Real.sin (ξ*b) := by
  have h₁ (b : ℝ) : deriv (fun x => Real.sin (ξ*x)) b = Real.cos (ξ*b)*ξ := by
    simpa only [Function.comp_def,id_eq,mul_one] using
      ((Real.hasDerivAt_sin (ξ*b)).comp b ((hasDerivAt_id b).const_mul ξ)).deriv
  have h₂ (b : ℝ) : deriv (deriv (fun x => Real.sin (ξ*x))) b = -ξ^2*Real.sin (ξ*b) := by
    rw [funext h₁]
    have h := (((Real.hasDerivAt_cos (ξ*b)).comp b ((hasDerivAt_id b).const_mul ξ)).mul_const ξ)
    refine (h.congr_deriv ?_).deriv
    ring
  refine ⟨by fun_prop, fun b => ?_, h₂⟩
  have hS : ‖Real.sin (ξ*b)‖ ≤ 1 := Real.abs_sin_le_one _
  have hC : ‖Real.cos (ξ*b)‖ ≤ 1 := Real.abs_cos_le_one _
  rw [h₁,h₂]
  refine ⟨hS.trans (by linarith [abs_nonneg ξ,sq_nonneg ξ]), ?_,?_⟩
  · rw [norm_mul,Real.norm_eq_abs ξ]
    exact (mul_le_of_le_one_left (abs_nonneg _) hC).trans (by linarith [sq_nonneg ξ])
  · rw [norm_mul,norm_neg,Real.norm_of_nonneg (sq_nonneg ξ)]
    exact (mul_le_of_le_one_right (sq_nonneg _) hS).trans (by linarith [abs_nonneg ξ])

private def IsEndpointFourierTest (ξ : ℝ) (f : ℝ → ℝ) : Prop :=
  f = (fun b => Real.cos (ξ*b)) ∨ f = (fun b => Real.sin (ξ*b))

private theorem endpointFourierTest_data {ξ : ℝ} {f : ℝ → ℝ} (hf : IsEndpointFourierTest ξ f) :
    ContDiff ℝ 2 f ∧ (∀ b, ‖f b‖ ≤ 1+|ξ|+ξ^2 ∧ ‖deriv f b‖ ≤ 1+|ξ|+ξ^2 ∧
      ‖deriv (deriv f) b‖ ≤ 1+|ξ|+ξ^2) ∧ ∀ b, deriv (deriv f) b = -ξ^2*f b := by
  rcases hf with rfl | rfl
  · exact endpointCosine_data ξ
  · exact endpointSine_data ξ

private theorem endpointFourierTest_bound {ξ : ℝ} {f : ℝ → ℝ} (hf : IsEndpointFourierTest ξ f) : ∀ b, ‖f b‖ ≤ 1 := by
  rcases hf with rfl | rfl
  · exact fun b => Real.abs_cos_le_one _
  · exact fun b => Real.abs_sin_le_one _

private theorem endpointFourierTest_heatAverage {ξ t b : ℝ} {f : ℝ → ℝ} (hf : IsEndpointFourierTest ξ f)
    (ht : 0 ≤ t) : oscillatorHeatAverage t f b = Real.exp (-t*(ξ^2/2))*f b := by
  rcases hf with rfl | rfl
  · exact oscillatorHeatAverage_cos ht b ξ
  · exact oscillatorHeatAverage_sin ht b ξ

private def EndpointFourierDuhamel (ω lam : ℝ) (κ : Kernel ℝ ℝ) : Prop :=
  ∀ T > 0, ∀ M ≥ 0, ∀ ξ f, IsEndpointFourierTest ξ f →
    (∫ b, f b ∂κ T) = Real.exp (-M*T)*oscillatorHeatAverage T f 0 +
      ∫ s in (0 : ℝ)..T, Real.exp (-M*(T-s)) *
        ∫ b, (M-oscillatorLaplacePotential ω lam b)*oscillatorHeatAverage (T-s) f b ∂κ s

set_option maxHeartbeats 800000 in
private theorem endpointFourierDuhamel_candidate {ω lam : ℝ} (hω : 0 < ω) (hLam : 0 ≤ lam) :
    EndpointFourierDuhamel ω lam (standardOscillatorLaplaceKernel ω lam) := by
  intro T hT M hM ξ f hf
  obtain ⟨hF,hB,hEig⟩ := endpointFourierTest_data hf
  rw [standardOscillatorLaplaceKernel_apply_pos hT, endpointFourierTest_heatAverage hf hT.le,
    ← mul_assoc, ← Real.exp_add]
  have hExp : -M*T + -T*(ξ^2/2) = -(M+ξ^2/2)*T := by ring
  rw [hExp]
  refine (standardOscillatorLaplaceMeasure_eigenfunction_duhamel hω hLam hT (M := M) hF hB hEig).trans ?_
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards with s hs
  rw [uIoc_of_le hT.le] at hs
  rw [standardOscillatorLaplaceKernel_apply_pos hs.1]
  simp_rw [endpointFourierTest_heatAverage hf (sub_nonneg.mpr hs.2)]
  have hComm (b : ℝ) : (M-oscillatorLaplacePotential ω lam b) * (Real.exp (-(T-s)*(ξ^2/2))*f b) =
      Real.exp (-(T-s)*(ξ^2/2)) * ((M-oscillatorLaplacePotential ω lam b)*f b) := by ring
  simp_rw [hComm,integral_const_mul]
  rw [← mul_assoc,← Real.exp_add, show -M*(T-s) + -(T-s)*(ξ^2/2) = -(M+ξ^2/2)*(T-s) by ring]

set_option maxHeartbeats 800000 in
private theorem endpointFourierDuhamel_path (ω : ℝ) {lam : ℝ} (hLam : 0 ≤ lam) :
    EndpointFourierDuhamel ω lam (standardOscillatorPathLaplaceKernel ω lam) := by
  intro T hT M hM ξ f hf
  have hF := (endpointFourierTest_data hf).1.continuous.measurable
  rw [standardOscillatorPathLaplaceKernel_apply_pos hT, integral_standardOscillatorPathLaplaceMeasure hT hF]
  refine (standardOscillatorPath_damped_duhamel hT hLam hM hF (endpointFourierTest_bound hf)).trans ?_
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards with s hs
  rw [uIoc_of_le hT.le] at hs
  have hG : Measurable (fun b => (M-oscillatorLaplacePotential ω lam b)*oscillatorHeatAverage (T-s) f b) := by
    exact (show Measurable (fun b => M-oscillatorLaplacePotential ω lam b) by
      unfold oscillatorLaplacePotential
      fun_prop).mul (measurable_oscillatorHeatAverage (T-s) hF)
  rw [standardOscillatorPathLaplaceKernel_apply_pos hs.1, integral_standardOscillatorPathLaplaceMeasure hs.1 hG]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun p => by ring

def oscillatorDuhamelPositiveWeight (ω lam M b : ℝ) : ℝ :=
  max 0 (M - oscillatorLaplacePotential ω lam b)

def oscillatorDuhamelNegativeWeight (ω lam M b : ℝ) : ℝ :=
  max 0 (oscillatorLaplacePotential ω lam b - M)

theorem oscillatorDuhamelPositiveWeight_le {ω lam M : ℝ} (hM : 0 ≤ M) (hLam : 0 ≤ lam) (b : ℝ) :
    oscillatorDuhamelPositiveWeight ω lam M b ≤ M := by
  unfold oscillatorDuhamelPositiveWeight
  exact max_le hM (sub_le_self _ (by unfold oscillatorLaplacePotential; positivity))

theorem oscillatorDuhamelPositiveWeight_data {ω lam M : ℝ} (hM : 0 ≤ M) (hLam : 0 ≤ lam) :
    Measurable (oscillatorDuhamelPositiveWeight ω lam M) ∧
      (∀ b, 0 ≤ oscillatorDuhamelPositiveWeight ω lam M b) ∧
      (∀ b, oscillatorDuhamelPositiveWeight ω lam M b ≤ M + oscillatorLaplacePotential ω lam b) := by
  have hV (b : ℝ) : 0 ≤ oscillatorLaplacePotential ω lam b := by unfold oscillatorLaplacePotential; positivity
  refine ⟨?_,fun b => le_max_left _ _,fun b => ?_⟩
  · unfold oscillatorDuhamelPositiveWeight oscillatorLaplacePotential
    fun_prop
  · exact (oscillatorDuhamelPositiveWeight_le hM hLam b).trans (le_add_of_nonneg_right (hV b))

theorem oscillatorDuhamelNegativeWeight_data {ω lam M : ℝ} (hM : 0 ≤ M) (hLam : 0 ≤ lam) :
    Measurable (oscillatorDuhamelNegativeWeight ω lam M) ∧
      (∀ b, 0 ≤ oscillatorDuhamelNegativeWeight ω lam M b) ∧
      (∀ b, oscillatorDuhamelNegativeWeight ω lam M b ≤ M + oscillatorLaplacePotential ω lam b) := by
  have hV (b : ℝ) : 0 ≤ oscillatorLaplacePotential ω lam b := by unfold oscillatorLaplacePotential; positivity
  refine ⟨?_,fun b => le_max_left _ _,fun b => ?_⟩
  · unfold oscillatorDuhamelNegativeWeight oscillatorLaplacePotential
    fun_prop
  · exact max_le (add_nonneg hM (hV b)) (by linarith)

private theorem oscillatorDuhamelWeight_sub (ω lam M b : ℝ) :
    oscillatorDuhamelPositiveWeight ω lam M b - oscillatorDuhamelNegativeWeight ω lam M b =
      M - oscillatorLaplacePotential ω lam b := by
  unfold oscillatorDuhamelPositiveWeight oscillatorDuhamelNegativeWeight
  rw [max_comm 0, max_comm 0, ← neg_sub M, max_zero_sub_max_neg_zero_eq_self]

private theorem integral_oscillatorDuhamelGaussian {T M : ℝ} {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ b, f b ∂ENNReal.ofReal (Real.exp (-M*T)) • gaussianReal 0 T.toNNReal) =
      Real.exp (-M*T) * oscillatorHeatAverage T f 0 := by
  have h := integral_oscillatorEndpointHeatKernel T 0 0 hf
  change (∫ b, f b ∂gaussianReal 0 (T-0).toNNReal) = _ at h
  rw [sub_zero] at h
  rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, h]

set_option maxHeartbeats 1000000 in
private theorem endpointFourierDuhamel_measure {ω lam T M : ℝ} {κ : Kernel ℝ ℝ}
    [IsFiniteKernel κ] (hκ : ∀ t > 0, κ t ≤ gaussianReal 0 t.toNNReal)
    (hD : EndpointFourierDuhamel ω lam κ) (hLam : 0 ≤ lam) (hT : 0 < T) (hM : 0 ≤ M) :
    κ T + oscillatorDuhamelMeasure T M κ (oscillatorDuhamelNegativeWeight ω lam M) =
      ENNReal.ofReal (Real.exp (-M*T)) • gaussianReal 0 T.toNNReal +
        oscillatorDuhamelMeasure T M κ (oscillatorDuhamelPositiveWeight ω lam M) := by
  let wp := oscillatorDuhamelPositiveWeight ω lam M
  let wn := oscillatorDuhamelNegativeWeight ω lam M
  let G := ENNReal.ofReal (Real.exp (-M*T)) • gaussianReal 0 T.toNNReal
  obtain ⟨hP,hP₀,hPB⟩ := oscillatorDuhamelPositiveWeight_data (ω := ω) hM hLam
  obtain ⟨hN,hN₀,hNB⟩ := oscillatorDuhamelNegativeWeight_data (ω := ω) hM hLam
  letI : IsFiniteMeasure (oscillatorDuhamelMeasure T M κ wp) :=
    oscillatorDuhamelMeasure_finite hM hLam hκ hP hP₀ hPB
  letI : IsFiniteMeasure (oscillatorDuhamelMeasure T M κ wn) :=
    oscillatorDuhamelMeasure_finite hM hLam hκ hN hN₀ hNB
  letI : IsFiniteMeasure G := (gaussianReal 0 T.toNNReal).smul_finite ENNReal.ofReal_ne_top
  change κ T + oscillatorDuhamelMeasure T M κ wn = G + oscillatorDuhamelMeasure T M κ wp
  have hTests (ξ : ℝ) (f : ℝ → ℝ) (hf : IsEndpointFourierTest ξ f) :
      (∫ b, f b ∂(κ T + oscillatorDuhamelMeasure T M κ wn)) =
        ∫ b, f b ∂(G + oscillatorDuhamelMeasure T M κ wp) := by
    have hF := (endpointFourierTest_data hf).1.continuous.measurable
    have hB := endpointFourierTest_bound hf
    have hInt (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable f μ :=
      Integrable.of_bound hF.aestronglyMeasurable 1 (ae_of_all _ hB)
    rw [integral_add_measure (hInt _) (hInt _), integral_add_measure (hInt _) (hInt _)]
    change (∫ b, f b ∂κ T) + (∫ b, f b ∂oscillatorDuhamelMeasure T M κ wn) =
      (∫ b, f b ∂ENNReal.ofReal (Real.exp (-M*T)) • gaussianReal 0 T.toNNReal) +
        ∫ b, f b ∂oscillatorDuhamelMeasure T M κ wp
    rw [integral_oscillatorDuhamelGaussian hF,
      integral_oscillatorDuhamelMeasure hT.le hM hLam hκ hN hN₀ hNB hF hB,
      integral_oscillatorDuhamelMeasure hT.le hM hLam hκ hP hP₀ hPB hF hB,
      hD T hT M hM ξ f hf]
    have hIntP := intervalIntegrable_oscillatorDuhamelPairing hT.le hM hLam hκ hP hP₀ hPB hF hB
    have hIntN := intervalIntegrable_oscillatorDuhamelPairing hT.le hM hLam hκ hN hN₀ hNB hF hB
    have hTime : (∫ s in (0 : ℝ)..T, Real.exp (-M*(T-s)) *
        ∫ b, (M-oscillatorLaplacePotential ω lam b)*oscillatorHeatAverage (T-s) f b ∂κ s) =
        (∫ s in (0 : ℝ)..T, Real.exp (-M*(T-s)) * ∫ b, wp b*oscillatorHeatAverage (T-s) f b ∂κ s) -
        (∫ s in (0 : ℝ)..T, Real.exp (-M*(T-s)) * ∫ b, wn b*oscillatorHeatAverage (T-s) f b ∂κ s) := by
      rw [← intervalIntegral.integral_sub hIntP hIntN]
      apply intervalIntegral.integral_congr_ae
      filter_upwards with s hs
      rw [uIoc_of_le hT.le] at hs
      rw [← mul_sub, ← integral_sub
        (integrable_oscillatorDuhamelEndpoint (hκ s hs.1) hP hP₀ hPB (T-s) hF hB)
        (integrable_oscillatorDuhamelEndpoint (hκ s hs.1) hN hN₀ hNB (T-s) hF hB)]
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun b => by
        dsimp only
        rw [← sub_mul, oscillatorDuhamelWeight_sub]
    rw [hTime]
    ring
  apply Measure.ext_of_charFun
  funext ξ
  apply Complex.ext
  · rw [charFun_re_endpoint, charFun_re_endpoint]
    exact hTests ξ _ (Or.inl rfl)
  · rw [charFun_im_endpoint, charFun_im_endpoint]
    exact hTests ξ _ (Or.inr rfl)

theorem standardOscillatorLaplaceKernel_duhamel {ω lam T M : ℝ}
    (hω : 0 < ω) (hLam : 0 ≤ lam) (hT : 0 < T) (hM : 0 ≤ M) :
    let κ := standardOscillatorLaplaceKernel ω lam
    κ T + oscillatorDuhamelMeasure T M κ (oscillatorDuhamelNegativeWeight ω lam M) =
      ENNReal.ofReal (Real.exp (-M*T)) • gaussianReal 0 T.toNNReal +
        oscillatorDuhamelMeasure T M κ (oscillatorDuhamelPositiveWeight ω lam M) := by
  letI := isFiniteKernel_standardOscillatorLaplaceKernel hω hLam
  exact endpointFourierDuhamel_measure (fun t ht => by
    rw [standardOscillatorLaplaceKernel_apply_pos ht]
    exact standardOscillatorLaplaceMeasure_le ht hω hLam) (endpointFourierDuhamel_candidate hω hLam) hLam hT hM

theorem standardOscillatorPathLaplaceKernel_duhamel {ω lam T M : ℝ}
    (hLam : 0 ≤ lam) (hT : 0 < T) (hM : 0 ≤ M) :
    let κ := standardOscillatorPathLaplaceKernel ω lam
    κ T + oscillatorDuhamelMeasure T M κ (oscillatorDuhamelNegativeWeight ω lam M) =
      ENNReal.ofReal (Real.exp (-M*T)) • gaussianReal 0 T.toNNReal +
        oscillatorDuhamelMeasure T M κ (oscillatorDuhamelPositiveWeight ω lam M) := by
  letI := isFiniteKernel_standardOscillatorPathLaplaceKernel (ω := ω) hLam
  exact endpointFourierDuhamel_measure (fun t ht => by
    rw [standardOscillatorPathLaplaceKernel_apply_pos ht]
    exact standardOscillatorPathLaplaceMeasure_le ht hLam) (endpointFourierDuhamel_path ω hLam) hLam hT hM

end KPZJT.Geometry
