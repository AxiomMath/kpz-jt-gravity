import KPZJT.Proofs.GeometryOscillatorWeakEquation
import KPZJT.Proofs.GeometryEndpointCutoff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace KPZJT.Geometry

private theorem standardOscillatorLaplaceMeasure_weak_compact {ω lam t₀ t₁ : ℝ} (hω : 0 < ω)
    (hLam : 0 ≤ lam) (ht₀ : 0 < t₀) (ht : t₀ ≤ t₁) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hSupp : HasCompactSupport ψ) :
    (∫ b, ψ b ∂standardOscillatorLaplaceMeasure t₁ ω lam) -
      (∫ b, ψ b ∂standardOscillatorLaplaceMeasure t₀ ω lam) =
      ∫ t in t₀..t₁, ∫ b, (deriv (deriv ψ) b / 2 - oscillatorLaplacePotential ω lam b * ψ b)
          ∂standardOscillatorLaplaceMeasure t ω lam := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_ball (0 : ℝ)).mp hSupp.isBounded
  let B := max 1 R
  have hB : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  apply standardOscillatorLaplaceMeasure_weak_evolution hω hLam ht₀ ht (neg_le_self hB) hψ
  intro x hx
  have hx' : dist x 0 < R := hR hx
  rw [Real.dist_eq,sub_zero] at hx'
  exact abs_lt.mp (hx'.trans_le (le_max_right _ _))

private theorem deriv2_cutoff_mul (R : ℝ) {f : ℝ → ℝ} (hF : ContDiff ℝ 2 f) (x : ℝ) :
    deriv (deriv (fun b => endpointCutoff R b * f b)) x =
      deriv (deriv (endpointCutoff R)) x * f x +
        2 * (deriv (endpointCutoff R) x * deriv f x) + endpointCutoff R x * deriv (deriv f) x := by
  let χ := endpointCutoff R
  have hχ : ContDiff ℝ 2 χ := endpointCutoff_contDiff R
  have h₁ : deriv (fun b => χ b * f b) = fun b => deriv χ b * f b + χ b * deriv f b := by
    funext b
    exact ((hχ.differentiable (by norm_num) b).hasDerivAt.mul
      ((hF.differentiable (by norm_num) b).hasDerivAt)).deriv
  rw [show (fun b => endpointCutoff R b * f b) = (fun b => χ b * f b) from rfl,h₁]
  have h₂ := ((hχ.differentiable_deriv_two x).hasDerivAt.mul ((hF.differentiable (by norm_num) x).hasDerivAt)).add
    (((hχ.differentiable (by norm_num) x).hasDerivAt).mul (hF.differentiable_deriv_two x).hasDerivAt)
  exact h₂.deriv.trans (by unfold χ; ring)

set_option maxHeartbeats 1300000 in
/-- The oscillator endpoint heat equation extends to bounded `C²` tests with bounded
first and second derivatives. -/
theorem standardOscillatorLaplaceMeasure_weak_bounded {ω lam t₀ t₁ B : ℝ} (hω : 0 < ω)
    (hLam : 0 ≤ lam) (ht₀ : 0 < t₀) (ht : t₀ ≤ t₁) {f : ℝ → ℝ} (hF : ContDiff ℝ 2 f)
    (hB : ∀ x, ‖f x‖ ≤ B ∧ ‖deriv f x‖ ≤ B ∧ ‖deriv (deriv f) x‖ ≤ B) :
    (∫ b, f b ∂standardOscillatorLaplaceMeasure t₁ ω lam) -
      (∫ b, f b ∂standardOscillatorLaplaceMeasure t₀ ω lam) =
      ∫ t in t₀..t₁, ∫ b, (deriv (deriv f) b / 2 - oscillatorLaplacePotential ω lam b * f b)
          ∂standardOscillatorLaplaceMeasure t ω lam := by
  let fR (R b : ℝ) := endpointCutoff R b * f b
  let V := oscillatorLaplacePotential ω lam
  let g (b : ℝ) := deriv (deriv f) b/2 - V b * f b
  let gR (R b : ℝ) := deriv (deriv (fR R)) b/2 - V b * fR R b
  let μ (t : ℝ) := standardOscillatorLaplaceMeasure t ω lam
  obtain ⟨C,hC,hDeriv⟩ := endpointCutoff_derivatives_bounded
  let A := (C*B + 2*(C*B) + B)/2
  let G (b : ℝ) := A + B*V b
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0).1
  have hA : 0 ≤ A := by unfold A; positivity
  have hV (b : ℝ) : 0 ≤ V b := by unfold V oscillatorLaplacePotential; positivity
  have hVC : Continuous V := by unfold V oscillatorLaplacePotential; fun_prop
  have hFRC (R : ℝ) : ContDiff ℝ 2 (fR R) := (endpointCutoff_contDiff R).mul hF
  have hGRC (R : ℝ) : Continuous (gR R) :=
    (((hFRC R).deriv' (n := 1)).continuous_deriv_one.div_const _).sub (hVC.mul (hFRC R).continuous)
  have hFRBound (R b : ℝ) : ‖fR R b‖ ≤ B := by
    unfold fR
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (endpointCutoff_norm_le_one R b)).trans (hB b).1
  have hGRBound {R : ℝ} (hR : 1 ≤ R) (b : ℝ) : ‖gR R b‖ ≤ G b := by
    have hNorm : ‖deriv (deriv (fR R)) b‖ ≤ C*B + 2*(C*B) + B := by
      change ‖deriv (deriv (fun b => endpointCutoff R b * f b)) b‖ ≤ _
      rw [deriv2_cutoff_mul R hF]
      calc
        _ ≤ ‖deriv (deriv (endpointCutoff R)) b * f b‖ +
          ‖2 * (deriv (endpointCutoff R) b * deriv f b)‖ + ‖endpointCutoff R b * deriv (deriv f) b‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ _ := by
          simp only [norm_mul, Real.norm_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num)]
          exact add_le_add (add_le_add
            (mul_le_mul (hDeriv R hR b).2 (hB b).1 (norm_nonneg _) hC)
            (mul_le_mul_of_nonneg_left (mul_le_mul (hDeriv R hR b).1 (hB b).2.1 (norm_nonneg _) hC)
              (by norm_num)))
            (mul_le_mul (endpointCutoff_norm_le_one R b) (hB b).2.2 (norm_nonneg _) zero_le_one |>.trans_eq (one_mul _))
    refine (norm_sub_le _ _).trans ?_
    unfold G A
    rw [norm_div, norm_mul, Real.norm_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num), Real.norm_of_nonneg (hV b), mul_comm B]
    exact add_le_add (div_le_div_of_nonneg_right hNorm (by norm_num))
      (mul_le_mul_of_nonneg_left (hFRBound R b) (hV b))
  have hFRLim (b : ℝ) : Tendsto (fun R => fR R b) atTop (𝓝 (f b)) := by
    exact tendsto_const_nhds.congr' ((endpointCutoff_mul_eventuallyEq (f := f) b).mono fun _ h => h.eq_of_nhds.symm)
  have hGRLim (b : ℝ) : Tendsto (fun R => gR R b) atTop (𝓝 (g b)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [endpointCutoff_mul_eventuallyEq (f := f) b] with R h
    have hEq : fR R b = f b := h.eq_of_nhds
    unfold g gR
    rw [h.deriv.deriv_eq,hEq]
  have hFLim {t : ℝ} (ht : 0 < t) :
      Tendsto (fun R => ∫ b, fR R b ∂μ t) atTop (𝓝 (∫ b, f b ∂μ t)) := by
    have : IsFiniteMeasure (μ t) := isFiniteMeasure_of_le _ (standardOscillatorLaplaceMeasure_le ht hω hLam)
    exact tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      (Eventually.of_forall fun R => (hFRC R).continuous.aestronglyMeasurable)
      (Eventually.of_forall fun R => ae_of_all _ (hFRBound R)) (integrable_const _)
      (ae_of_all _ hFRLim)
  have hGI (t : ℝ) : Integrable G (gaussianReal 0 t.toNNReal) := by
    exact (integrable_const _).add ((integrable_oscillatorLaplacePotential_gaussian t ω lam).const_mul _)
  have hGLim {t : ℝ} (ht : 0 < t) :
      Tendsto (fun R => ∫ b, gR R b ∂μ t) atTop (𝓝 (∫ b, g b ∂μ t)) := by
    exact tendsto_integral_filter_of_dominated_convergence G
      (Eventually.of_forall fun R => (hGRC R).aestronglyMeasurable)
      ((eventually_ge_atTop (1 : ℝ)).mono fun _ hR => ae_of_all _ (hGRBound hR))
      ((hGI t).mono_measure (standardOscillatorLaplaceMeasure_le ht hω hLam)) (ae_of_all _ hGRLim)
  let D := A + B * (lam * Real.exp (2*t₁) + (ω^2/2) * Real.exp (8*t₁))
  have hDom {t R : ℝ} (ht : t ∈ Ioc t₀ t₁) (hR : 1 ≤ R) : ‖∫ b, gR R b ∂μ t‖ ≤ D := by
    have htpos := ht₀.trans ht.1
    have hle := standardOscillatorLaplaceMeasure_le htpos hω hLam
    have hGμ := (hGI t).mono_measure hle
    have hInt := hGμ.mono' (hGRC R).aestronglyMeasurable (ae_of_all _ (hGRBound hR))
    calc
      _ ≤ ∫ b, ‖gR R b‖ ∂μ t := norm_integral_le_integral_norm _
      _ ≤ ∫ b, G b ∂μ t := integral_mono hInt.norm hGμ (hGRBound hR)
      _ ≤ ∫ b, G b ∂gaussianReal 0 t.toNNReal := integral_mono_measure hle
        (ae_of_all _ fun b => add_nonneg hA (mul_nonneg hB₀ (hV b))) (hGI t)
      _ ≤ D := by
        unfold G V D
        rw [integral_add (integrable_const _) ((integrable_oscillatorLaplacePotential_gaussian t ω lam).const_mul B),
          integral_const, integral_const_mul]
        simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (integral_oscillatorLaplacePotential_gaussian_le htpos.le ht.2 ω hLam) hB₀)
  have hTimeLim : Tendsto (fun R => ∫ t in t₀..t₁, ∫ b, gR R b ∂μ t) atTop
      (𝓝 (∫ t in t₀..t₁, ∫ b, g b ∂μ t)) := by
    simp only [intervalIntegral.integral_of_le ht]
    exact tendsto_integral_filter_of_dominated_convergence (fun _ => D)
      (Eventually.of_forall fun R => (measurable_integral_standardOscillatorLaplaceMeasure ω lam
        (hGRC R).measurable).aestronglyMeasurable)
      ((eventually_ge_atTop (1 : ℝ)).mono fun _ hR => ae_restrict_of_forall_mem measurableSet_Ioc
        (fun _ h => hDom h hR)) (integrable_const _)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ h => hGLim (ht₀.trans h.1))
  have hEq : (fun R => (∫ b, fR R b ∂μ t₁) - ∫ b, fR R b ∂μ t₀) =ᶠ[atTop]
      (fun R => ∫ t in t₀..t₁, ∫ b, gR R b ∂μ t) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact standardOscillatorLaplaceMeasure_weak_compact hω hLam ht₀ ht (hFRC R)
      (endpointCutoff_hasCompactSupport hR |>.mul_right)
  exact tendsto_nhds_unique_of_eventuallyEq ((hFLim (ht₀.trans_le ht)).sub (hFLim ht₀)) hTimeLim hEq

private theorem scalar_damped_duhamel {T c M u₀ : ℝ} (hT : 0 < T) {u v : ℝ → ℝ}
    (hu : IntervalIntegrable u volume 0 T) (hv : IntervalIntegrable v volume 0 T)
    (hInit : Tendsto u (𝓝[>] 0) (𝓝 u₀))
    (hEvolution : ∀ s > 0, ∀ t ∈ Icc s T,
      u t - u s = ∫ z in s..t, -c * u z - v z) :
    u T = Real.exp (-(M+c)*T)*u₀ + ∫ s in (0 : ℝ)..T, Real.exp (-(M+c)*(T-s))*(M*u s-v s) := by
  let r (s : ℝ) := -c * u s - v s
  let U (t : ℝ) := u₀ + ∫ s in (0 : ℝ)..t, r s
  let E (s : ℝ) := Real.exp (-(M+c)*(T-s))
  have hR : IntervalIntegrable r volume 0 T := (hu.const_mul _).sub hv
  have h₀ : (0 : ℝ) ∈ uIcc 0 T := left_mem_uIcc
  have hAc : AbsolutelyContinuousOnInterval (fun t => ∫ s in (0 : ℝ)..t, r s) 0 T :=
    hR.absolutelyContinuousOnInterval_intervalIntegral h₀
  have hConst : ContDiffOn ℝ 1 (fun _ : ℝ => u₀) (uIcc 0 T) := contDiffOn_const
  have hUac : AbsolutelyContinuousOnInterval U 0 T :=
    hConst.absolutelyContinuousOnInterval.add hAc
  have hU₀ : U 0 = u₀ := by simp [U]
  have hEq (t : ℝ) (ht : t ∈ Ioc 0 T) : U t = u t := by
    have hLo : 𝓝[>] (0 : ℝ) ≤ 𝓝[uIcc 0 T] 0 := by
      apply nhdsWithin_le_of_mem
      rw [uIcc_of_le hT.le]
      filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0),
        (Iic_mem_nhds hT : Iic T ∈ 𝓝 (0 : ℝ)) |> mem_nhdsWithin_of_mem_nhds] with s hs hs'
      exact ⟨hs.le,hs'⟩
    have hPrim : Tendsto (fun t => ∫ s in (0 : ℝ)..t, r s) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hAc.continuousOn 0 h₀).tendsto.mono_left hLo
    have hRel : (fun a => u a - ∫ s in (0 : ℝ)..a, r s) =ᶠ[𝓝[>] 0]
        (fun _ => u t - ∫ s in (0 : ℝ)..t, r s) := by
      filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0),
        (Iic_mem_nhds ht.1 : Iic t ∈ 𝓝 (0 : ℝ)) |> mem_nhdsWithin_of_mem_nhds] with a ha ha'
      have hRt : IntervalIntegrable r volume 0 t := hR.mono_set
        (by rw [uIcc_of_le ht.1.le,uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2)
      have hRa : IntervalIntegrable r volume 0 a := hR.mono_set
        (by rw [uIcc_of_le ha.le,uIcc_of_le hT.le]; exact Icc_subset_Icc_right (ha'.trans ht.2))
      have h := hEvolution a ha t ⟨ha',ht.2⟩
      change u t - u a = ∫ s in a..t, r s at h
      rw [← intervalIntegral.integral_interval_sub_left hRt hRa] at h
      linarith
    have hLim := tendsto_nhds_unique_of_eventuallyEq (hInit.sub hPrim) tendsto_const_nhds hRel
    dsimp only [U]
    linarith
  have hEc : ContDiff ℝ 1 E := by unfold E; fun_prop
  have hEac : AbsolutelyContinuousOnInterval E 0 T := hEc.contDiffOn.absolutelyContinuousOnInterval
  have hE' (s : ℝ) : deriv E s = (M+c) * E s := by
    have h : HasDerivAt E (E s * (-(M+c)*(0-1))) s :=
      (((hasDerivAt_const s T).sub (hasDerivAt_id s)).const_mul (-(M+c))).exp
    exact h.deriv.trans (by ring)
  have hI : (∫ s in (0 : ℝ)..T, E s * (M*u s - v s)) = u T - Real.exp (-(M+c)*T)*u₀ := by
    rw [← hEq T ⟨hT,le_rfl⟩, ← hU₀]
    have hIBP := AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub hEac hUac
    have hEnd : E T * U T - E 0 * U 0 = U T - Real.exp (-(M+c)*T)*U 0 := by simp [E]
    rw [← hEnd, ← hIBP]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hR.ae_hasDerivAt_integral] with s hs hs'
    have hMem : s ∈ uIcc 0 T := uIoc_subset_uIcc hs'
    rw [uIoc_of_le hT.le] at hs'
    have hD := (hs hMem 0 h₀).const_add u₀
    have hDu : deriv U s = r s := hD.deriv
    rw [hE' s,hDu,hEq s hs']
    unfold r
    ring
  linarith only [hI]

set_option maxHeartbeats 1600000 in
/-- Duhamel's equation for the candidate endpoint kernel tested against
a bounded eigenfunction of the one-dimensional heat generator. -/
theorem standardOscillatorLaplaceMeasure_eigenfunction_duhamel {ω lam T ξ M B : ℝ} (hω : 0 < ω)
    (hLam : 0 ≤ lam) (hT : 0 < T) {f : ℝ → ℝ} (hF : ContDiff ℝ 2 f)
    (hB : ∀ b, ‖f b‖ ≤ B ∧ ‖deriv f b‖ ≤ B ∧ ‖deriv (deriv f) b‖ ≤ B)
    (hEig : ∀ b, deriv (deriv f) b = -ξ^2 * f b) :
    (∫ b, f b ∂standardOscillatorLaplaceMeasure T ω lam) =
      Real.exp (-(M+ξ^2/2)*T)*f 0 + ∫ s in (0 : ℝ)..T, Real.exp (-(M+ξ^2/2)*(T-s)) *
        ∫ b, (M - oscillatorLaplacePotential ω lam b) * f b ∂standardOscillatorLaplaceMeasure s ω lam := by
  let μ (s : ℝ) := standardOscillatorLaplaceMeasure s ω lam
  let V := oscillatorLaplacePotential ω lam
  let u (s : ℝ) := ∫ b, f b ∂μ s
  let v (s : ℝ) := ∫ b, V b * f b ∂μ s
  have hf := hF.continuous.measurable
  have hVmeas : Measurable V := by unfold V oscillatorLaplacePotential; fun_prop
  have hVB (b : ℝ) : 0 ≤ V b := by unfold V oscillatorLaplacePotential; positivity
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0).1
  have hFInt {s : ℝ} (hs : 0 < s) : Integrable f (μ s) := by
    have : IsFiniteMeasure (μ s) := isFiniteMeasure_of_le _ (standardOscillatorLaplaceMeasure_le hs hω hLam)
    exact Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ fun b => (hB b).1)
  have hVInt {s : ℝ} (hs : 0 < s) : Integrable (fun b => V b * f b) (μ s) := by
    refine (((integrable_oscillatorLaplacePotential_gaussian s ω lam).const_mul B).mono_measure
      (standardOscillatorLaplaceMeasure_le hs hω hLam)).mono'
      (hVmeas.mul hf).aestronglyMeasurable (ae_of_all _ fun b => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hVB b), mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB b).1 (hVB b)
  have hu : IntervalIntegrable u volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    refine Integrable.of_bound (measurable_integral_standardOscillatorLaplaceMeasure ω lam hf).aestronglyMeasurable
      B (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_)
    have hμ := standardOscillatorLaplaceMeasure_le hs.1 hω hLam
    have hInt : Integrable f (gaussianReal 0 s.toNNReal) :=
      Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ fun b => (hB b).1)
    calc
      ‖u s‖ ≤ ∫ b, ‖f b‖ ∂μ s := norm_integral_le_integral_norm _
      _ ≤ ∫ b, ‖f b‖ ∂gaussianReal 0 s.toNNReal := integral_mono_measure hμ
        (ae_of_all _ fun _ => norm_nonneg _) hInt.norm
      _ ≤ B := (integral_mono hInt.norm (integrable_const B) (fun b => (hB b).1)).trans_eq (by simp)
  have hv : IntervalIntegrable v volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    refine Integrable.of_bound (measurable_integral_standardOscillatorLaplaceMeasure ω lam (hVmeas.mul hf)).aestronglyMeasurable
      (B * (lam*Real.exp (2*T) + (ω^2/2)*Real.exp (8*T))) (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_)
    have hμ := standardOscillatorLaplaceMeasure_le hs.1 hω hLam
    have hInt := (integrable_oscillatorLaplacePotential_gaussian s ω lam).const_mul B
    calc
      ‖v s‖ ≤ ∫ b, ‖V b * f b‖ ∂μ s := norm_integral_le_integral_norm _
      _ ≤ ∫ b, B*V b ∂μ s := integral_mono (hVInt hs.1).norm (hInt.mono_measure hμ) (fun b => by
        rw [norm_mul, Real.norm_of_nonneg (hVB b),mul_comm B]
        exact mul_le_mul_of_nonneg_left (hB b).1 (hVB b))
      _ ≤ ∫ b, B*V b ∂gaussianReal 0 s.toNNReal :=
        integral_mono_measure hμ (ae_of_all _ fun b => mul_nonneg hB₀ (hVB b)) hInt
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_oscillatorLaplacePotential_gaussian_le hs.1.le hs.2 ω hLam) hB₀
  let fBound : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.mkOfBound ⟨f,hF.continuous⟩ (2*B)
    (fun x y => by change dist (f x) (f y) ≤ _; rw [dist_eq_norm]; exact
      (norm_sub_le _ _).trans (by linarith [(hB x).1,(hB y).1]))
  have hInit : Tendsto u (𝓝[>] 0) (𝓝 (f 0)) := standardOscillatorLaplaceMeasure_tendsto_initial hω hLam fBound
  have hEv (s : ℝ) (hs : 0 < s) (t : ℝ) (ht : t ∈ Icc s T) :
      u t - u s = ∫ z in s..t, -(ξ^2/2) * u z - v z := by
    refine (standardOscillatorLaplaceMeasure_weak_bounded hω hLam hs ht.1 hF hB).trans ?_
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le ht.1] at hz
    have hzpos := hs.trans_le hz.1
    simp_rw [hEig]
    change (∫ b, -ξ^2*f b/2 - V b * f b ∂μ z) = -(ξ^2/2)*u z-v z
    have hR : (fun b => -ξ^2*f b/2) = fun b => -(ξ^2/2)*f b := by funext b; ring
    rw [show (fun b => -ξ^2*f b/2 - V b*f b) = (fun b => -(ξ^2/2)*f b - V b*f b) from
      funext fun b => congrArg (fun x => x - V b*f b) (congrFun hR b),
      integral_sub ((hFInt hzpos).const_mul _) (hVInt hzpos),integral_const_mul]
  refine (scalar_damped_duhamel hT (c := ξ^2/2) (M := M) hu hv hInit hEv).trans ?_
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards with s hs
  rw [uIoc_of_le hT.le] at hs
  congr 1
  rw [show (fun b => (M-V b)*f b) = fun b => M*f b - V b*f b from funext fun b => sub_mul _ _ _,
    integral_sub ((hFInt hs.1).const_mul _) (hVInt hs.1),integral_const_mul]

end KPZJT.Geometry
