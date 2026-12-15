import KPZJT.Proofs.GeometryOscillatorMeasure
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

namespace KPZJT.Geometry

private theorem measurable_oscillatorPathLaplaceMeasure_pos (ω lam : ℝ) :
    Measurable (fun t => if 0 < t then standardOscillatorPathLaplaceMeasure t ω lam else 0) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  let P := wienerLaw 1 1
  let A (t : ℝ) (η : Profile) := Real.sqrt t • η
  let X (p : ℝ × Profile) := pathEnd (A p.1 p.2)
  let D (p : ℝ × Profile) := ENNReal.ofReal (Real.exp (-lam*(p.1*pathArea 1 ((2 : ℝ) • A p.1 p.2)) -
    ω^2/2*(p.1*quadraticArea 1 ((2 : ℝ) • A p.1 p.2))))
  have hA : Continuous (fun p : ℝ × Profile => A p.1 p.2) := by unfold A; fun_prop
  have hX : Measurable X := ((show Continuous pathEnd from continuous_eval_const _).comp hA).measurable
  have hD : Measurable D := by
    have hF := continuous_pathArea 1
    have hQ := continuous_quadraticArea 1
    unfold D
    fun_prop
  have hEq (t : ℝ) (ht : 0 < t) : standardOscillatorPathLaplaceMeasure t ω lam S =
      ∫⁻ η, (X ⁻¹' S).indicator D (t,η) ∂P := by
    have hP : P.map (A t) = wienerLaw t 1 := by
      dsimp only [P,A,wienerLaw]
      rw [wienerMeasure_map_smul,Real.sq_sqrt ht.le]
      simp
    let K : Profile → ℝ≥0∞ := fun η => ENNReal.ofReal (Real.exp (-oscillatorCumulativePotential t ω lam η t))
    have hEnd : Measurable pathEnd := (continuous_eval_const _).measurable
    have hK : Measurable K := by
      unfold K
      simp_rw [oscillatorCumulativePotential_terminal ht]
      have hF := continuous_pathArea t
      have hQ := continuous_quadraticArea t
      fun_prop
    have hAt : Measurable (A t) := measurable_const_smul _
    rw [standardOscillatorPathLaplaceMeasure, Measure.map_apply hEnd hS, withDensity_apply _ (hEnd hS),
      ← hP, setLIntegral_map (hEnd hS) hK hAt, ← lintegral_indicator (hAt (hEnd hS))]
    apply lintegral_congr
    intro η
    change ((A t) ⁻¹' (pathEnd ⁻¹' S)).indicator (K ∘ A t) η = _
    by_cases h : X (t,η) ∈ S
    · rw [indicator_of_mem (show η ∈ (A t) ⁻¹' (pathEnd ⁻¹' S) from h),
        indicator_of_mem (show (t,η) ∈ X ⁻¹' S from h)]
      have hF (η : Profile) : pathArea t η = t*pathArea 1 η := by simp only [pathArea,one_mul]
      have hQ (η : Profile) : quadraticArea t η = t*quadraticArea 1 η := by
        simp only [quadraticArea,quadraticAreaAt,one_mul]
      change ENNReal.ofReal (Real.exp (-oscillatorCumulativePotential t ω lam (A t η) t)) = D (t,η)
      rw [oscillatorCumulativePotential_terminal ht,hF,hQ]
      unfold D
      congr 2
      ring
    · rw [indicator_of_notMem (show η ∉ (A t) ⁻¹' (pathEnd ⁻¹' S) from h),
        indicator_of_notMem (show (t,η) ∉ X ⁻¹' S from h)]
  have hJoint : Measurable (fun t => ∫⁻ η, (X ⁻¹' S).indicator D (t,η) ∂P) :=
    (hD.indicator (hX hS)).lintegral_prod_right'
  have hMeas : Measurable (fun t => if 0 < t then (∫⁻ η, (X ⁻¹' S).indicator D (t,η) ∂P) else 0) :=
    hJoint.ite (measurableSet_lt measurable_const measurable_id) measurable_const
  convert hMeas using 1
  funext t
  by_cases ht : 0 < t
  · simp [ht,hEq t ht]
  · simp [ht]

/-- Candidate endpoint laws over positive time, extended by the zero measure at nonpositive times. -/
def standardOscillatorLaplaceKernel (ω lam : ℝ) : Kernel ℝ ℝ :=
  ⟨fun t => if 0 < t then standardOscillatorLaplaceMeasure t ω lam else 0,
    (measurable_standardOscillatorLaplaceMeasure ω lam).ite
      (measurableSet_lt measurable_const measurable_id) measurable_const⟩

/-- Weighted Brownian endpoint laws over positive time, extended by zero at nonpositive times. -/
def standardOscillatorPathLaplaceKernel (ω lam : ℝ) : Kernel ℝ ℝ :=
  ⟨fun t => if 0 < t then standardOscillatorPathLaplaceMeasure t ω lam else 0,
    measurable_oscillatorPathLaplaceMeasure_pos ω lam⟩

theorem standardOscillatorLaplaceKernel_apply_pos {t ω lam : ℝ} (ht : 0 < t) :
    standardOscillatorLaplaceKernel ω lam t = standardOscillatorLaplaceMeasure t ω lam := ite_eq_left ht

theorem standardOscillatorPathLaplaceKernel_apply_pos {t ω lam : ℝ} (ht : 0 < t) :
    standardOscillatorPathLaplaceKernel ω lam t = standardOscillatorPathLaplaceMeasure t ω lam := ite_eq_left ht

theorem isFiniteKernel_standardOscillatorLaplaceKernel {ω lam : ℝ} (hω : 0 < ω) (hLam : 0 ≤ lam) :
    IsFiniteKernel (standardOscillatorLaplaceKernel ω lam) := by
  refine ⟨⟨1,ENNReal.one_lt_top,fun t => ?_⟩⟩
  by_cases ht : 0 < t
  · rw [standardOscillatorLaplaceKernel_apply_pos ht]
    exact (standardOscillatorLaplaceMeasure_le ht hω hLam univ).trans_eq measure_univ
  · change (if 0 < t then standardOscillatorLaplaceMeasure t ω lam else 0) univ ≤ 1
    simp [ht]

theorem isFiniteKernel_standardOscillatorPathLaplaceKernel {ω lam : ℝ} (hLam : 0 ≤ lam) :
    IsFiniteKernel (standardOscillatorPathLaplaceKernel ω lam) := by
  refine ⟨⟨1,ENNReal.one_lt_top,fun t => ?_⟩⟩
  by_cases ht : 0 < t
  · rw [standardOscillatorPathLaplaceKernel_apply_pos ht]
    exact (standardOscillatorPathLaplaceMeasure_le ht hLam univ).trans_eq measure_univ
  · change (if 0 < t then standardOscillatorPathLaplaceMeasure t ω lam else 0) univ ≤ 1
    simp [ht]

/-- A Gaussian transition in the endpoint coordinate from time `s` to terminal time `T`. -/
def oscillatorEndpointHeatKernel (T : ℝ) : Kernel (ℝ × ℝ) ℝ :=
  ⟨fun p => gaussianReal p.2 (T-p.1).toNNReal, measurable_gaussianReal.comp
    (show Measurable (fun p : ℝ × ℝ => (p.2,(T-p.1).toNNReal)) by fun_prop)⟩

instance (T : ℝ) : IsMarkovKernel (oscillatorEndpointHeatKernel T) :=
  ⟨fun p => show IsProbabilityMeasure (gaussianReal p.2 (T-p.1).toNNReal) from inferInstance⟩

theorem integral_oscillatorEndpointHeatKernel (T s b : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ y, f y ∂oscillatorEndpointHeatKernel T (s,b)) = oscillatorHeatAverage (T-s) f b := by
  change (∫ y, f y ∂gaussianReal b (T-s).toNNReal) = _
  rw [← show (gaussianReal 0 (T-s).toNNReal).map (fun x : ℝ => b+x) = gaussianReal b (T-s).toNNReal from
    by simpa only [zero_add] using gaussianReal_map_const_add (μ := 0) (v := (T-s).toNNReal) b]
  exact integral_map (measurable_const.add measurable_id).aemeasurable hf.aestronglyMeasurable

theorem measurable_oscillatorHeatAverage (t : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (oscillatorHeatAverage t f) := by
  have h := (hf.stronglyMeasurable.integral_kernel (κ := oscillatorEndpointHeatKernel t)).measurable
  have hComp := h.comp (measurable_const.prodMk measurable_id : Measurable (fun b : ℝ => ((0 : ℝ), b)))
  simpa only [Function.comp_def, integral_oscillatorEndpointHeatKernel _ _ _ hf, sub_zero] using hComp

theorem norm_oscillatorHeatAverage_le (t b : ℝ) {B : ℝ} {f : ℝ → ℝ}
    (hf : Measurable f) (hB : ∀ x, ‖f x‖ ≤ B) :
    ‖oscillatorHeatAverage t f b‖ ≤ B := by
  have h := integral_oscillatorEndpointHeatKernel t 0 b hf
  rw [sub_zero] at h
  rw [← h]
  simpa using norm_integral_le_of_norm_le_const (μ := oscillatorEndpointHeatKernel t (0,b)) (ae_of_all _ hB)

theorem integrable_oscillatorDuhamelEndpoint {t M ω lam B : ℝ} {μ : Measure ℝ}
    (hμ : μ ≤ gaussianReal 0 t.toNNReal) {w : ℝ → ℝ} (hw : Measurable w)
    (hw₀ : ∀ b, 0 ≤ w b) (hwB : ∀ b, w b ≤ M + oscillatorLaplacePotential ω lam b)
    (u : ℝ) {f : ℝ → ℝ} (hf : Measurable f) (hB : ∀ b, ‖f b‖ ≤ B) :
    Integrable (fun b => w b * oscillatorHeatAverage u f b) μ := by
  have hInt : Integrable (fun b => M + oscillatorLaplacePotential ω lam b) μ :=
    ((integrable_const _).add (integrable_oscillatorLaplacePotential_gaussian t ω lam)).mono_measure hμ
  refine (hInt.mul_const B).mono' (hw.mul (measurable_oscillatorHeatAverage u hf)).aestronglyMeasurable
    (ae_of_all _ fun b => ?_)
  rw [norm_mul, Real.norm_of_nonneg (hw₀ b)]
  exact mul_le_mul (hwB b) (norm_oscillatorHeatAverage_le u b hf hB) (norm_nonneg _)
    ((hw₀ b).trans (hwB b))

/-- Transport the time integral of an endpoint kernel, weighted in its endpoint coordinate,
to the terminal time by the Gaussian heat kernel. -/
def oscillatorDuhamelMeasure (T M : ℝ) (κ : Kernel ℝ ℝ) (w : ℝ → ℝ) : Measure ℝ :=
  oscillatorEndpointHeatKernel T ∘ₘ
    (((volume.restrict (Ioc 0 T)) ⊗ₘ κ).withDensity
      (fun p => ENNReal.ofReal (Real.exp (-M*(T-p.1))*w p.2)))

private theorem oscillatorDuhamelWeight_integrable {T M ω lam : ℝ} (hM : 0 ≤ M) (hLam : 0 ≤ lam)
    {κ : Kernel ℝ ℝ} [IsFiniteKernel κ] (hκ : ∀ t > 0, κ t ≤ gaussianReal 0 t.toNNReal)
    {w : ℝ → ℝ} (hw : Measurable w) (hw₀ : ∀ b, 0 ≤ w b)
    (hwB : ∀ b, w b ≤ M + oscillatorLaplacePotential ω lam b) :
    Integrable (fun p : ℝ × ℝ => Real.exp (-M*(T-p.1))*w p.2) ((volume.restrict (Ioc 0 T)) ⊗ₘ κ) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
  let W : ℝ × ℝ → ℝ := fun p => Real.exp (-M*(T-p.1))*w p.2
  let V := oscillatorLaplacePotential ω lam
  have hV (b : ℝ) : 0 ≤ V b := by unfold V oscillatorLaplacePotential; positivity
  have hW : Measurable W := by unfold W; fun_prop
  have hB (t : ℝ) : Integrable (fun b => M + V b) (gaussianReal 0 t.toNNReal) :=
    (integrable_const _).add (integrable_oscillatorLaplacePotential_gaussian t ω lam)
  have hwi (t : ℝ) : Integrable w (gaussianReal 0 t.toNNReal) := (hB t).mono' hw.aestronglyMeasurable
    (ae_of_all _ fun b => by rw [Real.norm_of_nonneg (hw₀ b)]; exact hwB b)
  apply (Measure.integrable_compProd_iff hW.aestronglyMeasurable).mpr
  refine ⟨ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht =>
    ((hwi t).mono_measure (hκ t ht.1)).const_mul (Real.exp (-M*(T-t)))), ?_⟩
  let C := M + (lam * Real.exp (2*T) + ω^2/2*Real.exp (8*T))
  refine Integrable.of_bound (hW.norm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
  have hExp : Real.exp (-M*(T-t)) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hM) (sub_nonneg.mpr ht.2))
  have hPoint (b : ℝ) : ‖W (t,b)‖ ≤ M+V b := by
    change ‖Real.exp (-M*(T-t))*w b‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hw₀ b))]
    exact (mul_le_of_le_one_left (hw₀ b) hExp).trans (hwB b)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  calc
    _ ≤ ∫ b, M+V b ∂κ t := integral_mono (((hwi t).mono_measure (hκ t ht.1)).const_mul
      (Real.exp (-M*(T-t)))).norm ((hB t).mono_measure (hκ t ht.1)) hPoint
    _ ≤ ∫ b, M+V b ∂gaussianReal 0 t.toNNReal := integral_mono_measure (hκ t ht.1)
      (ae_of_all _ fun b => add_nonneg hM (hV b)) (hB t)
    _ ≤ C := by
      rw [integral_add (integrable_const _) (integrable_oscillatorLaplacePotential_gaussian t ω lam),
        integral_const]
      simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
      exact add_le_add le_rfl (integral_oscillatorLaplacePotential_gaussian_le ht.1.le ht.2 ω hLam)

theorem oscillatorDuhamelMeasure_finite {T M ω lam : ℝ} (hM : 0 ≤ M) (hLam : 0 ≤ lam)
    {κ : Kernel ℝ ℝ} [IsFiniteKernel κ] (hκ : ∀ t > 0, κ t ≤ gaussianReal 0 t.toNNReal)
    {w : ℝ → ℝ} (hw : Measurable w) (hw₀ : ∀ b, 0 ≤ w b)
    (hwB : ∀ b, w b ≤ M + oscillatorLaplacePotential ω lam b) :
    IsFiniteMeasure (oscillatorDuhamelMeasure T M κ w) := by
  let W := fun p : ℝ × ℝ => Real.exp (-M*(T-p.1))*w p.2
  let μ := (volume.restrict (Ioc 0 T)) ⊗ₘ κ
  have hInt : Integrable W μ := oscillatorDuhamelWeight_integrable hM hLam hκ hw hw₀ hwB
  have : IsFiniteMeasure (μ.withDensity (fun p => ENNReal.ofReal (W p))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun p => mul_nonneg (Real.exp_pos _).le (hw₀ p.2))]
    exact ENNReal.ofReal_lt_top
  change IsFiniteMeasure (oscillatorEndpointHeatKernel T ∘ₘ (μ.withDensity (fun p => ENNReal.ofReal (W p))))
  infer_instance

private theorem oscillatorDuhamelFunction_integrable {T B : ℝ} {μ : Measure (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    (hW : Measurable W) (hInt : Integrable W μ) {f : ℝ → ℝ} (hf : Measurable f) (hB : ∀ b, ‖f b‖ ≤ B) :
    Integrable (fun p => W p * ∫ b, f b ∂oscillatorEndpointHeatKernel T p) μ := by
  let A := fun p => ∫ b, f b ∂oscillatorEndpointHeatKernel T p
  have hA := (hf.stronglyMeasurable.integral_kernel (κ := oscillatorEndpointHeatKernel T)).measurable
  refine (hInt.norm.mul_const B).mono' (hW.mul hA).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  change ‖W p*A p‖ ≤ ‖W p‖ * B
  rw [norm_mul]
  have hAb : ‖A p‖ ≤ B := by
    simpa [A] using (norm_integral_le_of_norm_le_const (μ := oscillatorEndpointHeatKernel T p) (ae_of_all _ hB))
  exact mul_le_mul_of_nonneg_left hAb (norm_nonneg _)

theorem intervalIntegrable_oscillatorDuhamelPairing {T M ω lam B : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hLam : 0 ≤ lam) {κ : Kernel ℝ ℝ} [IsFiniteKernel κ] (hκ : ∀ t > 0, κ t ≤ gaussianReal 0 t.toNNReal)
    {w : ℝ → ℝ} (hw : Measurable w) (hw₀ : ∀ b, 0 ≤ w b)
    (hwB : ∀ b, w b ≤ M + oscillatorLaplacePotential ω lam b) {f : ℝ → ℝ}
    (hf : Measurable f) (hB : ∀ b, ‖f b‖ ≤ B) :
    IntervalIntegrable (fun s => Real.exp (-M*(T-s)) * ∫ b, w b * oscillatorHeatAverage (T-s) f b ∂κ s)
      volume 0 T := by
  let A := fun p => ∫ b, f b ∂oscillatorEndpointHeatKernel T p
  let W := fun p : ℝ × ℝ => Real.exp (-M*(T-p.1))*w p.2
  let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
  have hW : Measurable W := by unfold W; fun_prop
  have hA := (hf.stronglyMeasurable.integral_kernel (κ := oscillatorEndpointHeatKernel T)).measurable
  have hInt : Integrable W (μ ⊗ₘ κ) := oscillatorDuhamelWeight_integrable hM hLam hκ hw hw₀ hwB
  have hF : Integrable (fun p => W p*A p) (μ ⊗ₘ κ) := oscillatorDuhamelFunction_integrable hW hInt hf hB
  have hNorm := (Measure.integrable_compProd_iff hF.aestronglyMeasurable).mp hF |>.2
  have hInner : Integrable (fun s => ∫ b, W (s,b)*A (s,b) ∂κ s) μ :=
    hNorm.mono' ((hW.mul hA).stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).aestronglyMeasurable
      (ae_of_all _ fun s => norm_integral_le_integral_norm _)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  refine hInner.congr (ae_of_all _ fun s => ?_)
  change (∫ b, (Real.exp (-M*(T-s))*w b)*A (s,b) ∂κ s) = _
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  have hEq : (∫ b, w b * A (s,b) ∂κ s) = ∫ b, w b * oscillatorHeatAverage (T-s) f b ∂κ s :=
    integral_congr_ae (ae_of_all _ fun b => congrArg (w b * ·) (integral_oscillatorEndpointHeatKernel T s b hf))
  exact congrArg (Real.exp (-M*(T-s)) * ·) hEq

set_option maxHeartbeats 1300000 in
theorem integral_oscillatorDuhamelMeasure {T M ω lam B : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M) (hLam : 0 ≤ lam)
    {κ : Kernel ℝ ℝ} [IsFiniteKernel κ] (hκ : ∀ t > 0, κ t ≤ gaussianReal 0 t.toNNReal)
    {w : ℝ → ℝ} (hw : Measurable w) (hw₀ : ∀ b, 0 ≤ w b)
    (hwB : ∀ b, w b ≤ M + oscillatorLaplacePotential ω lam b) {f : ℝ → ℝ}
    (hf : Measurable f) (hB : ∀ b, ‖f b‖ ≤ B) :
    (∫ b, f b ∂oscillatorDuhamelMeasure T M κ w) =
      ∫ s in (0 : ℝ)..T, Real.exp (-M*(T-s)) * ∫ b, w b * oscillatorHeatAverage (T-s) f b ∂κ s := by
  let K := oscillatorEndpointHeatKernel T
  let μ := (volume.restrict (Ioc 0 T)) ⊗ₘ κ
  let W := fun p : ℝ × ℝ => Real.exp (-M*(T-p.1))*w p.2
  let A := fun p : ℝ × ℝ => ∫ b, f b ∂K p
  let μW := μ.withDensity (fun p => ENNReal.ofReal (W p))
  have hμ : IsFiniteMeasure (K ∘ₘ μW) := oscillatorDuhamelMeasure_finite hM hLam hκ hw hw₀ hwB
  have hF : Integrable f (K ∘ₘ μW) := Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)
  have hW : Measurable W := by unfold W; fun_prop
  have hInt : Integrable W μ := oscillatorDuhamelWeight_integrable hM hLam hκ hw hw₀ hwB
  have hUse : Integrable (fun p => W p*A p) μ := oscillatorDuhamelFunction_integrable hW hInt hf hB
  change (∫ b, f b ∂K ∘ₘ μW) = _
  have hComp : (∫ b, f b ∂K ∘ₘ μW) = ∫ p, A p ∂μW := by
    rw [Measure.comp_eq_comp_const_apply] at hF ⊢
    rw [Kernel.integral_comp hF,Kernel.const_apply]
  rw [hComp]
  have hWeighted : (∫ p, A p ∂μW) = ∫ p, W p*A p ∂μ := by
    change (∫ p, A p ∂μ.withDensity (fun p => ENNReal.ofReal (W p))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hW.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      change (ENNReal.ofReal (W p)).toReal • A p = W p*A p
      rw [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (hw₀ p.2)),smul_eq_mul]
  rw [hWeighted, Measure.integral_compProd hUse, intervalIntegral.integral_of_le hT]
  apply integral_congr_ae
  exact ae_of_all _ fun s => by
    change (∫ b, (Real.exp (-M*(T-s))*w b)*A (s,b) ∂κ s) = _
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    have hInner : (∫ b, w b * A (s,b) ∂κ s) = ∫ b, w b * oscillatorHeatAverage (T-s) f b ∂κ s :=
      integral_congr_ae (ae_of_all _ fun b => congrArg (w b * ·) (integral_oscillatorEndpointHeatKernel T s b hf))
    exact congrArg (Real.exp (-M*(T-s)) * ·) hInner

end KPZJT.Geometry
