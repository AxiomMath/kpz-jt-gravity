import KPZJT.Proofs.GeometryOscillatorFourier

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace KPZJT.Geometry

private abbrev oscillatorEndpointTests :=
  {f : ℝ → ℝ // Measurable f ∧ ∀ b, ‖f b‖ ≤ 1}

private def oscillatorEndpointErrors (μ ν : Measure ℝ) : Set ℝ :=
  Set.range fun f : oscillatorEndpointTests => ‖(∫ b, f.1 b ∂μ) - ∫ b, f.1 b ∂ν‖

private def oscillatorEndpointError (μ ν : Measure ℝ) : ℝ :=
  sSup (oscillatorEndpointErrors μ ν)

private theorem oscillatorEndpointErrors_zero (μ ν : Measure ℝ) :
    0 ∈ oscillatorEndpointErrors μ ν := by
  refine ⟨⟨fun _ => 0, measurable_const, fun _ => by simp⟩, ?_⟩
  simp

private theorem oscillatorEndpointErrors_le_mass (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {a : ℝ}
    (ha : a ∈ oscillatorEndpointErrors μ ν) : a ≤ μ.real univ + ν.real univ := by
  obtain ⟨⟨f,hf,hB⟩,rfl⟩ := ha
  have hBound (ρ : Measure ℝ) [IsFiniteMeasure ρ] : ‖∫ b, f b ∂ρ‖ ≤ ρ.real univ := by
    simpa only [one_mul] using norm_integral_le_of_norm_le_const (μ := ρ) (ae_of_all _ hB)
  exact (norm_sub_le _ _).trans (add_le_add (hBound μ) (hBound ν))

private theorem oscillatorEndpointError_nonneg (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    0 ≤ oscillatorEndpointError μ ν :=
  le_csSup ⟨_,fun _ => oscillatorEndpointErrors_le_mass μ ν⟩ (oscillatorEndpointErrors_zero μ ν)

private theorem oscillatorEndpointError_le_mass (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    oscillatorEndpointError μ ν ≤ μ.real univ + ν.real univ :=
  csSup_le ⟨_,oscillatorEndpointErrors_zero μ ν⟩ (fun _ => oscillatorEndpointErrors_le_mass μ ν)

private theorem le_oscillatorEndpointError (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : ℝ → ℝ}
    (hf : Measurable f) (hB : ∀ b, ‖f b‖ ≤ 1) :
    ‖(∫ b, f b ∂μ) - ∫ b, f b ∂ν‖ ≤ oscillatorEndpointError μ ν :=
  le_csSup ⟨_,fun _ => oscillatorEndpointErrors_le_mass μ ν⟩ ⟨⟨f,hf,hB⟩,rfl⟩

private theorem eq_of_oscillatorEndpointError_eq_zero {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : oscillatorEndpointError μ ν = 0) : μ = ν := by
  ext S hS
  let f := S.indicator (1 : ℝ → ℝ)
  have hF : Measurable f := measurable_const.indicator hS
  have hB (b : ℝ) : ‖f b‖ ≤ 1 := by
    by_cases hb : b ∈ S <;> simp [f,hb]
  have hLe := le_oscillatorEndpointError μ ν hF hB
  change ‖(∫ b, S.indicator (1 : ℝ → ℝ) b ∂μ) - ∫ b, S.indicator (1 : ℝ → ℝ) b ∂ν‖ ≤ _ at hLe
  rw [h, integral_indicator_one hS, integral_indicator_one hS] at hLe
  have hReal := sub_eq_zero.mp (norm_le_zero_iff.mp hLe)
  simpa only [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ _),
    ENNReal.ofReal_toReal (measure_ne_top ν _)] using congrArg ENNReal.ofReal hReal

private def oscillatorDuhamelPairing (t M : ℝ) (κ : Kernel ℝ ℝ)
    (w f : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.exp (-M*(t-s)) * ∫ b, w b * oscillatorHeatAverage (t-s) f b ∂κ s

private def oscillatorDuhamelInitial (t M : ℝ) : Measure ℝ :=
  ENNReal.ofReal (Real.exp (-M*t)) • gaussianReal 0 t.toNNReal

private instance (t M : ℝ) : IsFiniteMeasure (oscillatorDuhamelInitial t M) := by
  unfold oscillatorDuhamelInitial
  exact (gaussianReal 0 t.toNNReal).smul_finite ENNReal.ofReal_ne_top

private theorem integral_eq_of_oscillatorDuhamel {ω lam t M : ℝ} {κ : Kernel ℝ ℝ} [IsFiniteKernel κ]
    (hκ : ∀ s > 0, κ s ≤ gaussianReal 0 s.toNNReal)
    (hLam : 0 ≤ lam) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (hD : κ t + oscillatorDuhamelMeasure t M κ (oscillatorDuhamelNegativeWeight ω lam M) =
      oscillatorDuhamelInitial t M + oscillatorDuhamelMeasure t M κ (oscillatorDuhamelPositiveWeight ω lam M))
    {f : ℝ → ℝ} (hf : Measurable f) (hB : ∀ b, ‖f b‖ ≤ 1) :
    (∫ b, f b ∂κ t) = (∫ b, f b ∂oscillatorDuhamelInitial t M) +
      ((∫ s in 0..t, oscillatorDuhamelPairing t M κ (oscillatorDuhamelPositiveWeight ω lam M) f s) -
       (∫ s in 0..t, oscillatorDuhamelPairing t M κ (oscillatorDuhamelNegativeWeight ω lam M) f s)) := by
  obtain ⟨hP,hP₀,hPB⟩ := oscillatorDuhamelPositiveWeight_data (ω := ω) hM hLam
  obtain ⟨hN,hN₀,hNB⟩ := oscillatorDuhamelNegativeWeight_data (ω := ω) hM hLam
  letI := oscillatorDuhamelMeasure_finite (T := t) hM hLam hκ hP hP₀ hPB
  letI := oscillatorDuhamelMeasure_finite (T := t) hM hLam hκ hN hN₀ hNB
  have hInt (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hB)
  have hEq := congrArg (fun μ : Measure ℝ => ∫ b, f b ∂μ) hD
  rw [integral_add_measure (hInt _) (hInt _), integral_add_measure (hInt _) (hInt _),
    integral_oscillatorDuhamelMeasure ht hM hLam hκ hP hP₀ hPB hf hB,
    integral_oscillatorDuhamelMeasure ht hM hLam hκ hN hN₀ hNB hf hB] at hEq
  unfold oscillatorDuhamelPairing
  linarith

private theorem oscillatorDuhamelPairing_negative_bound {T t s M ω lam : ℝ} (hs : 0 < s)
    (hsT : s ≤ T) (hM : 0 < M) (hLam : 0 ≤ lam) {κ : Kernel ℝ ℝ}
    (hκ : κ s ≤ gaussianReal 0 s.toNNReal) {f : ℝ → ℝ} (hf : Measurable f) (hB : ∀ b, ‖f b‖ ≤ 1) :
    ‖oscillatorDuhamelPairing t M κ (oscillatorDuhamelNegativeWeight ω lam M) f s‖ ≤
      Real.exp (-M*(t-s)) * ((2*lam^2*Real.exp (8*T) + 2*(ω^2/2)^2*Real.exp (32*T))/M) := by
  let wn := oscillatorDuhamelNegativeWeight ω lam M
  obtain ⟨hN,hN₀,hNB⟩ := oscillatorDuhamelNegativeWeight_data (ω := ω) hM.le hLam
  have hW : Integrable wn (κ s) := by
    refine (((integrable_const M).add (integrable_oscillatorLaplacePotential_gaussian s ω lam)).mono_measure hκ).mono'
      hN.aestronglyMeasurable (ae_of_all _ fun b => ?_)
    rw [Real.norm_of_nonneg (hN₀ b)]
    exact hNB b
  have hInt := integrable_oscillatorDuhamelEndpoint hκ hN hN₀ hNB (t-s) hf hB
  change ‖Real.exp (-M*(t-s)) * ∫ b, wn b*oscillatorHeatAverage (t-s) f b ∂κ s‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  calc
    _ ≤ ∫ b, ‖wn b*oscillatorHeatAverage (t-s) f b‖ ∂κ s := norm_integral_le_integral_norm _
    _ ≤ ∫ b, wn b ∂κ s := integral_mono hInt.norm hW (fun b => by
      rw [norm_mul, Real.norm_of_nonneg (hN₀ b)]
      exact mul_le_of_le_one_right (hN₀ b) (norm_oscillatorHeatAverage_le (t-s) b hf hB))
    _ ≤ _ := oscillatorLaplacePotential_cutoff_error hs.le hsT hM ω hLam hκ

private theorem oscillatorDuhamelPairing_positive_sub_bound {t s M ω lam : ℝ} (hM : 0 < M)
    (hLam : 0 ≤ lam) {κ ρ : Kernel ℝ ℝ} [IsFiniteKernel κ] [IsFiniteKernel ρ]
    {f : ℝ → ℝ} (hf : Measurable f) (hB : ∀ b, ‖f b‖ ≤ 1) :
    ‖oscillatorDuhamelPairing t M κ (oscillatorDuhamelPositiveWeight ω lam M) f s -
        oscillatorDuhamelPairing t M ρ (oscillatorDuhamelPositiveWeight ω lam M) f s‖ ≤
      Real.exp (-M*(t-s)) * (M * oscillatorEndpointError (κ s) (ρ s)) := by
  let wp := oscillatorDuhamelPositiveWeight ω lam M
  let g := fun b => wp b * oscillatorHeatAverage (t-s) f b / M
  obtain ⟨hP,hP₀,_⟩ := oscillatorDuhamelPositiveWeight_data (ω := ω) hM.le hLam
  have hg : Measurable g := (hP.mul (measurable_oscillatorHeatAverage (t-s) hf)).div_const M
  have hG (b : ℝ) : ‖g b‖ ≤ 1 := by
    change ‖wp b * oscillatorHeatAverage (t-s) f b / M‖ ≤ 1
    rw [norm_div, norm_mul, Real.norm_of_nonneg (hP₀ b), Real.norm_of_nonneg hM.le]
    exact (div_le_one hM).mpr ((mul_le_of_le_one_right (hP₀ b)
      (norm_oscillatorHeatAverage_le (t-s) b hf hB)).trans (oscillatorDuhamelPositiveWeight_le hM.le hLam b))
  change ‖Real.exp (-M*(t-s)) * (∫ b, wp b*oscillatorHeatAverage (t-s) f b ∂κ s) -
    Real.exp (-M*(t-s)) * (∫ b, wp b*oscillatorHeatAverage (t-s) f b ∂ρ s)‖ ≤ _
  rw [← mul_sub,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hPoint (b : ℝ) : wp b * oscillatorHeatAverage (t-s) f b = M * g b := by
    dsimp only [g]
    field_simp
  simp_rw [hPoint,integral_const_mul,← mul_sub,norm_mul,Real.norm_of_nonneg hM.le]
  exact mul_le_mul_of_nonneg_left (le_oscillatorEndpointError _ _ hg hG) hM.le

set_option maxHeartbeats 1100000 in
private theorem eq_of_oscillatorDuhamel {T ω lam : ℝ} (hT : 0 < T) (hLam : 0 ≤ lam)
    {κ ρ : Kernel ℝ ℝ} [IsFiniteKernel κ] [IsFiniteKernel ρ] (h₀ : κ 0 = ρ 0)
    (hκ : ∀ t > 0, κ t ≤ gaussianReal 0 t.toNNReal) (hρ : ∀ t > 0, ρ t ≤ gaussianReal 0 t.toNNReal)
    (hDκ : ∀ t > 0, ∀ M ≥ 0, κ t + oscillatorDuhamelMeasure t M κ (oscillatorDuhamelNegativeWeight ω lam M) =
      oscillatorDuhamelInitial t M + oscillatorDuhamelMeasure t M κ (oscillatorDuhamelPositiveWeight ω lam M))
    (hDρ : ∀ t > 0, ∀ M ≥ 0, ρ t + oscillatorDuhamelMeasure t M ρ (oscillatorDuhamelNegativeWeight ω lam M) =
      oscillatorDuhamelInitial t M + oscillatorDuhamelMeasure t M ρ (oscillatorDuhamelPositiveWeight ω lam M)) :
    κ T = ρ T := by
  let B := 2*(2*lam^2*Real.exp (8*T) + 2*(ω^2/2)^2*Real.exp (32*T))
  let u (t : ℝ) := oscillatorEndpointError (κ t) (ρ t)
  have hB : 0 ≤ B := by unfold B; positivity
  have hU₀ : u 0 = 0 := by
    apply le_antisymm _ (oscillatorEndpointError_nonneg _ _)
    apply csSup_le ⟨0,oscillatorEndpointErrors_zero _ _⟩
    rintro _ ⟨f,rfl⟩
    change ‖(∫ b, f.1 b ∂κ 0) - ∫ b, f.1 b ∂ρ 0‖ ≤ 0
    rw [h₀,sub_self,norm_zero]
  have hMass (μ : Measure ℝ) {t : ℝ} (h : μ ≤ gaussianReal 0 t.toNNReal) : μ.real univ ≤ 1 := by
    rw [Measure.real_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h univ)
  have hBound (t : ℝ) (ht : t ∈ Icc 0 T) : u t ≤ 2 := by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h,hU₀]; norm_num
    · exact (oscillatorEndpointError_le_mass _ _).trans (by linarith [hMass _ (hκ t h),hMass _ (hρ t h)])
  suffices h : u T = 0 from eq_of_oscillatorEndpointError_eq_zero h
  apply eq_zero_of_damped_affine_comparison hT.le hB
    (fun t _ => oscillatorEndpointError_nonneg _ _) ⟨2,hBound⟩ _ T ⟨hT.le,le_rfl⟩
  intro M hM C hC hMajor t ht
  rcases ht.1.eq_or_lt with h | ht₀
  · change u t ≤ _
    simp [← h,hU₀]
  apply csSup_le ⟨0,oscillatorEndpointErrors_zero _ _⟩
  rintro _ ⟨⟨f,hf,hfB⟩,rfl⟩
  obtain ⟨hP,hP₀,hPB⟩ := oscillatorDuhamelPositiveWeight_data (ω := ω) hM.le hLam
  obtain ⟨hN,hN₀,hNB⟩ := oscillatorDuhamelNegativeWeight_data (ω := ω) hM.le hLam
  let kp := oscillatorDuhamelPairing t M κ (oscillatorDuhamelPositiveWeight ω lam M) f
  let kn := oscillatorDuhamelPairing t M κ (oscillatorDuhamelNegativeWeight ω lam M) f
  let rp := oscillatorDuhamelPairing t M ρ (oscillatorDuhamelPositiveWeight ω lam M) f
  let rn := oscillatorDuhamelPairing t M ρ (oscillatorDuhamelNegativeWeight ω lam M) f
  have hKP : IntervalIntegrable kp volume 0 t :=
    intervalIntegrable_oscillatorDuhamelPairing ht₀.le hM.le hLam hκ hP hP₀ hPB hf hfB
  have hKN : IntervalIntegrable kn volume 0 t :=
    intervalIntegrable_oscillatorDuhamelPairing ht₀.le hM.le hLam hκ hN hN₀ hNB hf hfB
  have hRP : IntervalIntegrable rp volume 0 t :=
    intervalIntegrable_oscillatorDuhamelPairing ht₀.le hM.le hLam hρ hP hP₀ hPB hf hfB
  have hRN : IntervalIntegrable rn volume 0 t :=
    intervalIntegrable_oscillatorDuhamelPairing ht₀.le hM.le hLam hρ hN hN₀ hNB hf hfB
  have hLeft := integral_eq_of_oscillatorDuhamel hκ hLam ht₀.le hM.le (hDκ t ht₀ M hM.le) hf hfB
  have hRight := integral_eq_of_oscillatorDuhamel hρ hLam ht₀.le hM.le (hDρ t ht₀ M hM.le) hf hfB
  have hDiff : (∫ b, f b ∂κ t) - (∫ b, f b ∂ρ t) =
      ∫ s in (0 : ℝ)..t, (kp s-rp s)-(kn s-rn s) := by
    rw [intervalIntegral.integral_sub (hKP.sub hRP) (hKN.sub hRN),
      intervalIntegral.integral_sub hKP hRP, intervalIntegral.integral_sub hKN hRN, hLeft, hRight]
    change _ = ((∫ s in (0 : ℝ)..t, kp s) - (∫ s in (0 : ℝ)..t, rp s)) -
      ((∫ s in (0 : ℝ)..t, kn s) - (∫ s in (0 : ℝ)..t, rn s))
    unfold kp rp kn rn
    ring
  change ‖(∫ b, f b ∂κ t) - ∫ b, f b ∂ρ t‖ ≤ _
  rw [hDiff, ← integral_damped_affine]
  apply intervalIntegral.norm_integral_le_of_norm_le ht₀.le
  · refine ae_of_all _ fun s hs => ?_
    have hsT := hs.2.trans ht.2
    have hPdiff : ‖kp s-rp s‖ ≤ Real.exp (-M*(t-s)) * (M*u s) :=
      oscillatorDuhamelPairing_positive_sub_bound hM hLam hf hfB
    have hPmajor : ‖kp s-rp s‖ ≤ Real.exp (-M*(t-s)) * (M*(C+(B/M)*s)) :=
      hPdiff.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hMajor s ⟨hs.1.le,hsT⟩) hM.le) (Real.exp_pos _).le)
    have hNK := oscillatorDuhamelPairing_negative_bound hs.1 hsT hM hLam (hκ s hs.1) (ω := ω) (t := t) hf hfB
    have hNR := oscillatorDuhamelPairing_negative_bound hs.1 hsT hM hLam (hρ s hs.1) (ω := ω) (t := t) hf hfB
    change ‖kn s‖ ≤ _ at hNK
    change ‖rn s‖ ≤ _ at hNR
    calc
      _ ≤ ‖kp s-rp s‖ + (‖kn s‖ + ‖rn s‖) :=
        (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
      _ ≤ _ := add_le_add hPmajor (add_le_add hNK hNR)
      _ = _ := by unfold B; ring
  · have hCont : Continuous (fun s : ℝ => Real.exp (-M*(t-s)) * (M*(C+(B/M)*s)+B/M)) := by fun_prop
    exact hCont.intervalIntegrable _ _

theorem standardOscillatorLaplaceMeasure_eq_path {t ω lam : ℝ}
    (ht : 0 < t) (hω : 0 < ω) (hLam : 0 ≤ lam) :
    standardOscillatorLaplaceMeasure t ω lam = standardOscillatorPathLaplaceMeasure t ω lam := by
  letI := isFiniteKernel_standardOscillatorLaplaceKernel hω hLam
  letI := isFiniteKernel_standardOscillatorPathLaplaceKernel (ω := ω) hLam
  rw [← standardOscillatorLaplaceKernel_apply_pos ht, ← standardOscillatorPathLaplaceKernel_apply_pos ht]
  apply eq_of_oscillatorDuhamel ht hLam
  · change (if 0 < (0 : ℝ) then standardOscillatorLaplaceMeasure 0 ω lam else 0) =
      (if 0 < (0 : ℝ) then standardOscillatorPathLaplaceMeasure 0 ω lam else 0)
    simp
  · intro s hs
    rw [standardOscillatorLaplaceKernel_apply_pos hs]
    exact standardOscillatorLaplaceMeasure_le hs hω hLam
  · intro s hs
    rw [standardOscillatorPathLaplaceKernel_apply_pos hs]
    exact standardOscillatorPathLaplaceMeasure_le hs hLam
  · intro s hs m hm
    exact standardOscillatorLaplaceKernel_duhamel hω hLam hs hm
  · intro s hs m hm
    exact standardOscillatorPathLaplaceKernel_duhamel hLam hs hm

end KPZJT.Geometry
