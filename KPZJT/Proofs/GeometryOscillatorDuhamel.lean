import KPZJT.Proofs.GeometryOscillatorUniqueness
import KPZJT.Proofs.GeometryGluing

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace KPZJT.Geometry

/-- The potential accumulated up to physical time `s` along a path on `[0,T]`. -/
def oscillatorCumulativePotential (T ω lam : ℝ) (η : Profile) (s : ℝ) : ℝ :=
  T * ∫ u in (0 : ℝ)..s/T, oscillatorLaplacePotential ω lam (η (clampUnit u))

private theorem continuous_laplacePotential (ω lam : ℝ) :
    Continuous (oscillatorLaplacePotential ω lam) := by
  unfold oscillatorLaplacePotential
  fun_prop

private theorem continuous_oscillatorCumulativePotential (T ω lam : ℝ) :
    Continuous (fun p : ℝ × Profile => oscillatorCumulativePotential T ω lam p.2 p.1) := by
  have hClamp : Continuous clampUnit := continuous_projIcc
  have hEval : Continuous (fun p : Profile × ℝ => p.1 (clampUnit p.2)) :=
    continuous_eval.comp (continuous_fst.prodMk (hClamp.comp continuous_snd))
  have h := intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume)
    (f := fun η : Profile => fun u : ℝ => oscillatorLaplacePotential ω lam (η (clampUnit u)))
    (a₀ := 0) ((continuous_laplacePotential ω lam).comp hEval)
  exact (h.comp (continuous_snd.prodMk (continuous_fst.div_const T))).const_mul T

private theorem hasDerivAt_oscillatorCumulativePotential {T : ℝ} (hT : 0 < T)
    (ω lam : ℝ) (η : Profile) (s : ℝ) :
    HasDerivAt (oscillatorCumulativePotential T ω lam η)
      (oscillatorLaplacePotential ω lam (η (clampUnit (s/T)))) s := by
  let F := fun u : ℝ => oscillatorLaplacePotential ω lam (η (clampUnit u))
  have hF : Continuous F := (continuous_laplacePotential ω lam).comp (η.continuous.comp continuous_projIcc)
  have hPrim := intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 (s/T))
    hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  have h := (hPrim.comp s ((hasDerivAt_id s).div_const T)).const_mul T
  apply h.congr_deriv
  field_simp [hT.ne']
  rfl

theorem oscillatorCumulativePotential_nonneg {T s ω lam : ℝ} (hT : 0 < T)
    (hs : 0 ≤ s) (hLam : 0 ≤ lam) (η : Profile) : 0 ≤ oscillatorCumulativePotential T ω lam η s := by
  apply mul_nonneg hT.le (intervalIntegral.integral_nonneg (div_nonneg hs hT.le) ?_)
  intro u _
  unfold oscillatorLaplacePotential
  positivity

private theorem oscillatorCumulativePotential_eq_state {T s ω lam : ℝ} (hT : 0 < T)
    (hs : 0 ≤ s) (hsT : s ≤ T) (η : Profile) :
    oscillatorCumulativePotential T ω lam η s =
      lam * (cuttingState T s ((2 : ℝ) • η)).2.1 +
        ω^2/2 * (cuttingState T s ((2 : ℝ) • η)).2.2 := by
  have hClamp : (clampUnit (s/T) : ℝ) = s/T :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
      ⟨div_nonneg hs hT.le, (div_le_one hT).mpr hsT⟩)
  have hEval : Continuous (fun u : ℝ => η (clampUnit u)) := η.continuous.comp continuous_projIcc
  change T * (∫ u in (0 : ℝ)..s/T,
      lam * Real.exp (2 * η (clampUnit u)) + ω^2/2 * Real.exp (4 * η (clampUnit u))) =
    lam * (T * (∫ u in (0 : ℝ)..(clampUnit (s/T) : ℝ),
      Real.exp (2 * η (clampUnit u)))) +
      ω^2/2 * (T * (∫ u in (0 : ℝ)..(clampUnit (s/T) : ℝ),
        Real.exp (2 * (2 * η (clampUnit u)))))
  have h₂ : Continuous (fun u : ℝ => Real.exp (2 * η (clampUnit u))) :=
    Real.continuous_exp.comp (hEval.const_mul 2)
  have h₄ : Continuous (fun u : ℝ => Real.exp (4 * η (clampUnit u))) :=
    Real.continuous_exp.comp (hEval.const_mul 4)
  rw [hClamp, intervalIntegral.integral_add ((h₂.const_mul _).intervalIntegrable _ _)
    ((h₄.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  simp only [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num]
  ring

theorem oscillatorCumulativePotential_terminal {T : ℝ} (hT : 0 < T) (ω lam : ℝ) (η : Profile) :
    oscillatorCumulativePotential T ω lam η T =
      lam * pathArea T ((2 : ℝ) • η) + ω^2/2 * quadraticArea T ((2 : ℝ) • η) := by
  rw [oscillatorCumulativePotential_eq_state hT hT.le le_rfl, cuttingState_terminal hT]

private theorem oscillatorCumulativePotential_prefix {T s : ℝ} (hs : 0 < s) (hsT : s ≤ T)
    (ω lam : ℝ) (η : Profile) :
    oscillatorCumulativePotential T ω lam η s =
      oscillatorCumulativePotential s ω lam (segment T 0 s η) s := by
  have hComm : segment T 0 s ((2 : ℝ) • η) = (2 : ℝ) • segment T 0 s η := by
    ext u
    rfl
  rw [oscillatorCumulativePotential_eq_state (hs.trans_le hsT) hs.le hsT,
    cuttingState_prefix hs hsT, hComm, ← oscillatorCumulativePotential_eq_state hs hs.le le_rfl]

private def oscillatorDampedWeight (T ω lam M : ℝ) (η : Profile) (s : ℝ) : ℝ :=
  Real.exp (-M*(T-s) - oscillatorCumulativePotential T ω lam η s)

private theorem oscillatorDampedWeight_hasDerivAt {T : ℝ} (hT : 0 < T) (ω lam M : ℝ)
    (η : Profile) (s : ℝ) : HasDerivAt (oscillatorDampedWeight T ω lam M η)
      (oscillatorDampedWeight T ω lam M η s *
        (M - oscillatorLaplacePotential ω lam (η (clampUnit (s/T))))) s := by
  have hM := ((hasDerivAt_const s T).sub (hasDerivAt_id s)).const_mul (-M)
  have hC := hasDerivAt_oscillatorCumulativePotential hT ω lam η s
  have h := (Real.hasDerivAt_exp _).comp s (hM.sub hC)
  apply h.congr_deriv
  change Real.exp (-M*(T-s) - oscillatorCumulativePotential T ω lam η s) *
    (-M*(0-1) - oscillatorLaplacePotential ω lam (η (clampUnit (s/T)))) = _
  norm_num [oscillatorDampedWeight]

private theorem oscillatorDampedWeight_integral {T : ℝ} (hT : 0 < T) (ω lam M : ℝ)
    (η : Profile) :
    (∫ s in (0 : ℝ)..T, oscillatorDampedWeight T ω lam M η s *
        (M - oscillatorLaplacePotential ω lam (η (clampUnit (s/T))))) =
      Real.exp (-oscillatorCumulativePotential T ω lam η T) - Real.exp (-M*T) := by
  have hC := (continuous_oscillatorCumulativePotential T ω lam).comp
    (continuous_id.prodMk (continuous_const (y := η)))
  have hClamp : Continuous clampUnit := continuous_projIcc
  have hV := (continuous_laplacePotential ω lam).comp
    (η.continuous.comp (hClamp.comp (continuous_id.div_const T)))
  have hInt : Continuous (fun s => oscillatorDampedWeight T ω lam M η s *
      (M - oscillatorLaplacePotential ω lam (η (clampUnit (s/T))))) := by
    unfold oscillatorDampedWeight
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => oscillatorDampedWeight_hasDerivAt hT ω lam M η s) (hInt.intervalIntegrable _ _)]
  simp [oscillatorDampedWeight, oscillatorCumulativePotential]

/-- Convolution of a real test with the centered Gaussian of variance `t`. -/
def oscillatorHeatAverage (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, f (x+y) ∂gaussianReal 0 t.toNNReal

private def oscillatorDuhamelIntegrand (T ω lam M : ℝ) (f : ℝ → ℝ) (s : ℝ) (η : Profile) : ℝ :=
  oscillatorDampedWeight T ω lam M η s *
    (M - oscillatorLaplacePotential ω lam (η (clampUnit (s/T)))) * f (pathEnd η)

private def oscillatorPotentialBound (ω lam M : ℝ) (η : Profile) : ℝ :=
  M + lam * Real.exp (2*‖η‖) + ω^2/2 * Real.exp (4*‖η‖)

private theorem integrable_oscillatorPotentialBound (T ω lam M : ℝ) :
    Integrable (oscillatorPotentialBound ω lam M) (wienerLaw T 1) :=
  ((integrable_const _).add ((wiener_exp_norm T 1 2).const_mul _)).add
    ((wiener_exp_norm T 1 4).const_mul _)

private theorem oscillatorPotential_sub_norm_le {ω lam M : ℝ} (hLam : 0 ≤ lam) (hM : 0 ≤ M)
    (η : Profile) (u : unitInterval) :
    ‖M - oscillatorLaplacePotential ω lam (η u)‖ ≤ oscillatorPotentialBound ω lam M η := by
  have hη : η u ≤ ‖η‖ := (le_abs_self _).trans (η.norm_coe_le_norm u)
  have hV : 0 ≤ oscillatorLaplacePotential ω lam (η u) := by unfold oscillatorLaplacePotential; positivity
  refine (norm_sub_le _ _).trans ?_
  rw [Real.norm_of_nonneg hM, Real.norm_of_nonneg hV]
  unfold oscillatorLaplacePotential oscillatorPotentialBound
  have h₂ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hη (by norm_num : (0 : ℝ) ≤ 2))) hLam
  have h₄ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hη (by norm_num : (0 : ℝ) ≤ 4)))
    (show 0 ≤ ω^2/2 by positivity)
  linarith

private theorem oscillatorDampedWeight_norm_le_one {T s ω lam M : ℝ} (hT : 0 < T) (hs : 0 ≤ s)
    (hsT : s ≤ T) (hLam : 0 ≤ lam) (hM : 0 ≤ M) (η : Profile) :
    ‖oscillatorDampedWeight T ω lam M η s‖ ≤ 1 := by
  rw [oscillatorDampedWeight, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (sub_nonpos.mpr
    ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hM) (sub_nonneg.mpr hsT)).trans
      (oscillatorCumulativePotential_nonneg hT hs hLam η)))

private theorem oscillatorDuhamelIntegrand_integrable {T ω lam M B : ℝ} (hT : 0 < T)
    (hLam : 0 ≤ lam) (hM : 0 ≤ M) {f : ℝ → ℝ} (hf : Measurable f) (hB : ∀ x, ‖f x‖ ≤ B) :
    Integrable (Function.uncurry (oscillatorDuhamelIntegrand T ω lam M f))
      ((volume.restrict (Ioc 0 T)).prod (wienerLaw T 1)) := by
  have hC := continuous_oscillatorCumulativePotential T ω lam
  have hClamp : Continuous clampUnit := continuous_projIcc
  have hPoint : Continuous (fun p : ℝ × Profile => p.2 (clampUnit (p.1/T))) :=
    continuous_eval.comp (continuous_snd.prodMk (hClamp.comp (continuous_fst.div_const T)))
  have hV := (continuous_laplacePotential ω lam).comp hPoint
  have hW : Continuous (fun p : ℝ × Profile => oscillatorDampedWeight T ω lam M p.2 p.1) := by
    unfold oscillatorDampedWeight
    fun_prop
  have hF : Measurable (Function.uncurry (oscillatorDuhamelIntegrand T ω lam M f)) :=
    (hW.measurable.mul (measurable_const.sub hV.measurable)).mul
      (hf.comp ((continuous_eval_const 1).comp continuous_snd).measurable)
  have hDom := ((integrable_oscillatorPotentialBound T ω lam M).mul_const B).comp_snd
    ((volume : Measure ℝ).restrict (Ioc 0 T))
  refine hDom.mono' hF.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with p hp
  have hs : p.1 ∈ Ioc 0 T := hp
  change ‖oscillatorDampedWeight T ω lam M p.2 p.1 * _ * _‖ ≤ oscillatorPotentialBound ω lam M p.2 * B
  rw [norm_mul, norm_mul]
  refine mul_le_mul ?_ (hB _) (norm_nonneg _) ?_
  · exact (mul_le_of_le_one_left (norm_nonneg _)
      (oscillatorDampedWeight_norm_le_one hT hs.1.le hs.2 hLam hM _)).trans
      (oscillatorPotential_sub_norm_le hLam hM _ _)
  · exact (norm_nonneg _).trans (oscillatorPotential_sub_norm_le hLam hM p.2 (clampUnit (p.1/T)))

private theorem oscillatorDuhamelIntegrand_split {T s ω lam M B : ℝ} (hs : 0 < s) (hsT : s < T)
    (hLam : 0 ≤ lam) (hM : 0 ≤ M) {f : ℝ → ℝ} (hf : Measurable f) (hB : ∀ x, ‖f x‖ ≤ B) :
    (∫ η, oscillatorDuhamelIntegrand T ω lam M f s η ∂wienerLaw T 1) =
      Real.exp (-M*(T-s)) * ∫ ξ,
        Real.exp (-oscillatorCumulativePotential s ω lam ξ s) *
          (M - oscillatorLaplacePotential ω lam (pathEnd ξ)) *
          oscillatorHeatAverage (T-s) f (pathEnd ξ) ∂wienerLaw s 1 := by
  let A : Profile → ℝ := fun ξ => Real.exp (-oscillatorCumulativePotential s ω lam ξ s) *
    (M - oscillatorLaplacePotential ω lam (pathEnd ξ))
  let K : Profile × Profile → ℝ := fun p => A p.1 * f (pathEnd p.1 + pathEnd p.2)
  have hC := (continuous_oscillatorCumulativePotential s ω lam).comp
    ((continuous_const (y := s)).prodMk continuous_id)
  have hEnd : Continuous pathEnd := continuous_eval_const _
  have hV := (continuous_laplacePotential ω lam).comp hEnd
  have hA : Continuous A := by unfold A; fun_prop
  have hK : Measurable K := (hA.measurable.comp measurable_fst).mul
    (hf.comp ((hEnd.comp continuous_fst).add (hEnd.comp continuous_snd)).measurable)
  have hInt : Integrable K ((wienerLaw s 1).prod (wienerLaw (T-s) 1)) := by
    refine (((integrable_oscillatorPotentialBound s ω lam M).mul_const B).comp_fst _).mono'
      hK.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    have hExp : Real.exp (-oscillatorCumulativePotential s ω lam p.1 s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (oscillatorCumulativePotential_nonneg hs hs.le hLam _))
    change ‖A p.1 * f (pathEnd p.1 + pathEnd p.2)‖ ≤ oscillatorPotentialBound ω lam M p.1 * B
    rw [norm_mul]
    have hBound : ‖A p.1‖ ≤ oscillatorPotentialBound ω lam M p.1 := by
      unfold A
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hExp).trans
        (oscillatorPotential_sub_norm_le hLam hM p.1 1)
    exact mul_le_mul hBound (hB _) (norm_nonneg _) ((norm_nonneg _).trans hBound)
  have hPoint (η : Profile) : oscillatorDuhamelIntegrand T ω lam M f s η =
      Real.exp (-M*(T-s)) * K (cuttingPieces T s η) := by
    have he : pathEnd (cuttingPieces T s η).1 = η (clampUnit (s/T)) := by
      simp [cuttingPieces, segment, pathEnd]
    have hPrefix : oscillatorCumulativePotential T ω lam η s =
        oscillatorCumulativePotential s ω lam (cuttingPieces T s η).1 s :=
      oscillatorCumulativePotential_prefix hs hsT.le ω lam η
    unfold oscillatorDuhamelIntegrand oscillatorDampedWeight K A
    rw [hPrefix, sub_eq_add_neg, Real.exp_add, ← cuttingPieces_pathEnd (hs.trans hsT), he]
    ring
  simp only [hPoint, integral_const_mul]
  rw [← integral_map (continuous_cuttingPieces T s).measurable.aemeasurable hK.aestronglyMeasurable,
    wienerLaw_map_cuttingPieces hs hsT (by norm_num), integral_prod _ hInt]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun ξ => by
    change (∫ ζ, A ξ * f (pathEnd ξ + pathEnd ζ) ∂wienerLaw (T-s) 1) =
      A ξ * oscillatorHeatAverage (T-s) f (pathEnd ξ)
    have hfShift : Measurable (fun b : ℝ => f (pathEnd ξ + b)) :=
      hf.comp (measurable_const.add measurable_id)
    rw [integral_const_mul, oscillatorHeatAverage, ← integral_map hEnd.measurable.aemeasurable
      hfShift.aestronglyMeasurable, endpoint_wiener_law, one_mul]

/-- Duhamel's equation for the Laplace transform of the oscillator-weighted Brownian area. -/
theorem standardOscillatorPath_damped_duhamel {T ω lam M B : ℝ} (hT : 0 < T)
    (hLam : 0 ≤ lam) (hM : 0 ≤ M) {f : ℝ → ℝ} (hf : Measurable f) (hB : ∀ x, ‖f x‖ ≤ B) :
    (∫ η, Real.exp (-oscillatorCumulativePotential T ω lam η T) * f (pathEnd η) ∂wienerLaw T 1) =
      Real.exp (-M*T) * oscillatorHeatAverage T f 0 +
        ∫ s in (0 : ℝ)..T, Real.exp (-M*(T-s)) * ∫ ξ,
          Real.exp (-oscillatorCumulativePotential s ω lam ξ s) *
            (M - oscillatorLaplacePotential ω lam (pathEnd ξ)) *
            oscillatorHeatAverage (T-s) f (pathEnd ξ) ∂wienerLaw s 1 := by
  let P := wienerLaw T 1
  let K := oscillatorDuhamelIntegrand T ω lam M f
  have hInt : Integrable (Function.uncurry K) ((volume.restrict (uIoc 0 T)).prod P) := by
    simpa only [K, P, uIoc_of_le hT.le] using oscillatorDuhamelIntegrand_integrable hT hLam hM hf hB
  have hPt (η : Profile) : Real.exp (-oscillatorCumulativePotential T ω lam η T) * f (pathEnd η) =
      Real.exp (-M*T) * f (pathEnd η) + ∫ s in (0 : ℝ)..T, K s η := by
    simp_rw [K, oscillatorDuhamelIntegrand, intervalIntegral.integral_mul_const,
      oscillatorDampedWeight_integral hT]
    ring
  have hF : Integrable (fun η => f (pathEnd η)) P :=
    Integrable.of_bound ((hf.comp (continuous_eval_const 1).measurable).aestronglyMeasurable) B
      (ae_of_all _ fun _ => hB _)
  have hKI : Integrable (fun η => ∫ s in (0 : ℝ)..T, K s η) P := by
    simpa only [intervalIntegral.integral_of_le hT.le, uIoc_of_le hT.le, Function.uncurry_apply_pair] using
      hInt.integral_prod_right
  have hHeat : (∫ η, f (pathEnd η) ∂P) = oscillatorHeatAverage T f 0 := by
    rw [oscillatorHeatAverage]
    simp only [zero_add]
    have hEnd : Continuous pathEnd := continuous_eval_const _
    rw [← integral_map hEnd.measurable.aemeasurable hf.aestronglyMeasurable]
    change (∫ y, f y ∂(wienerLaw T 1).map pathEnd) = _
    rw [endpoint_wiener_law, one_mul]
  simp_rw [hPt]
  rw [integral_add (hF.const_mul _) hKI, integral_const_mul, hHeat,
    ← intervalIntegral_integral_swap hInt]
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le hT.le
  intro s hs
  exact oscillatorDuhamelIntegrand_split hs.1 hs.2 hLam hM hf hB

end KPZJT.Geometry
