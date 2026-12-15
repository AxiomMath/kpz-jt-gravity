import KPZJT.Proofs.GeometryCircle
import KPZJT.Proofs.Bridge
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace KPZJT.Geometry

private def endpointBridgeNormalizer (L variance S z : ℝ) : ℝ :=
  ∫ η, (pathArea L η)^(-S) ∂bridgeLaw L variance z

private theorem endpointBridgeNormalizer_pos {L : ℝ} (hL : 0 < L) (variance S z : ℝ) :
    0 < endpointBridgeNormalizer L variance S z :=
  integral_pos_of_pos_weight (bridgeLaw_integrable_area_power hL variance S z)
    (fun η => Real.rpow_pos_of_pos (area_pos hL η) _)

private theorem continuous_areaPower {L : ℝ} (hL : 0 < L) (S : ℝ) :
    Continuous (fun η : Profile => pathArea L η ^ (-S)) := by
  refine continuous_iff_continuousAt.mpr fun η => ?_
  exact (Real.continuousAt_rpow_const _ (-S) (Or.inl (area_pos hL η).ne')).comp
    (f := pathArea L) (continuous_pathArea L).continuousAt

private theorem bridgeWeight_norm_bound {L : ℝ} (hL : 0 < L) (S z : ℝ) (η : Profile) :
    (pathArea L (bridgeChart z η))^(-S) ≤
      L^(-S) * Real.exp (|S| * (2*‖η‖ + |z|)) := by
  have h := rawGapWeight_bound hL S 0 (bridgeChart z η)
  simp only [rawGapWeight, add_zero, zero_mul, Real.exp_zero, mul_one, abs_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (Real.rpow_nonneg hL.le _))
  exact mul_le_mul_of_nonneg_left (bridgeChart_norm_le z η) (abs_nonneg _)

private theorem continuous_weighted_bridgeIntegral {L : ℝ} (hL : 0 < L) (variance S : ℝ)
    (g : Profile → ℝ) (hg : Continuous g) {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ η, ‖g η‖ ≤ C) :
    Continuous (fun z => ∫ η, (pathArea L η)^(-S) * g η ∂bridgeLaw L variance z) := by
  let B := bridgeLaw L variance 0
  let F := fun z η => (pathArea L (bridgeChart z η))^(-S) * g (bridgeChart z η)
  have hF : Continuous (fun p : ℝ × Profile => F p.1 p.2) :=
    ((continuous_areaPower hL S).comp bridgeChart_joint).mul (hg.comp bridgeChart_joint)
  have hMap (z : ℝ) : (∫ η, (pathArea L η)^(-S) * g η ∂bridgeLaw L variance z) =
      ∫ η, F z η ∂B := by
    rw [← bridgeLaw_map_chart L variance z]
    exact integral_map (bridgeChart_continuous z).measurable.aemeasurable
      ((continuous_areaPower hL S).mul hg).aestronglyMeasurable
  rw [funext hMap]
  refine continuous_iff_continuousAt.mpr fun z₀ => ?_
  let C₀ := L^(-S) * C * Real.exp (|S| * (|z₀|+1))
  refine continuousAt_of_dominated (bound := fun η => C₀ * Real.exp ((2 * |S|) * ‖η‖))
    (Eventually.of_forall fun z => (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ?_ ((bridgeLaw_integrable_exp_norm L variance 0 (2 * |S|)).const_mul C₀)
    (ae_of_all _ fun η => (hF.comp (continuous_id.prodMk continuous_const)).continuousAt)
  filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with z hz
  apply ae_of_all
  intro η
  have hz' : |z| ≤ |z₀|+1 := by
    rw [Metric.mem_ball, Real.dist_eq] at hz
    calc
      |z| = |z-z₀+z₀| := by rw [sub_add_cancel]
      _ ≤ |z-z₀| + |z₀| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hW : 0 ≤ (pathArea L (bridgeChart z η))^(-S) := Real.rpow_nonneg (area_pos hL _).le _
  calc
    ‖F z η‖ = (pathArea L (bridgeChart z η))^(-S) * ‖g (bridgeChart z η)‖ := by
      change ‖(pathArea L (bridgeChart z η))^(-S) * g (bridgeChart z η)‖ = _
      rw [norm_mul, Real.norm_of_nonneg hW]
    _ ≤ (L^(-S) * Real.exp (|S| * (2*‖η‖+|z|))) * C :=
      mul_le_mul (bridgeWeight_norm_bound hL S z η) (hBound _) (norm_nonneg _) (by positivity)
    _ = (L^(-S) * C) * Real.exp (|S| * (2*‖η‖+|z|)) := by ring
    _ ≤ C₀ * Real.exp ((2 * |S|) * ‖η‖) := by
      dsimp only [C₀]
      rw [mul_assoc (L^(-S) * C), ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.rpow_nonneg hL.le _) hC)
      exact Real.exp_le_exp.mpr (by
        nlinarith [mul_le_mul_of_nonneg_left hz' (abs_nonneg S)])

private theorem continuous_endpointBridgeNormalizer {L : ℝ} (hL : 0 < L) (variance S : ℝ) :
    Continuous (endpointBridgeNormalizer L variance S) := by
  have h := continuous_weighted_bridgeIntegral hL variance S (fun _ => 1) continuous_const
    zero_le_one (fun _ => norm_one.le)
  have he : (fun z => ∫ η, pathArea L η ^ (-S) * (1 : ℝ) ∂bridgeLaw L variance z) =
      endpointBridgeNormalizer L variance S := by
    funext z
    simp [endpointBridgeNormalizer]
  rwa [he] at h

theorem endpointConditionedLaw_weakContinuous {L : ℝ} (hL : 0 < L) (variance S : ℝ)
    (f : BoundedContinuousFunction Profile ℝ) :
    Continuous (fun z => ∫ η, f η ∂endpointConditionedLaw L variance S z) := by
  have he (z : ℝ) : (∫ η, f η ∂endpointConditionedLaw L variance S z) =
      (∫ η, pathArea L η ^ (-S) * f η ∂bridgeLaw L variance z) /
        endpointBridgeNormalizer L variance S z := by
    let Z := endpointBridgeNormalizer L variance S z
    have hZ := endpointBridgeNormalizer_pos hL variance S z
    have hd : Measurable (fun η => ENNReal.ofReal (pathArea L η ^ (-S) / Z)) :=
      ((continuous_areaPower hL S).div_const Z).measurable.ennreal_ofReal
    change (∫ η, f η ∂(bridgeLaw L variance z).withDensity
      (fun η => ENNReal.ofReal (pathArea L η ^ (-S) / Z))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hd]
    · rw [← integral_div]
      apply integral_congr_ae
      exact ae_of_all _ fun η => by
        change (ENNReal.ofReal (pathArea L η ^ (-S) / Z)).toReal • f η =
          pathArea L η ^ (-S) * f η / Z
        rw [ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg (area_pos hL η).le _) hZ.le),
          smul_eq_mul, div_mul_eq_mul_div]
    · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [funext he]
  exact (continuous_weighted_bridgeIntegral hL variance S f f.continuous (norm_nonneg f)
    f.norm_coe_le_norm).div (continuous_endpointBridgeNormalizer hL variance S)
      (fun z => (endpointBridgeNormalizer_pos hL variance S z).ne')

private theorem pathEnd_bridgeChart (z : ℝ) (η : Profile) :
    pathEnd (bridgeChart z η) = z := by
  simp [pathEnd, bridgeChart]

private def normalizedBridgeDensity (L variance S : ℝ) (p : ℝ × Profile) : ℝ≥0∞ :=
  ENNReal.ofReal ((pathArea L (bridgeChart p.1 p.2))^(-S) /
    endpointBridgeNormalizer L variance S p.1)

private theorem measurable_normalizedBridgeDensity {L : ℝ} (hL : 0 < L) (variance S : ℝ) :
    Measurable (normalizedBridgeDensity L variance S) := by
  unfold normalizedBridgeDensity
  exact (((continuous_areaPower hL S).comp bridgeChart_joint).measurable.div
    ((continuous_endpointBridgeNormalizer hL variance S).measurable.comp measurable_fst)).ennreal_ofReal

private theorem endpointConditionedLaw_apply {L : ℝ} (hL : 0 < L) (variance S z : ℝ)
    {E : Set Profile} (hE : MeasurableSet E) :
    endpointConditionedLaw L variance S z E =
      ∫⁻ η in bridgeChart z ⁻¹' E, normalizedBridgeDensity L variance S (z,η) ∂bridgeLaw L variance 0 := by
  let Zd := endpointBridgeNormalizer L variance S z
  have hd : Measurable (fun η => ENNReal.ofReal ((pathArea L η)^(-S) / Zd)) :=
    ((continuous_areaPower hL S).div_const _).measurable.ennreal_ofReal
  change ((bridgeLaw L variance z).withDensity
    (fun η => ENNReal.ofReal ((pathArea L η)^(-S) / Zd))) E = _
  rw [withDensity_apply _ hE, ← bridgeLaw_map_chart L variance z,
    setLIntegral_map hE hd (bridgeChart_continuous z).measurable]
  rfl

private theorem measurable_endpointConditionedLaw_apply {L : ℝ} (hL : 0 < L) (variance S : ℝ)
    {E : Set Profile} (hE : MeasurableSet E) :
    Measurable (fun z => endpointConditionedLaw L variance S z E) := by
  let A := (fun p : ℝ × Profile => bridgeChart p.1 p.2) ⁻¹' E
  let D := normalizedBridgeDensity L variance S
  have hA : MeasurableSet A := bridgeChart_joint.measurable hE
  have he (z : ℝ) : endpointConditionedLaw L variance S z E =
      ∫⁻ η, A.indicator D (z,η) ∂bridgeLaw L variance 0 := by
    rw [endpointConditionedLaw_apply hL variance S z hE, ← lintegral_indicator
      ((bridgeChart_continuous z).measurable hE)]
    apply lintegral_congr
    intro η
    by_cases hη : bridgeChart z η ∈ E <;> simp [A, D, hη]
  rw [funext he]
  exact ((measurable_normalizedBridgeDensity hL variance S).indicator hA).lintegral_prod_right'

private def endpointTilt (L variance u v z : ℝ) : ℝ :=
  Real.exp (v*z) * endpointBridgeNormalizer L variance (u+v) z / rawZ L variance u v

private theorem measurable_endpointTilt {L : ℝ} (hL : 0 < L) (variance u v : ℝ) :
    Measurable (endpointTilt L variance u v) := by
  unfold endpointTilt
  exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (continuous_endpointBridgeNormalizer hL variance (u+v))).measurable.div_const _

private theorem endpointTilt_pos {L : ℝ} (hL : 0 < L) (variance u v z : ℝ) :
    0 < endpointTilt L variance u v z :=
  div_pos (mul_pos (Real.exp_pos _) (endpointBridgeNormalizer_pos hL variance _ z))
    (rawIntervalTransport (variance := variance) hL u v).2.1

private theorem rawGapLaw_rectangle {L : ℝ} (hL : 0 < L) (variance u v : ℝ)
    {U : Set ℝ} {E : Set Profile} (hU : MeasurableSet U) (hE : MeasurableSet E) :
    rawGapLaw L variance u v (pathEnd ⁻¹' U ∩ E) =
      ∫⁻ z in U, ENNReal.ofReal (endpointTilt L variance u v z) *
        endpointConditionedLaw L variance (u+v) z E ∂gaussianReal 0 (variance*L).toNNReal := by
  let B := bridgeLaw L variance 0
  let G := gaussianReal 0 (variance*L).toNNReal
  let C := fun p : ℝ × Profile => bridgeChart p.1 p.2
  let D := fun η => ENNReal.ofReal (rawGapWeight L u v η / rawZ L variance u v)
  let M := fun z => ENNReal.ofReal (endpointTilt L variance u v z)
  let N := normalizedBridgeDensity L variance (u+v)
  let A := Prod.fst ⁻¹' U ∩ C ⁻¹' E
  have hD : Measurable D := ((continuous_rawGapWeight hL u v).div_const _).measurable.ennreal_ofReal
  have hM : Measurable M := (measurable_endpointTilt hL variance u v).ennreal_ofReal
  have hN : Measurable N := measurable_normalizedBridgeDensity hL variance _
  have hC : Measurable C := bridgeChart_joint.measurable
  have hEnd : Measurable pathEnd := (continuous_eval_const _).measurable
  have hA : MeasurableSet A := (measurable_fst hU).inter (hC hE)
  have hFactor (z : ℝ) (η : Profile) : D (C (z,η)) = M z * N (z,η) := by
    have hZ := endpointBridgeNormalizer_pos hL variance (u+v) z
    have hRawZ := (rawIntervalTransport (variance := variance) hL u v).2.1
    have hArea : 0 ≤ (pathArea L (bridgeChart z η))^(-(u+v)) :=
      Real.rpow_nonneg (area_pos hL _).le _
    unfold D C M N endpointTilt normalizedBridgeDensity rawGapWeight
    simp only [pathEnd_bridgeChart]
    rw [← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (Real.exp_pos _).le hZ.le) hRawZ.le)]
    congr 1
    field_simp [hZ.ne']
  have hQD : rawGapLaw L variance u v = ((G.prod B).withDensity (D ∘ C)).map C := by
    change rawGapLaw L variance u v = ((G.prod B).withDensity (fun p => D (C p))).map C
    rw [map_withDensity_of_ae_eq hC hD (ae_of_all _ fun _ => rfl)]
    rw [show (G.prod B).map C = wienerLaw L variance from bridge_disintegration L variance]
    rfl
  have hPre : C ⁻¹' (pathEnd ⁻¹' U ∩ E) = A := by
    ext p
    simp only [A, mem_preimage, mem_inter_iff, C, pathEnd_bridgeChart]
  rw [hQD, Measure.map_apply hC ((hEnd hU).inter hE), hPre,
    withDensity_apply _ hA, ← lintegral_indicator hA,
    lintegral_prod _ (((hD.comp hC).indicator hA).aemeasurable), ← lintegral_indicator hU]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ U
  · rw [indicator_of_mem hz, endpointConditionedLaw_apply hL variance (u+v) z hE]
    change (∫⁻ η, A.indicator (D ∘ C) (z,η) ∂B) =
      M z * (∫⁻ η in bridgeChart z ⁻¹' E, N (z,η) ∂B)
    have hNsec : Measurable (fun η : Profile => N (z,η)) :=
      hN.comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_const_mul (M z) hNsec,
      ← lintegral_indicator ((bridgeChart_continuous z).measurable hE)]
    apply lintegral_congr
    intro η
    by_cases hη : bridgeChart z η ∈ E
    · have hm : (z,η) ∈ A := ⟨hz,hη⟩
      rw [indicator_of_mem hm, indicator_of_mem (show η ∈ bridgeChart z ⁻¹' E from hη)]
      exact hFactor z η
    · have hm : (z,η) ∉ A := fun hp => hη hp.2
      rw [indicator_of_notMem hm, indicator_of_notMem (show η ∉ bridgeChart z ⁻¹' E from hη)]
  · rw [indicator_of_notMem hz]
    have he : (fun η => A.indicator (D ∘ C) (z,η)) = 0 := by
      funext η
      exact indicator_of_notMem (fun hp : (z,η) ∈ A => hz hp.1) _
    rw [he]
    exact lintegral_zero

private theorem rawGapLaw_map_endpoint_tilt {L : ℝ} (hL : 0 < L) (variance u v : ℝ) :
    (rawGapLaw L variance u v).map pathEnd =
      (gaussianReal 0 (variance*L).toNNReal).withDensity
        (fun z => ENNReal.ofReal (endpointTilt L variance u v z)) := by
  ext U hU
  have hPath : Measurable pathEnd := (continuous_eval_const _).measurable
  rw [Measure.map_apply hPath hU, withDensity_apply _ hU]
  have hRect := rawGapLaw_rectangle hL variance u v hU
    (E := (univ : Set Profile)) MeasurableSet.univ
  have hP (z : ℝ) : endpointConditionedLaw L variance (u+v) z univ = 1 :=
    (endpointConditionedLaw_probability hL variance (u+v) z).measure_univ
  simpa only [inter_univ, hP, mul_one] using hRect

theorem rawGapLaw_endpoint_conditional {L : ℝ} (hL : 0 < L) (variance u v : ℝ) :
    IsConditionalLaw (rawGapLaw L variance u v) pathEnd id
      (fun η => endpointConditionedLaw L variance (u+v) (pathEnd η)) := by
  have hPath : Measurable pathEnd := (continuous_eval_const _).measurable
  refine ⟨hPath, measurable_id, ae_of_all _ (fun η =>
    endpointConditionedLaw_probability hL variance _ (pathEnd η)), ?_⟩
  intro E hE
  have hK := measurable_endpointConditionedLaw_apply hL variance (u+v) hE
  refine ⟨hK.comp (comap_measurable _), ?_⟩
  intro U hU
  rw [preimage_id_eq, ← setLIntegral_map hU hK hPath,
    rawGapLaw_map_endpoint_tilt hL variance u v, restrict_withDensity hU]
  rw [lintegral_withDensity_eq_lintegral_mul _
    (measurable_endpointTilt hL variance u v).ennreal_ofReal hK]
  exact rawGapLaw_rectangle hL variance u v hU hE

private def endpointDensity (L variance u v z : ℝ) : ℝ :=
  (Real.exp (-z^2/(2*circleVariance variance L) + v*z) /
    Real.sqrt (2*Real.pi*circleVariance variance L)) *
      endpointBridgeNormalizer L variance (u+v) z / rawZ L variance u v

private theorem measurable_endpointDensity {L : ℝ} (hL : 0 < L) (variance u v : ℝ) :
    Measurable (endpointDensity L variance u v) := by
  have hCont := continuous_endpointBridgeNormalizer hL variance (u+v)
  have h := hCont.measurable
  unfold endpointDensity
  fun_prop

private theorem rawGapLaw_map_endpoint_density {L variance : ℝ} (hL : 0 < L)
    (hVariance : 0 < variance) (u v : ℝ) :
    (rawGapLaw L variance u v).map pathEnd =
      volume.withDensity (fun z => ENNReal.ofReal (endpointDensity L variance u v z)) := by
  have hV := mul_pos hVariance hL
  have hNN : (variance*L).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hV).ne'
  rw [rawGapLaw_map_endpoint_tilt hL variance u v, gaussianReal_of_var_ne_zero _ hNN,
    ← withDensity_mul _ (measurable_gaussianPDF _ _)
      (measurable_endpointTilt hL variance u v).ennreal_ofReal]
  congr 1
  funext z
  change gaussianPDF 0 (variance*L).toNNReal z * ENNReal.ofReal (endpointTilt L variance u v z) = _
  rw [gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal_def, sub_zero, Real.coe_toNNReal _ hV.le, endpointDensity,
    endpointTilt, circleVariance, Real.exp_add, div_eq_mul_inv]
  ring

private theorem rawGapLaw_endpoint_fullSupport {L variance : ℝ} (hL : 0 < L)
    (hVariance : 0 < variance) (u v : ℝ) (U : Set ℝ) (hU : IsOpen U) (hNonempty : U.Nonempty) :
    0 < ((rawGapLaw L variance u v).map pathEnd) U := by
  rw [rawGapLaw_map_endpoint_density hL hVariance, withDensity_apply _ hU.measurableSet,
    setLIntegral_pos_iff (measurable_endpointDensity hL variance u v).ennreal_ofReal]
  have hp (z : ℝ) : 0 < endpointDensity L variance u v z := by
    have hVar : 0 < circleVariance variance L := mul_pos hVariance hL
    have hNorm := endpointBridgeNormalizer_pos hL variance (u+v) z
    have hRawZ := (rawIntervalTransport (variance := variance) hL u v).2.1
    unfold endpointDensity
    positivity
  have hSupport : Function.support (fun z => ENNReal.ofReal (endpointDensity L variance u v z)) =
      univ := by
    ext z
    simp [Function.mem_support, (ENNReal.ofReal_pos.mpr (hp z)).ne']
  rw [hSupport, univ_inter]
  exact hU.measure_pos volume hNonempty

theorem canonicalEndpointConditioning {L variance : ℝ} (hL : 0 < L)
    (hVariance : 0 < variance) (u v : ℝ) :
    CanonicalEndpointConditioning L variance u v :=
  ⟨rawGapLaw_endpoint_conditional hL variance u v,
    fun z => ⟨endpointConditionedLaw_probability hL variance _ z,
      endpointConditionedLaw_endpoints L variance _ z⟩,
    endpointConditionedLaw_weakContinuous hL variance _,
    rawGapLaw_map_endpoint_density hL hVariance u v,
    rawGapLaw_endpoint_fullSupport hL hVariance u v,
    bridgeZ_positive hL variance _,
    bridgeLaw_integrable_area_power hL variance _ 0,
    conditionedGapBridge_untilt hL variance u v⟩

end KPZJT.Geometry
