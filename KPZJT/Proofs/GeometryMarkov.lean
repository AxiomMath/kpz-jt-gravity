import KPZJT.Proofs.GeometryCutting
import KPZJT.Proofs.GeometryConditional
import KPZJT.Proofs.GeometryGenerator

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace KPZJT.Geometry

theorem map_fst_withDensity_prod {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν] {d : A × B → ℝ≥0∞}
    (hd : Measurable d) :
    ((μ.prod ν).withDensity d).map Prod.fst =
      μ.withDensity (fun a => ∫⁻ b, d (a,b) ∂ν) := by
  ext U hU
  rw [Measure.map_apply measurable_fst hU, withDensity_apply _ (measurable_fst hU),
    ← lintegral_indicator (measurable_fst hU), lintegral_prod _
      ((hd.indicator (measurable_fst hU)).aemeasurable),
    withDensity_apply _ hU, ← lintegral_indicator hU]
  apply lintegral_congr
  intro a
  by_cases ha : a ∈ U
  · rw [indicator_of_mem ha]
    apply lintegral_congr
    intro b
    exact indicator_of_mem (show (a,b) ∈ Prod.fst ⁻¹' U from ha) _
  · rw [indicator_of_notMem ha]
    have hZ : (fun b => (Prod.fst ⁻¹' U).indicator d (a,b)) = 0 := by
      funext b
      exact indicator_of_notMem (show (a,b) ∉ Prod.fst ⁻¹' U from ha) _
    rw [hZ]
    exact lintegral_zero

private theorem cuttingH_terminal (L variance u v : ℝ) (p : AugmentedState) :
    cuttingH L variance u v L p = ENNReal.ofReal (cuttingTerminalWeight variance u v p) := by
  rw [cuttingH, sub_self, cuttingLaw_zero, lintegral_dirac]
  rw [cuttingProduct_zero_right]

private theorem suppressiveGapLaw_map_prefix {L t variance : ℝ} (ht : 0 < t)
    (htL : t ≤ L) (hvar : 0 < variance) (u v : ℝ) :
    (suppressiveGapLaw L variance u v).map (segment L 0 t) =
      (wienerLaw t variance).withDensity (fun η => cuttingH L variance u v t (cuttingState t t η) /
        ENNReal.ofReal (suppressiveZ L variance u v)) := by
  have hL := ht.trans_le htL
  have hZ := (suppressiveIntervalTransport hL hvar u v).2.1
  rcases htL.eq_or_lt with rfl | htL
  · rw [show segment t 0 t = id from funext (segment_full ht), Measure.map_id,
      suppressiveGapLaw_terminal_tilt ht]
    congr 1
    funext η
    rw [cuttingH_terminal, ENNReal.ofReal_div_of_pos hZ]
  let D := L-t
  let P := wienerLaw t variance
  let R := wienerLaw D variance
  let W : AugmentedState → ℝ≥0∞ := fun q => ENNReal.ofReal (cuttingTerminalWeight variance u v q)
  let Z := ENNReal.ofReal (suppressiveZ L variance u v)
  let w : Profile × Profile → ℝ≥0∞ := fun p =>
    W (cuttingProduct (cuttingState t t p.1) (cuttingState D D p.2)) / Z
  have hS := continuous_cuttingState_terminal ht
  have hT := continuous_cuttingState_terminal (sub_pos.mpr htL)
  have hW : Measurable W := (measurable_cuttingTerminalWeight variance u v).ennreal_ofReal
  have hw : Measurable w :=
    (hW.comp (continuous_cuttingProduct.comp
      ((hS.comp continuous_fst).prodMk (hT.comp continuous_snd))).measurable).div_const _
  have hCut : Measurable (cuttingPieces L t) := (continuous_cuttingPieces L t).measurable
  have he : (suppressiveGapLaw L variance u v).map (cuttingPieces L t) = (P.prod R).withDensity w := by
    rw [suppressiveGapLaw_map_cuttingPieces ht htL hvar.le u v]
    congr 1
    funext p
    change ENNReal.ofReal (_ / suppressiveZ L variance u v) = ENNReal.ofReal _ /
      ENNReal.ofReal (suppressiveZ L variance u v)
    exact ENNReal.ofReal_div_of_pos hZ
  change (suppressiveGapLaw L variance u v).map (Prod.fst ∘ cuttingPieces L t) = _
  rw [← Measure.map_map measurable_fst hCut, he, map_fst_withDensity_prod P R hw]
  congr 1
  funext η
  have hWη : Measurable (fun q => W (cuttingProduct (cuttingState t t η) q)) :=
    hW.comp (continuous_cuttingProduct.comp (continuous_const.prodMk continuous_id)).measurable
  have hWη' : Measurable (fun β => W (cuttingProduct (cuttingState t t η) (cuttingState D D β))) :=
    hWη.comp hT.measurable
  change (∫⁻ β, W (cuttingProduct (cuttingState t t η) (cuttingState D D β)) / Z ∂R) =
    cuttingH L variance u v t (cuttingState t t η) / Z
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const _ hWη', cuttingH, cuttingLaw, lintegral_map hWη hT.measurable]

private def cutoffImage (s : ℝ) (p : Profile × AugmentedState) : AugmentedState :=
  cuttingProduct (cuttingState s s p.1) p.2

private theorem continuous_cuttingState_terminal_nonneg {s : ℝ} (hs : 0 ≤ s) :
    Continuous (cuttingState s s) := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [show cuttingState 0 0 = fun η : Profile => (η 0,0,0) from
      funext (cuttingState_at_zero 0)]
    exact (continuous_eval_const _).prodMk continuous_const
  · exact continuous_cuttingState_terminal hs

private theorem continuous_cutoffImage {s : ℝ} (hs : 0 ≤ s) :
    Continuous (cutoffImage s) :=
  continuous_cuttingProduct.comp (((continuous_cuttingState_terminal_nonneg hs).comp
    continuous_fst).prodMk continuous_snd)

private theorem prefix_joint_wiener {s t variance : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (hvar : 0 ≤ variance) :
    (wienerLaw t variance).map (fun η => (segment t 0 s η, cuttingState t t η)) =
      ((wienerLaw s variance).prod (cuttingLaw variance (t-s))).map
        (fun p => (p.1, cutoffImage s p)) := by
  have ht := hs.trans_lt hst
  rcases hs.eq_or_lt with rfl | hs
  · have hZero : wienerLaw 0 variance = Measure.dirac (0 : Profile) := by
      rw [wienerLaw, mul_zero, Real.toNNReal_zero, coe_wienerMeasure_zero]
    rw [hZero, Measure.dirac_prod, sub_zero]
    have hMk : Measurable (Prod.mk (0 : Profile) : AugmentedState → Profile × AugmentedState) :=
      measurable_const.prodMk measurable_id
    have hF : Measurable (fun p : Profile × AugmentedState => (p.1,cutoffImage 0 p)) :=
      measurable_fst.prodMk (continuous_cutoffImage (s := 0) le_rfl).measurable
    rw [Measure.map_map hF hMk, cuttingLaw, Measure.map_map (hF.comp hMk)
      (continuous_cuttingState_terminal ht).measurable]
    apply Measure.map_congr
    filter_upwards [ae_eval_zero_wienerMeasure (variance*t).toNNReal] with η hη
    rw [segment_zero, hη]
    change ((0 : Profile), cuttingState t t η) =
      (0, cuttingProduct (cuttingState 0 0 0) (cuttingState t t η))
    rw [cuttingState_at_zero, ContinuousMap.zero_apply, cuttingProduct_zero_left]
  · let D := t-s
    let F := fun p : Profile × Profile => (p.1,
      cuttingProduct (cuttingState s s p.1) (cuttingState D D p.2))
    let G := fun p : Profile × AugmentedState => (p.1, cutoffImage s p)
    have hF : Measurable F := (continuous_fst.prodMk
      (continuous_cuttingProduct.comp (((continuous_cuttingState_terminal hs).comp continuous_fst).prodMk
        ((continuous_cuttingState_terminal (sub_pos.mpr hst)).comp continuous_snd)))).measurable
    have hG : Measurable G := measurable_fst.prodMk (continuous_cutoffImage (s := s) hs.le).measurable
    calc
      _ = (wienerLaw t variance).map (F ∘ cuttingPieces t s) := by
        apply Measure.map_congr
        exact ae_of_all _ fun η => Prod.ext rfl (cuttingPieces_state hs hst η)
      _ = ((wienerLaw t variance).map (cuttingPieces t s)).map F :=
        (Measure.map_map hF (continuous_cuttingPieces t s).measurable).symm
      _ = ((wienerLaw s variance).prod (wienerLaw D variance)).map F := by
        rw [wienerLaw_map_cuttingPieces hs hst hvar]
      _ = _ := by
        unfold cuttingLaw
        have hMap := (continuous_cuttingState_terminal (sub_pos.mpr hst)).measurable
        rw [← Measure.map_id (μ := wienerLaw s variance), Measure.map_prod_map _ _ measurable_id hMap,
          Measure.map_map hG (measurable_id.prodMap hMap), Measure.map_id]
        rfl

private theorem prefix_joint_map {L s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (htL : t ≤ L) (μ : Measure Profile) :
    μ.map (fun η => (segment L 0 s η, cuttingState L t η)) =
      (μ.map (segment L 0 t)).map (fun η => (segment t 0 s η, cuttingState t t η)) := by
  have ht := hs.trans_lt hst
  have hMap := ((continuous_segment t 0 s).prodMk (continuous_cuttingState_terminal ht)).measurable
  rw [Measure.map_map hMap (continuous_segment L 0 t).measurable]
  apply Measure.map_congr
  exact ae_of_all _ fun η => Prod.ext (segment_prefix_comp ht hs hst.le η).symm
    (cuttingState_prefix ht htL η)

private theorem cutoffState_prefix {L s : ℝ} (hs : 0 ≤ s) (hsL : s ≤ L) (η : Profile) :
    cuttingState s s (segment L 0 s η) = cuttingState L s η := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [cuttingState_at_zero, cuttingState_at_zero, segment_zero]
    rfl
  · exact (cuttingState_prefix hs hsL η).symm

theorem wienerLaw_cutting_conditional {L s t variance : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (htL : t ≤ L) (hvar : 0 ≤ variance) :
    IsConditionalLaw (wienerLaw L variance) (segment L 0 s) (cuttingState L t)
      (fun η => cuttingTransition variance (t-s) (cuttingState L s η)) := by
  have ht := hs.trans_lt hst
  have hL := ht.trans_le htL
  let μ := wienerLaw s variance
  let ν := cuttingLaw variance (t-s)
  let image := cutoffImage s
  let w : AugmentedState → ℝ≥0∞ := fun _ => 1
  have hImage : Measurable image := (continuous_cutoffImage hs).measurable
  have hTarget : Measurable (cuttingState L t) := by
    rw [show cuttingState L t = (cuttingState t t ∘ segment L 0 t) from
      funext (fun η => cuttingState_prefix ht htL η)]
    exact (continuous_cuttingState_terminal ht).measurable.comp (continuous_segment L 0 t).measurable
  have hLaw : (wienerLaw L variance).map (fun η => (segment L 0 s η, cuttingState L t η)) =
      ((μ.prod ν).withDensity (fun p => w (image p) / 1)).map (fun p => (p.1, image p)) := by
    rw [prefix_joint_map hs hst htL, wienerLaw_map_prefix hL ht.le htL hvar]
    change _ = ((μ.prod ν).withDensity (fun _ => (1 : ℝ≥0∞) / 1)).map _
    rw [one_div_one, show (fun _ : Profile × AugmentedState => (1 : ℝ≥0∞)) = 1 from rfl,
      withDensity_one]
    exact prefix_joint_wiener hs hst hvar
  have hm (a : Profile) : productNormalizer ν image w a = 1 := by
    change (∫⁻ _ : AugmentedState, (1 : ℝ≥0∞) ∂ν) = 1
    rw [lintegral_const, measure_univ, one_mul]
  have hNorm : ∀ᵐ a ∂μ, productNormalizer ν image w a ≠ 0 ∧ productNormalizer ν image w a ≠ ∞ := by
    exact ae_of_all _ fun a => by rw [hm]; exact ⟨one_ne_zero, ENNReal.one_ne_top⟩
  have h := conditionalLaw_of_weightedProduct (continuous_segment L 0 s).measurable hTarget
    hImage measurable_const 1 hNorm hLaw
  have he (η : Profile) : weightedProductKernel ν image w (segment L 0 s η) =
      cuttingTransition variance (t-s) (cuttingState L s η) := by
    unfold weightedProductKernel
    rw [hm]
    change (ν.map (fun q => cuttingProduct (cuttingState s s (segment L 0 s η)) q)).withDensity
      (fun _ => (1 : ℝ≥0∞) / 1) = _
    rw [one_div_one, show (fun _ : AugmentedState => (1 : ℝ≥0∞)) = 1 from rfl,
      withDensity_one, cutoffState_prefix hs (hst.le.trans htL)]
    rfl
  change IsConditionalLaw (wienerLaw L variance) (segment L 0 s) (cuttingState L t)
    (fun η => weightedProductKernel ν image w (segment L 0 s η)) at h
  rwa [funext he] at h

set_option maxHeartbeats 1400000 in
theorem suppressiveGapLaw_cutting_conditional {L s t variance : ℝ} (hs : 0 ≤ s)
    (hst : s < t) (htL : t ≤ L) (hvar : 0 < variance) (u v : ℝ) :
    IsConditionalLaw (suppressiveGapLaw L variance u v) (segment L 0 s) (cuttingState L t)
      (fun η => cuttingTiltedTransition L variance u v s t (cuttingState L s η)) := by
  have ht := hs.trans_lt hst
  have hsL := hst.trans_le htL
  let μ := wienerLaw s variance
  let ν := cuttingLaw variance (t-s)
  let Q := suppressiveGapLaw L variance u v
  let image := cutoffImage s
  let w := cuttingH L variance u v t
  let Z := ENNReal.ofReal (suppressiveZ L variance u v)
  let F := fun η => (segment t 0 s η, cuttingState t t η)
  let G := fun p : Profile × AugmentedState => (p.1,image p)
  let d := fun p : Profile × AugmentedState => w p.2 / Z
  have hImage : Measurable image := (continuous_cutoffImage hs).measurable
  have hW : Measurable w := measurable_cuttingH L variance u v t
  have hF : Measurable F := (continuous_segment t 0 s).measurable.prodMk
    (continuous_cuttingState_terminal ht).measurable
  have hG : Measurable G := measurable_fst.prodMk hImage
  have hd : Measurable d := (hW.comp measurable_snd).div_const _
  have hTarget : Measurable (cuttingState L t) := by
    rw [show cuttingState L t = (cuttingState t t ∘ segment L 0 t) from
      funext (fun η => cuttingState_prefix ht htL η)]
    exact (continuous_cuttingState_terminal ht).measurable.comp (continuous_segment L 0 t).measurable
  have hMu : ((wienerLaw t variance).map F) = (μ.prod ν).map G := prefix_joint_wiener hs hst hvar.le
  have hLaw : Q.map (fun η => (segment L 0 s η,cuttingState L t η)) =
      ((μ.prod ν).withDensity (fun p => w (image p) / Z)).map G := by
    rw [prefix_joint_map hs hst htL]
    change ((suppressiveGapLaw L variance u v).map (segment L 0 t)).map F = _
    rw [suppressiveGapLaw_map_prefix ht htL hvar u v]
    change (((wienerLaw t variance).withDensity (fun η => d (F η))).map F) = _
    rw [map_withDensity_of_ae_eq hF hd (ae_of_all _ fun _ => rfl), hMu]
    exact (map_withDensity_of_ae_eq hG hd (ae_of_all _ fun _ => rfl)).symm
  have hm (a : Profile) : productNormalizer ν image w a =
      cuttingH L variance u v s (cuttingState s s a) := by
    rw [← cuttingH_harmonic hvar.le hst.le htL]
    unfold cuttingTransition
    have hMul : Measurable (cuttingProduct (cuttingState s s a)) :=
      (continuous_cuttingProduct.comp (continuous_const.prodMk continuous_id)).measurable
    exact (lintegral_map hW hMul).symm
  have hNorm : ∀ᵐ a ∂μ, productNormalizer ν image w a ≠ 0 ∧ productNormalizer ν image w a ≠ ∞ := by
    filter_upwards [ae_eval_zero_wienerMeasure (variance*s).toNNReal] with a ha
    have hReach : CuttingReachable s (cuttingState s s a) := by
      rcases hs.eq_or_lt with rfl | hs
      · exact Or.inl ⟨rfl, by rw [cuttingState_at_zero, ha]⟩
      · exact Or.inr ⟨hs,⟨a,ha⟩,rfl⟩
    have hb := cuttingH_pos_finite (u := u) (v := v) hvar hsL hReach
    rw [hm]
    exact ⟨hb.1.ne', hb.2.ne⟩
  have h := conditionalLaw_of_weightedProduct (continuous_segment L 0 s).measurable hTarget
    hImage hW Z hNorm hLaw
  have he (η : Profile) : weightedProductKernel ν image w (segment L 0 s η) =
      cuttingTiltedTransition L variance u v s t (cuttingState L s η) := by
    unfold weightedProductKernel
    rw [hm]
    change (ν.map (fun q => cuttingProduct (cuttingState s s (segment L 0 s η)) q)).withDensity
      (fun q => w q / cuttingH L variance u v s (cuttingState s s (segment L 0 s η))) = _
    rw [cutoffState_prefix hs hsL.le]
    rfl
  simpa only [he] using h

theorem augmentedCutting {L variance : ℝ} (hL : 0 < L) (hvar : 0 < variance) (u v : ℝ) :
    AugmentedCutting L variance u v := by
  refine ⟨cuttingProduct_assoc, cuttingLaw_zero variance, cuttingLaw_convolution hvar.le,
    fun f p => cuttingGenerator_limit hvar.le f p,
    suppressiveGapLaw_terminal_tilt hL variance u v,
    fun t p _ hlt hp => cuttingH_pos_finite hvar hlt hp, ?_⟩
  intro s t hs hst htL
  refine ⟨?_, wienerLaw_cutting_conditional hs hst htL hvar.le,
    suppressiveGapLaw_cutting_conditional hs hst htL hvar u v⟩
  intro p hp
  have hp' := cuttingH_pos_finite (u := u) (v := v) hvar (hst.trans_le htL) hp
  exact ⟨cuttingH_harmonic hvar.le hst.le htL p,
    cuttingTiltedTransition_probability hvar.le hst.le htL p hp'.1 hp'.2⟩

end KPZJT.Geometry
