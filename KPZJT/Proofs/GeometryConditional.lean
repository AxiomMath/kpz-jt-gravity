import KPZJT.Proofs.GeometryInterval

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace KPZJT.Geometry

section ProductConditioning

variable {A B C X : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace C] [MeasurableSpace X]

def productNormalizer (ν : Measure B) (image : A × B → C) (w : C → ℝ≥0∞) (a : A) : ℝ≥0∞ :=
  ∫⁻ b, w (image (a,b)) ∂ν

def weightedProductKernel (ν : Measure B) (image : A × B → C) (w : C → ℝ≥0∞) (a : A) :
    Measure C :=
  (ν.map (fun b => image (a,b))).withDensity (fun c => w c / productNormalizer ν image w a)

private theorem measurable_productNormalizer (ν : Measure B) [SFinite ν]
    {image : A × B → C} (hImage : Measurable image) {w : C → ℝ≥0∞} (hw : Measurable w) :
    Measurable (productNormalizer ν image w) :=
  (hw.comp hImage).lintegral_prod_right'

private theorem weightedProductKernel_apply {ν : Measure B} {image : A × B → C}
    (hImage : Measurable image) {w : C → ℝ≥0∞} (hw : Measurable w) (a : A)
    {E : Set C} (hE : MeasurableSet E) :
    weightedProductKernel ν image w a E =
      ∫⁻ b in (fun b => image (a,b)) ⁻¹' E,
        (w (image (a,b)) / productNormalizer ν image w a) ∂ν := by
  have hm : Measurable (fun b => image (a,b)) :=
    hImage.comp (measurable_const.prodMk measurable_id)
  unfold weightedProductKernel
  rw [withDensity_apply _ hE, setLIntegral_map hE (hw.div_const _) hm]

private theorem measurable_weightedProductKernel_apply {ν : Measure B} [SFinite ν]
    {image : A × B → C} (hImage : Measurable image) {w : C → ℝ≥0∞} (hw : Measurable w)
    {E : Set C} (hE : MeasurableSet E) :
    Measurable (fun a => weightedProductKernel ν image w a E) := by
  let m := productNormalizer ν image w
  let D := fun p => w (image p) / m p.1
  let A₀ := image ⁻¹' E
  have hD : Measurable D :=
    (hw.comp hImage).div ((measurable_productNormalizer ν hImage hw).comp measurable_fst)
  have hApply (a : A) : weightedProductKernel ν image w a E =
      ∫⁻ b, A₀.indicator D (a,b) ∂ν := by
    have hm : Measurable (fun b => image (a,b)) :=
      hImage.comp (measurable_const.prodMk measurable_id)
    rw [weightedProductKernel_apply hImage hw a hE, ← lintegral_indicator (hm hE)]
    apply lintegral_congr
    intro b
    by_cases hb : image (a,b) ∈ E <;> simp [A₀, D, m, hb]
  rw [funext hApply]
  exact (hD.indicator (hImage hE)).lintegral_prod_right'

private theorem weightedProductKernel_probability {ν : Measure B} {image : A × B → C}
    (hImage : Measurable image) {w : C → ℝ≥0∞} (hw : Measurable w) (a : A)
    (hm₀ : productNormalizer ν image w a ≠ 0) (hm₁ : productNormalizer ν image w a ≠ ∞) :
    IsProbabilityMeasure (weightedProductKernel ν image w a) := by
  constructor
  rw [weightedProductKernel_apply hImage hw a MeasurableSet.univ, preimage_univ, Measure.restrict_univ]
  simp_rw [div_eq_mul_inv]
  have hWa : Measurable (fun b => w (image (a,b))) :=
    hw.comp (hImage.comp (measurable_const.prodMk measurable_id))
  rw [lintegral_mul_const _ hWa]
  change productNormalizer ν image w a * (productNormalizer ν image w a)⁻¹ = _
  rw [← div_eq_mul_inv, ENNReal.div_self hm₀ hm₁]

set_option maxHeartbeats 1400000 in
theorem conditionalLaw_of_weightedProduct {Q : Measure X} {μ : Measure A} {ν : Measure B}
    [SFinite μ] [SFinite ν]
    {obs : X → A} {target : X → C} (ho : Measurable obs) (ht : Measurable target)
    {image : A × B → C} (hImage : Measurable image) {w : C → ℝ≥0∞} (hw : Measurable w)
    (Z : ℝ≥0∞)
    (hNorm : ∀ᵐ a ∂μ, productNormalizer ν image w a ≠ 0 ∧ productNormalizer ν image w a ≠ ∞)
    (hLaw : Q.map (fun x => (obs x, target x)) =
      ((μ.prod ν).withDensity (fun p => w (image p) / Z)).map (fun p => (p.1, image p))) :
    IsConditionalLaw Q obs target (fun x => weightedProductKernel ν image w (obs x)) := by
  let m := productNormalizer ν image w
  let K := weightedProductKernel ν image w
  let Density := fun p => w (image p) / Z
  have hm : Measurable m := measurable_productNormalizer ν hImage hw
  have hD : Measurable Density := (hw.comp hImage).div_const _
  have hRect {U : Set A} {E : Set C} (hU : MeasurableSet U) (hE : MeasurableSet E) :
      Q (obs ⁻¹' U ∩ target ⁻¹' E) = ∫⁻ a in U, m a / Z * K a E ∂μ := by
    let S := Prod.fst ⁻¹' U ∩ image ⁻¹' E
    have hS : MeasurableSet S := (measurable_fst hU).inter (hImage hE)
    have hSet := hU.prod hE
    have hPre : (fun x => (obs x, target x)) ⁻¹' (U ×ˢ E) = (obs ⁻¹' U ∩ target ⁻¹' E) := rfl
    have hPre' : (fun p : A × B => (p.1,image p)) ⁻¹' (U ×ˢ E) = S := rfl
    change Q _ = _
    rw [← hPre, ← Measure.map_apply (ho.prodMk ht) hSet, hLaw,
      Measure.map_apply (measurable_fst.prodMk hImage) hSet, hPre',
      withDensity_apply _ hS, ← lintegral_indicator hS,
      lintegral_prod _ ((hD.indicator hS).aemeasurable), ← lintegral_indicator hU]
    apply lintegral_congr_ae
    filter_upwards [hNorm] with a ha
    by_cases haU : a ∈ U
    · rw [indicator_of_mem haU]
      change (∫⁻ b, S.indicator Density (a,b) ∂ν) = m a / Z * (K a) E
      have hMb : Measurable (fun b => image (a,b)) :=
        hImage.comp (measurable_const.prodMk measurable_id)
      have hWb : Measurable (fun b => w (image (a,b)) / m a) := (hw.comp hMb).div_const _
      rw [show K a E = _ from weightedProductKernel_apply hImage hw a hE,
        ← lintegral_const_mul _ hWb, ← lintegral_indicator (hMb hE)]
      apply lintegral_congr
      intro b
      by_cases hb : image (a,b) ∈ E
      · have hmem : (a,b) ∈ S := ⟨haU,hb⟩
        rw [indicator_of_mem hmem,
          indicator_of_mem (show b ∈ (fun b => image (a,b)) ⁻¹' E from hb)]
        change w (image (a,b)) / Z =
          (m a / Z) * (w (image (a,b)) / m a)
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
        have haCancel : m a * (m a)⁻¹ = 1 := by
          rw [← div_eq_mul_inv]
          exact ENNReal.div_self ha.1 ha.2
        calc
          _ = ((m a) * (m a)⁻¹) * (w (image (a,b)) * Z⁻¹) := by
            rw [haCancel, one_mul, ← div_eq_mul_inv]
          _ = _ := by ac_rfl
      · have hNotMem : (a,b) ∉ S := fun hp => hb hp.2
        rw [indicator_of_notMem hNotMem,
          indicator_of_notMem (show b ∉ (fun b => image (a,b)) ⁻¹' E from hb)]
    · rw [indicator_of_notMem haU]
      have hz : (fun b => S.indicator (fun p => w (image p) / Z) (a,b)) = 0 := by
        funext b
        exact indicator_of_notMem (fun hp : (a,b) ∈ S => haU hp.1) _
      rw [hz]
      exact lintegral_zero
  have hMarginal : Q.map obs = μ.withDensity (fun a => m a / Z) := by
    ext U hU
    rw [Measure.map_apply ho hU, withDensity_apply _ hU]
    have hR := hRect hU (E := univ) MeasurableSet.univ
    rw [preimage_univ, inter_univ] at hR
    rw [hR]
    apply setLIntegral_congr_fun_ae hU
    filter_upwards [hNorm] with a ha _
    have hP : IsProbabilityMeasure (K a) := weightedProductKernel_probability hImage hw a ha.1 ha.2
    rw [hP.measure_univ, mul_one]
  have hAE : ∀ᵐ a ∂Q.map obs, m a ≠ 0 ∧ m a ≠ ∞ := by
    rw [hMarginal]
    exact (withDensity_absolutelyContinuous _ _).ae_le hNorm
  have hObs : MeasurePreserving obs Q (Q.map obs) := ⟨ho,rfl⟩
  have hUse : ∀ᵐ x ∂Q, m (obs x) ≠ 0 ∧ m (obs x) ≠ ∞ :=
    hObs.quasiMeasurePreserving.tendsto_ae hAE
  refine ⟨ho, ht, hUse.mono (fun x hx =>
    weightedProductKernel_probability hImage hw (obs x) hx.1 hx.2), ?_⟩
  intro E hE
  have hK := measurable_weightedProductKernel_apply (ν := ν) hImage hw hE
  refine ⟨hK.comp (comap_measurable _), ?_⟩
  intro U hU
  rw [← setLIntegral_map hU hK ho, hMarginal, restrict_withDensity hU,
    lintegral_withDensity_eq_lintegral_mul _ (hm.div_const _) hK]
  exact hRect hU hE

end ProductConditioning

end KPZJT.Geometry
