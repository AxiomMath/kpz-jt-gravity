import KPZJT.Proofs.GeometryProjectiveWindow

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace KPZJT.Geometry

private theorem projectiveSlice_invariant (g : ProjectiveGroup) (φ : CircleDiffeomorphism) :
    projectiveSlice (projectivePostcompose g φ) = projectiveSlice φ := by
  let e := projectiveGaugeHomeomorph
  have hEq : e (projectiveProduct g (projectiveGauge φ), projectiveSlice φ) =
      projectivePostcompose g φ := by
    change projectivePostcompose (projectiveProduct g (projectiveGauge φ)) (projectiveSlice φ).val = _
    rw [projectivePostcompose_product]
    exact congrArg (projectivePostcompose g) (e.apply_symm_apply φ)
  have h := congrArg e.symm hEq
  rw [e.symm_apply_apply] at h
  exact (congrArg Prod.snd h).symm

def quotientSlice : ProjectiveQuotient → CircleGaugeSlice :=
  Quot.lift projectiveSlice (fun φ ψ h => by
    obtain ⟨g,rfl⟩ := h
    exact (projectiveSlice_invariant g φ).symm)

theorem continuous_quotientSlice : Continuous quotientSlice := by
  change @Continuous _ _ (.coinduced projectiveOrbit inferInstance) _ quotientSlice
  exact continuous_coinduced_dom.mpr continuous_projectiveSlice

private theorem measurable_orbitLIntegral (F : CircleDiffeomorphism → ℝ≥0∞) (hF : Measurable F) :
    Measurable (fun φ => ∫⁻ g, F (projectivePostcompose g φ) ∂projectiveHaar) := by
  letI : SigmaFinite projectiveHaar := projectiveHaar_sigmaFinite
  have hCont : Continuous (fun p : CircleDiffeomorphism × ProjectiveGroup => projectivePostcompose p.2 p.1) :=
    continuous_projectivePostcompose.comp₂ continuous_snd continuous_fst
  exact (hF.comp hCont.measurable).lintegral_prod_right'

private theorem orbitLIntegral_invariant (F : CircleDiffeomorphism → ℝ≥0∞) (hF : Measurable F)
    (h : ProjectiveGroup) (φ : CircleDiffeomorphism) :
    (∫⁻ g, F (projectivePostcompose g (projectivePostcompose h φ)) ∂projectiveHaar) =
      ∫⁻ g, F (projectivePostcompose g φ) ∂projectiveHaar := by
  let f := fun g => F (projectivePostcompose g φ)
  have hf : Measurable f := hF.comp
    (continuous_projectivePostcompose.comp₂ continuous_id continuous_const).measurable
  have hT : Measurable (fun g => projectiveProduct g h) :=
    (continuous_projectiveProduct.comp₂ continuous_id continuous_const).measurable
  simp_rw [← projectivePostcompose_product]
  change (∫⁻ g, f (projectiveProduct g h) ∂projectiveHaar) = _
  rw [← lintegral_map hf hT,projectiveHaar_map_right h]

private theorem measurable_normalizedQuotientWindow : Measurable normalizedQuotientWindow :=
  haarOrbitWindow.1

set_option maxHeartbeats 800000 in
theorem haarDisintegrates_haarQuotient (μ : Measure CircleDiffeomorphism)
    [SigmaFinite μ] (hInvar : ProjectivelyInvariant μ) :
    HaarDisintegrates μ (haarQuotient μ) := by
  intro F hF
  let G := fun q => ∫⁻ g, F (projectivePostcompose g (quotientSlice q).val) ∂projectiveHaar
  have hSlice : Measurable quotientSlice := by
    letI : BorelSpace ProjectiveQuotient := ⟨rfl⟩
    exact continuous_quotientSlice.measurable
  have hG : Measurable G := (measurable_orbitLIntegral F hF).comp (measurable_subtype_coe.comp hSlice)
  have hPoint (φ : CircleDiffeomorphism) :
      G (projectiveOrbit φ) = ∫⁻ g, F (projectivePostcompose g φ) ∂projectiveHaar := by
    let ψ := (projectiveSlice φ).val
    have hφ : projectivePostcompose (projectiveGauge φ) ψ = φ := projectiveGaugeHomeomorph.apply_symm_apply φ
    change (∫⁻ g, F (projectivePostcompose g ψ) ∂projectiveHaar) = _
    exact (orbitLIntegral_invariant F hF (projectiveGauge φ) ψ).symm.trans
      (congrArg (fun ψ' => ∫⁻ g, F (projectivePostcompose g ψ') ∂projectiveHaar) hφ)
  refine ⟨G,hG,hPoint,?_⟩
  letI : SigmaFinite projectiveHaar := projectiveHaar_sigmaFinite
  let W := normalizedQuotientWindow
  have hW : Measurable W := measurable_normalizedQuotientWindow
  have hFG : Measurable (fun p : CircleDiffeomorphism × ProjectiveGroup =>
      F (projectivePostcompose p.2 p.1) * W p.1) := by
    have hC : Continuous (fun p : CircleDiffeomorphism × ProjectiveGroup =>
        projectivePostcompose p.2 p.1) := continuous_projectivePostcompose.comp₂ continuous_snd continuous_fst
    exact (hF.comp hC.measurable).mul (hW.comp measurable_fst)
  have hFG' : Measurable (fun p : CircleDiffeomorphism × ProjectiveGroup =>
      F p.1 * W (projectivePostcompose (projectiveInverse p.2) p.1)) := by
    have hC : Continuous (fun p : CircleDiffeomorphism × ProjectiveGroup =>
        projectivePostcompose (projectiveInverse p.2) p.1) :=
      continuous_projectivePostcompose.comp₂ (continuous_projectiveInverse.comp continuous_snd) continuous_fst
    exact (hF.comp measurable_fst).mul (hW.comp hC.measurable)
  have hSecond (g : ProjectiveGroup) :
      (∫⁻ φ, F (projectivePostcompose g φ) * W φ ∂μ) =
        ∫⁻ φ, F φ * W (projectivePostcompose (projectiveInverse g) φ) ∂μ := by
    let f := fun φ => F φ * W (projectivePostcompose (projectiveInverse g) φ)
    have hm : Measurable f := hF.mul (hW.comp
      (continuous_projectivePostcompose.comp₂ continuous_const continuous_id).measurable)
    have hT : Measurable (projectivePostcompose g) :=
      (continuous_projectivePostcompose.comp₂ continuous_const continuous_id).measurable
    have hPres : MeasurePreserving (projectivePostcompose g) μ μ := ⟨hT,hInvar g⟩
    have hEq (φ : CircleDiffeomorphism) :
        F (projectivePostcompose g φ) * W φ = f (projectivePostcompose g φ) := by
      dsimp only [f]
      rw [← projectivePostcompose_product,(projectiveProduct_inverse g).1,projectivePostcompose_identity]
    simp_rw [hEq]
    exact hPres.lintegral_comp hm
  have hUnit (φ : CircleDiffeomorphism) :
      (∫⁻ g, W (projectivePostcompose (projectiveInverse g) φ) ∂projectiveHaar) = 1 := by
    let f := fun g => W (projectivePostcompose g φ)
    have hf : Measurable f := hW.comp
      (continuous_projectivePostcompose.comp₂ continuous_id continuous_const).measurable
    change (∫⁻ g, f (projectiveInverse g) ∂projectiveHaar) = 1
    rw [← lintegral_map hf continuous_projectiveInverse.measurable,projectiveHaar_map_inverse]
    exact normalizedWindow_lintegral φ
  symm
  have hG' : Measurable (fun φ => G (projectiveOrbit φ)) := hG.comp measurable_projectiveOrbit
  rw [haarQuotient,lintegral_map hG measurable_projectiveOrbit,
    lintegral_withDensity_eq_lintegral_mul μ hW hG']
  change (∫⁻ φ, W φ * G (projectiveOrbit φ) ∂μ) = _
  simp_rw [hPoint]
  have hW₁ (φ : CircleDiffeomorphism) :
      W φ * (∫⁻ g, F (projectivePostcompose g φ) ∂projectiveHaar) =
        ∫⁻ g, F (projectivePostcompose g φ) * W φ ∂projectiveHaar := by
    have hm : Measurable (fun g => F (projectivePostcompose g φ)) := hF.comp
      (continuous_projectivePostcompose.comp₂ continuous_id continuous_const).measurable
    rw [mul_comm,lintegral_mul_const _ hm]
  simp_rw [hW₁]
  rw [← lintegral_prod _ hFG.aemeasurable, lintegral_prod_symm _ hFG.aemeasurable]
  simp_rw [hSecond]
  rw [← lintegral_prod_symm _ hFG'.aemeasurable, lintegral_prod _ hFG'.aemeasurable]
  have hW₂ (φ : CircleDiffeomorphism) :
      (∫⁻ g, F φ * W (projectivePostcompose (projectiveInverse g) φ) ∂projectiveHaar) = F φ := by
    have hm : Measurable (fun g => W (projectivePostcompose (projectiveInverse g) φ)) := hW.comp
      (continuous_projectivePostcompose.comp₂ continuous_projectiveInverse continuous_const).measurable
    rw [lintegral_const_mul _ hm,hUnit,mul_one]
  simp_rw [hW₂]

theorem haarDisintegrates_unique {μ : Measure CircleDiffeomorphism} {Q : Measure ProjectiveQuotient}
    (hQ : HaarDisintegrates μ Q) : Q = haarQuotient μ :=
  (haarQuotient_eq_of_disintegration measurable_normalizedQuotientWindow normalizedWindow_lintegral hQ).symm

end KPZJT.Geometry
