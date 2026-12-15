import KPZJT.Proofs.GeometryProjectiveHaar
import KPZJT.Proofs.GeometryProjectiveGauge

noncomputable section

open Set MeasureTheory
open scoped ENNReal ComplexConjugate

namespace KPZJT.Geometry

def windowSet : Set CircleDiffeomorphism :=
  {φ |
    1 < ‖(circleValue φ 0).toCircle.val - (circleValue φ firstCircleMarker).toCircle.val‖ ∧
    1 < ‖(circleValue φ firstCircleMarker).toCircle.val -
      (circleValue φ secondCircleMarker).toCircle.val‖ ∧
    1 < ‖(circleValue φ secondCircleMarker).toCircle.val - (circleValue φ 0).toCircle.val‖}

theorem isOpen_windowSet : IsOpen windowSet := by
  have H (t : unitInterval) : Continuous (fun φ : CircleDiffeomorphism =>
      (circleValue φ t).toCircle.val) :=
    continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
      (continuous_circleValue_joint.comp₂ continuous_id continuous_const))
  have h (s t : unitInterval) : IsOpen {φ : CircleDiffeomorphism |
      1 < ‖(circleValue φ s).toCircle.val - (circleValue φ t).toCircle.val‖} :=
    isOpen_lt continuous_const ((H s).sub (H t)).norm
  exact (h 0 firstCircleMarker).inter ((h firstCircleMarker secondCircleMarker).inter
    (h secondCircleMarker 0))

theorem quotientWindow_eq_indicator : quotientWindow = windowSet.indicator (fun _ => 1) := by
  classical
  funext φ
  by_cases h : φ ∈ windowSet
  · rw [indicator_of_mem h]
    exact if_pos h
  · rw [indicator_of_notMem h]
    exact if_neg h

private theorem projectiveMap_chord (g : ProjectiveGroup) {w v : ℂ} (hw : ‖w‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖projectiveMap g w-projectiveMap g v‖ =
      (1-‖g.1.val‖^2) * ‖w-v‖ /
        (‖1-star g.1.val*w‖ * ‖1-star g.1.val*v‖) := by
  let z := g.1.val
  let a : ℂ := g.2.toCircle
  have h₁ := diskDenominator_ne_zero g hw
  have h₂ := diskDenominator_ne_zero g hv
  have h : projectiveMap g w-projectiveMap g v =
      a*(1-z*star z)*(w-v)/((1-star z*w)*(1-star z*v)) := by
    change a*(w-z)/(1-star z*w)-a*(v-z)/(1-star z*v) = _
    change 1-star z*w ≠ 0 at h₁
    change 1-star z*v ≠ 0 at h₂
    rw [div_sub_div _ _ h₁ h₂]
    congr 1
    ring
  have hz : 0 ≤ 1-‖z‖^2 := sub_nonneg.mpr (by
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) g.1.property.le (2 : ℕ))
  rw [h,norm_div,norm_mul,norm_mul,norm_mul,Circle.norm_coe,one_mul]
  rw [Complex.star_def,Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz]

private theorem diskDenominator_norm (z w : ℂ) (hw : ‖w‖ = 1) :
    ‖1-star z*w‖ = ‖w-z‖ := by
  have hUnit : w*star w = 1 := by
    rw [Complex.star_def,Complex.mul_conj',hw,Complex.ofReal_one,one_pow]
  have h : w * star (1-star z*w) = w-z := by
    rw [star_sub,star_one,star_mul,star_star,mul_sub,mul_one,← mul_assoc,hUnit,one_mul]
  have hNorm := congrArg norm h
  rwa [norm_mul,norm_star,hw,one_mul] at hNorm

private theorem markers_value_distinct (φ : CircleDiffeomorphism) :
    let x := circleValue φ 0
    let y := circleValue φ firstCircleMarker
    let z := circleValue φ secondCircleMarker
    x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨hx,hy,hz⟩ := projectiveGauge_markers φ
  rw [← hx,← hy,← hz]
  have hI : Function.Injective (projectivePoint (projectiveGauge φ)) := by
    apply Function.LeftInverse.injective (g := projectivePoint (projectiveInverse (projectiveGauge φ)))
    intro x
    rw [← projectivePoint_product,(projectiveProduct_inverse _).1,projectivePoint_identity]
  obtain ⟨hxy,hxz,hyz⟩ := circle_markers_distinct
  exact ⟨hI.ne hxy,hI.ne hxz,hI.ne hyz⟩

private theorem either_pair_away {x y z : ℂ} {ε : ℝ}
    (hxy : 2*ε < ‖x-y‖) (hxz : 2*ε < ‖x-z‖) (hyz : 2*ε < ‖y-z‖)
    (a : ℂ) : (ε ≤ ‖x-a‖ ∧ ε ≤ ‖y-a‖) ∨ (ε ≤ ‖x-a‖ ∧ ε ≤ ‖z-a‖) ∨
      (ε ≤ ‖y-a‖ ∧ ε ≤ ‖z-a‖) := by
  have hPair {u v : ℂ} (h : 2*ε < ‖u-v‖) (hu : ‖u-a‖ < ε) : ε ≤ ‖v-a‖ := by
    have ht := dist_triangle u a v
    simp only [dist_eq_norm] at ht
    rw [norm_sub_rev a v] at ht
    linarith
  by_cases hx : ε ≤ ‖x-a‖
  · by_cases hy : ε ≤ ‖y-a‖
    · exact Or.inl ⟨hx,hy⟩
    · exact Or.inr (Or.inl ⟨hx,hPair hyz (lt_of_not_ge hy)⟩)
  · exact Or.inr (Or.inr ⟨hPair hxy (lt_of_not_ge hx),hPair hxz (lt_of_not_ge hx)⟩)

set_option maxHeartbeats 1300000 in
theorem quotientWindow_precompact (φ : CircleDiffeomorphism) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ g, quotientWindow (projectivePostcompose g φ) ≠ 0 → ‖g.1.val‖ ≤ r := by
  let x : ℂ := (circleValue φ 0).toCircle
  let y : ℂ := (circleValue φ firstCircleMarker).toCircle
  let z : ℂ := (circleValue φ secondCircleMarker).toCircle
  obtain ⟨hxy,hxz,hyz⟩ := markers_value_distinct φ
  have hI : Function.Injective (fun p : UnitCircle => (p.toCircle : ℂ)) :=
    Subtype.coe_injective.comp (AddCircle.injective_toCircle one_ne_zero)
  have h₁ : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hI.ne hxy))
  have h₂ : 0 < ‖x-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hI.ne hxz))
  have h₃ : 0 < ‖y-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hI.ne hyz))
  let m := min 1 (min ‖x-y‖ (min ‖x-z‖ ‖y-z‖))
  let ε := m/3
  have hm : 0 < m := lt_min zero_lt_one (lt_min h₁ (lt_min h₂ h₃))
  have hε : 0 < ε := div_pos hm (by norm_num)
  have hε₁ : ε < 1 := by dsimp only [ε,m]; linarith [min_le_left 1 (min ‖x-y‖ (min ‖x-z‖ ‖y-z‖))]
  have hSmall : ε^2 < 1 := by
    simpa only [one_pow] using pow_lt_pow_left₀ hε₁ hε.le (by norm_num : 2 ≠ 0)
  let r := Real.sqrt (1-ε^2/2)
  have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hr' : r^2 = 1-ε^2/2 := Real.sq_sqrt (by linarith)
  have hr₁ : r < 1 := by
    by_contra! h
    linarith [pow_le_pow_left₀ zero_le_one h (2 : ℕ),sq_pos_of_pos hε]
  refine ⟨r,hr,hr₁,?_⟩
  intro g hg
  have hWindow : projectivePostcompose g φ ∈ windowSet := by
    by_contra hn
    apply hg
    rw [quotientWindow_eq_indicator,indicator_of_notMem hn]
  have hOut : 1 < ‖projectiveMap g x-projectiveMap g y‖ ∧
      1 < ‖projectiveMap g y-projectiveMap g z‖ ∧
      1 < ‖projectiveMap g x-projectiveMap g z‖ := by
    change 1 < ‖_‖ ∧ 1 < ‖_‖ ∧ 1 < ‖_‖ at hWindow
    simp only [projectivePostcompose_value, projectivePoint_formula] at hWindow
    have hh : 1 < ‖projectiveMap g z-projectiveMap g x‖ := hWindow.2.2
    exact ⟨hWindow.1,hWindow.2.1,by rw [norm_sub_rev]; exact hh⟩
  have hA : 2*ε < ‖x-y‖ := by
    have hBound := (min_le_left 1 (min ‖x-y‖ (min ‖x-z‖ ‖y-z‖)))
    have h : m ≤ ‖x-y‖ := (min_le_right _ _).trans (min_le_left _ _)
    dsimp only [ε]
    linarith
  have hB : 2*ε < ‖x-z‖ := by
    have h : m ≤ ‖x-z‖ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    dsimp only [ε]
    linarith
  have hC : 2*ε < ‖y-z‖ := by
    have h : m ≤ ‖y-z‖ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    dsimp only [ε]
    linarith
  have hPair {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
      (hdu : ε ≤ ‖u-g.1.val‖) (hdv : ε ≤ ‖v-g.1.val‖)
      (hDist : 1 < ‖projectiveMap g u-projectiveMap g v‖) : ‖g.1.val‖ ≤ r := by
    rw [projectiveMap_chord _ hu.le hv.le,diskDenominator_norm _ _ hu,diskDenominator_norm _ _ hv] at hDist
    have hD₀ : 0 < ‖u-g.1.val‖*‖v-g.1.val‖ := mul_pos (hε.trans_le hdu) (hε.trans_le hdv)
    have hD : ε^2 ≤ ‖u-g.1.val‖*‖v-g.1.val‖ := by
      rw [pow_two]
      exact mul_le_mul hdu hdv hε.le (norm_nonneg _)
    have hD' : ‖u-g.1.val‖*‖v-g.1.val‖ < (1-‖g.1.val‖^2)*‖u-v‖ :=
      (lt_div_iff₀ hD₀).mp hDist |>.trans_eq' (one_mul _)
    have huv : ‖u-v‖ ≤ 2 := by linarith [norm_sub_le u v]
    have hR : 0 ≤ 1-‖g.1.val‖^2 := sub_nonneg.mpr (by
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) g.1.property.le (2 : ℕ))
    have hh := (hD.trans_lt hD').trans_le (mul_le_mul_of_nonneg_left huv hR)
    apply (sq_le_sq₀ (norm_nonneg _) hr.le).mp
    rw [hr']
    linarith
  have hx : ‖x‖ = 1 := Circle.norm_coe _
  have hy : ‖y‖ = 1 := Circle.norm_coe _
  have hz : ‖z‖ = 1 := Circle.norm_coe _
  rcases either_pair_away hA hB hC g.1.val with h|h|h
  · exact hPair hx hy h.1 h.2 hOut.1
  · exact hPair hx hz h.1 h.2 hOut.2.2
  · exact hPair hy hz h.1 h.2 hOut.2.1

private theorem circle_components (t : ℝ) :
    let w : ℂ := AddCircle.toCircle (t : UnitCircle)
    w.re = Real.cos (2*Real.pi*t) ∧ w.im = Real.sin (2*Real.pi*t) := by
  simp [addCircle_exp,Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im]

private theorem gaugeSlice_in_window (φ : CircleGaugeSlice) : φ.val ∈ windowSet := by
  obtain ⟨h₀,h₁,h₂⟩ := φ.property
  change (1 < ‖_‖ ∧ 1 < ‖_‖ ∧ 1 < ‖_‖)
  rw [h₀,h₁,h₂]
  let u : ℂ := AddCircle.toCircle ((1/3 : ℝ) : UnitCircle)
  let v : ℂ := AddCircle.toCircle ((2/3 : ℝ) : UnitCircle)
  change 1 < ‖((AddCircle.toCircle (0 : UnitCircle)) : ℂ)-u‖ ∧
    1 < ‖u-v‖ ∧ 1 < ‖v-((AddCircle.toCircle (0 : UnitCircle)) : ℂ)‖
  rw [AddCircle.toCircle_zero,Circle.coe_one]
  have hu := circle_components (1/3)
  have hv := circle_components (2/3)
  rw [show 2*Real.pi*(1/3) = Real.pi-Real.pi/3 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_three,Real.sin_pi_div_three] at hu
  rw [show 2*Real.pi*(2/3) = Real.pi/3+Real.pi by ring, Real.cos_add_pi,Real.sin_add_pi,
    Real.cos_pi_div_three,Real.sin_pi_div_three] at hv
  change u.re = -(1/2) ∧ u.im = Real.sqrt 3/2 at hu
  change v.re = -(1/2) ∧ v.im = -(Real.sqrt 3/2) at hv
  have hs : 1 < Real.sqrt 3 := by
    have hp : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
    by_contra! h
    linarith [pow_le_pow_left₀ (Real.sqrt_nonneg (3:ℝ)) h (2 : ℕ)]
  refine ⟨?_,?_,?_⟩
  · have h := Complex.abs_re_le_norm (1-u)
    rw [Complex.sub_re,Complex.one_re,hu.1] at h
    norm_num at h
    linarith
  · have h := Complex.abs_im_le_norm (u-v)
    rw [Complex.sub_im,hu.2,hv.2,sub_neg_eq_add, add_halves,abs_of_nonneg (Real.sqrt_nonneg _)] at h
    exact hs.trans_le h
  · have h := Complex.abs_re_le_norm (v-1)
    rw [Complex.sub_re,Complex.one_re,hv.1] at h
    norm_num at h
    linarith

private def orbitWindowSet (φ : CircleDiffeomorphism) : Set ProjectiveGroup :=
  (fun g => projectivePostcompose g φ) ⁻¹' windowSet

private theorem continuous_projectivePostcompose_left (φ : CircleDiffeomorphism) :
    Continuous (fun g => projectivePostcompose g φ) :=
  continuous_projectivePostcompose.comp₂ continuous_id continuous_const

private theorem orbitWindowSet_open (φ : CircleDiffeomorphism) : IsOpen (orbitWindowSet φ) :=
  isOpen_windowSet.preimage (continuous_projectivePostcompose_left φ)

private theorem orbitWindowSet_nonempty (φ : CircleDiffeomorphism) : (orbitWindowSet φ).Nonempty :=
  ⟨projectiveInverse (projectiveGauge φ),gaugeSlice_in_window (projectiveSlice φ)⟩

private theorem quotientWindowHaarMass_eq_measure (φ : CircleDiffeomorphism) :
    quotientWindowHaarMass φ = projectiveHaar (orbitWindowSet φ) := by
  rw [quotientWindowHaarMass,quotientWindow_eq_indicator]
  change (∫⁻ g, (orbitWindowSet φ).indicator (fun _ => 1) g ∂projectiveHaar) = _
  rw [lintegral_indicator (orbitWindowSet_open φ).measurableSet,lintegral_const,Measure.restrict_apply_univ,one_mul]

theorem quotientWindowHaarMass_pos (φ : CircleDiffeomorphism) :
    0 < quotientWindowHaarMass φ := by
  rw [quotientWindowHaarMass_eq_measure]
  exact (orbitWindowSet_open φ).measure_pos projectiveHaar (orbitWindowSet_nonempty φ)

theorem quotientWindowHaarMass_lt_top (φ : CircleDiffeomorphism) :
    quotientWindowHaarMass φ < ∞ := by
  rw [quotientWindowHaarMass_eq_measure]
  obtain ⟨r,hr₀,hr₁,hWindow⟩ := quotientWindow_precompact φ
  have hSub : orbitWindowSet φ ⊆ {g | ‖g.1.val‖ ≤ r} := by
    intro g hg
    apply hWindow
    change projectivePostcompose g φ ∈ windowSet at hg
    rw [quotientWindow_eq_indicator,indicator_of_mem hg]
    exact one_ne_zero
  apply (measure_mono hSub).trans_lt
  rw [projectiveHaar_subdisk r hr₀.le hr₁]
  exact ENNReal.ofReal_lt_top

theorem quotientWindowHaarMass_invariant (h : ProjectiveGroup) (φ : CircleDiffeomorphism) :
    quotientWindowHaarMass (projectivePostcompose h φ) = quotientWindowHaarMass φ := by
  let f := fun g => quotientWindow (projectivePostcompose g φ)
  have hf : Measurable f := by
    change Measurable (fun g => quotientWindow (projectivePostcompose g φ))
    rw [quotientWindow_eq_indicator]
    exact (measurable_const.indicator isOpen_windowSet.measurableSet).comp
      (continuous_projectivePostcompose_left φ).measurable
  have hT : Measurable (fun g => projectiveProduct g h) :=
    (continuous_projectiveProduct.comp₂ continuous_id continuous_const).measurable
  simp_rw [quotientWindowHaarMass, ← projectivePostcompose_product]
  change (∫⁻ g, f (projectiveProduct g h) ∂projectiveHaar) = _
  rw [← lintegral_map hf hT,projectiveHaar_map_right h]

theorem measurable_quotientWindow : Measurable quotientWindow := by
  rw [quotientWindow_eq_indicator]
  exact measurable_const.indicator isOpen_windowSet.measurableSet

theorem measurable_quotientWindowHaarMass : Measurable quotientWindowHaarMass := by
  haveI : SigmaFinite projectiveHaar := projectiveHaar_sigmaFinite
  have hCont : Continuous (fun p : CircleDiffeomorphism × ProjectiveGroup =>
      projectivePostcompose p.2 p.1) := continuous_projectivePostcompose.comp₂ continuous_snd continuous_fst
  exact (measurable_quotientWindow.comp hCont.measurable).lintegral_prod_right'

theorem normalizedWindow_lintegral (φ : CircleDiffeomorphism) :
    (∫⁻ g, normalizedQuotientWindow (projectivePostcompose g φ) ∂projectiveHaar) = 1 := by
  have hm : Measurable (fun g => quotientWindow (projectivePostcompose g φ)) :=
    measurable_quotientWindow.comp (continuous_projectivePostcompose_left φ).measurable
  simp_rw [normalizedQuotientWindow,quotientWindowHaarMass_invariant,div_eq_mul_inv]
  rw [lintegral_mul_const _ hm, ← quotientWindowHaarMass, ENNReal.mul_inv_cancel
    (quotientWindowHaarMass_pos φ).ne' (quotientWindowHaarMass_lt_top φ).ne]

theorem haarOrbitWindow : HaarOrbitWindow :=
  ⟨measurable_quotientWindow.div measurable_quotientWindowHaarMass,quotientWindow_precompact,
    quotientWindowHaarMass_invariant,fun φ => ⟨quotientWindowHaarMass_pos φ,
      quotientWindowHaarMass_lt_top φ,normalizedWindow_lintegral φ⟩⟩

end KPZJT.Geometry
