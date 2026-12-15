import KPZJT.Proofs.GeometryProjectiveMatrix

noncomputable section

open Set MeasureTheory

namespace KPZJT.Geometry

theorem intervalValue_zero (φ : IntervalDiffeomorphism) : intervalValue φ 0 = 0 := by
  change (∫ s in (0 : ℝ)..0, φ.val (clampUnit s)) = 0
  exact intervalIntegral.integral_same

theorem intervalValue_strictMono (φ : IntervalDiffeomorphism) :
    StrictMono (intervalValue φ) := by
  intro s t hst
  let f := fun x => φ.val (clampUnit x)
  have hCont : Continuous f := φ.val.continuous.comp continuous_projIcc
  have hPos : 0 < ∫ x in s.val..t.val, f x := by
    apply intervalIntegral.integral_pos (show s.val < t.val from hst) hCont.continuousOn
    · exact fun x _ => (φ.property.1 (clampUnit x)).le
    · exact ⟨s.val, ⟨le_rfl,hst.le⟩, φ.property.1 (clampUnit s.val)⟩
  have hAdd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hCont.intervalIntegrable 0 s.val) (hCont.intervalIntegrable s.val t.val)
  change (∫ x in (0 : ℝ)..s.val, f x) < ∫ x in (0 : ℝ)..t.val, f x
  linarith

private def firstValue (φ : CircleDiffeomorphism) : ℝ :=
  intervalValue (intervalClock φ.2.val) firstCircleMarker

private def secondValue (φ : CircleDiffeomorphism) : ℝ :=
  intervalValue (intervalClock φ.2.val) secondCircleMarker

private theorem markerValues_ordered (φ : CircleDiffeomorphism) :
    0 < firstValue φ ∧ firstValue φ < secondValue φ ∧ secondValue φ < 1 := by
  let f := intervalClock φ.2.val
  have hMono := intervalValue_strictMono f
  have h₁ : (0 : unitInterval) < firstCircleMarker := by change (0 : ℝ) < 1/3; norm_num
  have h₂ : firstCircleMarker < secondCircleMarker := by change (1/3 : ℝ) < 2/3; norm_num
  have h₃ : secondCircleMarker < (1 : unitInterval) := by change (2/3 : ℝ) < 1; norm_num
  refine ⟨?_, hMono h₂, ?_⟩
  · have h := hMono h₁
    rw [intervalValue_zero] at h
    exact h
  · have h := hMono h₃
    change secondValue φ < unitPrimitive f.val 1 at h
    rwa [f.property.2] at h

private theorem continuous_intervalValue_profile (t : unitInterval) :
    Continuous (fun η : Profile => intervalValue (intervalClock η) t) :=
  (continuous_eval_const t).comp (continuous_unitPrimitive.comp
    (continuous_subtype_val.comp continuous_intervalClock))

private theorem continuous_firstValue : Continuous firstValue :=
  (continuous_intervalValue_profile firstCircleMarker).comp (continuous_subtype_val.comp continuous_snd)

private theorem continuous_secondValue : Continuous secondValue :=
  (continuous_intervalValue_profile secondCircleMarker).comp (continuous_subtype_val.comp continuous_snd)

private theorem sin_turn_pos {s : ℝ} (h₀ : 0 < s) (h₁ : s < 1) :
    0 < Real.sin (Real.pi*s) := by
  apply Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h₀)
  simpa only [mul_one] using mul_lt_mul_of_pos_left h₁ Real.pi_pos

private def circleCot (s : ℝ) : ℝ := Real.cos (Real.pi*s) / Real.sin (Real.pi*s)

private theorem circleCot_strictAnti {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < 1) :
    circleCot t < circleCot s := by
  unfold circleCot
  rw [div_lt_div_iff₀ (sin_turn_pos (hs.trans hst) ht) (sin_turn_pos hs (hst.trans ht))]
  have h := sin_turn_pos (s := t-s) (sub_pos.mpr hst) (by linarith)
  rw [mul_sub, Real.sin_sub, sub_pos, mul_comm (Real.sin (Real.pi*t))] at h
  exact h

private theorem continuous_circleCot_comp {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) (h₀ : ∀ x, 0 < f x) (h₁ : ∀ x, f x < 1) :
    Continuous (fun x => circleCot (f x)) :=
  (Real.continuous_cos.comp (continuous_const.mul hf)).div
    (Real.continuous_sin.comp (continuous_const.mul hf))
    (fun x => (sin_turn_pos (h₀ x) (h₁ x)).ne')

private def gaugeScale (φ : CircleDiffeomorphism) : ℝ :=
  (circleCot (firstValue φ)-circleCot (secondValue φ))*Real.sqrt 3/2

private theorem gaugeScale_pos (φ : CircleDiffeomorphism) : 0 < gaugeScale φ := by
  obtain ⟨h₁,h₂,h₃⟩ := markerValues_ordered φ
  exact div_pos (mul_pos (sub_pos.mpr (circleCot_strictAnti h₁ h₂ h₃)) (Real.sqrt_pos.2 (by norm_num)))
    two_pos

private def gaugeMatrixD (φ : CircleDiffeomorphism) := Real.sqrt (gaugeScale φ)

private theorem gaugeMatrixD_pos (φ : CircleDiffeomorphism) : 0 < gaugeMatrixD φ :=
  Real.sqrt_pos.2 (gaugeScale_pos φ)

private def gaugeMatrixA (φ : CircleDiffeomorphism) := (gaugeMatrixD φ)⁻¹

private def gaugeMatrixC (φ : CircleDiffeomorphism) :=
  gaugeMatrixA φ * ((circleCot (firstValue φ)+circleCot (secondValue φ))/2)

private theorem gaugeMatrix_det (φ : CircleDiffeomorphism) :
    gaugeMatrixA φ * gaugeMatrixD φ - 0 * gaugeMatrixC φ = 1 := by
  rw [zero_mul, sub_zero, gaugeMatrixA, inv_mul_cancel₀ (gaugeMatrixD_pos φ).ne']

private def gaugeMatrix (φ : CircleDiffeomorphism) : ProjectiveGroup :=
  projectiveOfMatrix (gaugeMatrixA φ) 0 (gaugeMatrixC φ) (gaugeMatrixD φ) (gaugeMatrix_det φ)

private theorem continuous_gaugeMatrix : Continuous gaugeMatrix := by
  have hS : Continuous (fun φ => circleCot (firstValue φ)) :=
    continuous_circleCot_comp continuous_firstValue (fun φ => (markerValues_ordered φ).1)
      (fun φ => (markerValues_ordered φ).2.1.trans (markerValues_ordered φ).2.2)
  have hT : Continuous (fun φ => circleCot (secondValue φ)) :=
    continuous_circleCot_comp continuous_secondValue
      (fun φ => (markerValues_ordered φ).1.trans (markerValues_ordered φ).2.1)
      (fun φ => (markerValues_ordered φ).2.2)
  have hScale : Continuous gaugeScale := ((hS.sub hT).mul_const _).div_const _
  have hD : Continuous gaugeMatrixD := Real.continuous_sqrt.comp hScale
  have hA : Continuous gaugeMatrixA := hD.inv₀ (fun φ => (gaugeMatrixD_pos φ).ne')
  have hC : Continuous gaugeMatrixC := hA.mul ((hS.add hT).div_const _)
  exact continuous_projectiveOfMatrix hA continuous_const hC hD gaugeMatrix_det

private theorem gaugeMatrix_zero (φ : CircleDiffeomorphism) : projectivePoint (gaugeMatrix φ) 0 = 0 := by
  change projectivePoint (gaugeMatrix φ) ((0 : ℝ) : UnitCircle) = ((0 : ℝ) : UnitCircle)
  exact projectivePoint_eq_of_homogeneous (gaugeMatrix_det φ) 0 0 (by simp)

private theorem gauge_matrix_d_eq_scale (φ : CircleDiffeomorphism) :
    gaugeMatrixD φ = gaugeScale φ * gaugeMatrixA φ := by
  have hs : gaugeMatrixD φ ^ 2 = gaugeScale φ := Real.sq_sqrt (gaugeScale_pos φ).le
  rw [← hs,gaugeMatrixA]
  have hD := (gaugeMatrixD_pos φ).ne'
  field_simp

private theorem matrixMarker_equation (s a L : ℝ) (hs : Real.sin (Real.pi*s) ≠ 0) :
    Real.sin (Real.pi*s)*(a*L*circleCot s) = Real.cos (Real.pi*s)*(a*L) := by
  unfold circleCot
  field_simp

private theorem gaugeMatrix_first (φ : CircleDiffeomorphism) :
    projectivePoint (gaugeMatrix φ) ((firstCircleMarker : ℝ) : UnitCircle) =
      (firstValue φ : UnitCircle) := by
  change projectivePoint (gaugeMatrix φ) ((1/3 : ℝ) : UnitCircle) = _
  apply projectivePoint_eq_of_homogeneous (gaugeMatrix_det φ)
  have h₁ : gaugeMatrixC φ * Real.sin (Real.pi*(1/3)) +
      gaugeMatrixD φ * Real.cos (Real.pi*(1/3)) =
        gaugeMatrixA φ * Real.sin (Real.pi*(1/3)) * circleCot (firstValue φ) := by
    rw [show Real.pi * (1/3) = Real.pi/3 by ring, Real.sin_pi_div_three,
      Real.cos_pi_div_three, gauge_matrix_d_eq_scale]
    simp only [gaugeMatrixC,gaugeScale]
    ring
  rw [h₁, zero_mul, add_zero]
  have h := markerValues_ordered φ
  exact matrixMarker_equation _ _ _ (sin_turn_pos h.1 (h.2.1.trans h.2.2)).ne'

private theorem gaugeMatrix_second (φ : CircleDiffeomorphism) :
    projectivePoint (gaugeMatrix φ) ((secondCircleMarker : ℝ) : UnitCircle) =
      (secondValue φ : UnitCircle) := by
  change projectivePoint (gaugeMatrix φ) ((2/3 : ℝ) : UnitCircle) = _
  apply projectivePoint_eq_of_homogeneous (gaugeMatrix_det φ)
  have h₂ : gaugeMatrixC φ * Real.sin (Real.pi*(2/3)) +
      gaugeMatrixD φ * Real.cos (Real.pi*(2/3)) =
        gaugeMatrixA φ * Real.sin (Real.pi*(2/3)) * circleCot (secondValue φ) := by
    rw [show Real.pi * (2/3) = Real.pi-Real.pi/3 by ring, Real.sin_pi_sub, Real.cos_pi_sub,
      Real.sin_pi_div_three, Real.cos_pi_div_three, gauge_matrix_d_eq_scale]
    simp only [gaugeMatrixC,gaugeScale]
    ring
  rw [h₂, zero_mul, add_zero]
  have h := markerValues_ordered φ
  exact matrixMarker_equation _ _ _ (sin_turn_pos (h.1.trans h.2.1) h.2.2).ne'

private def projectiveRotation (θ : UnitCircle) : ProjectiveGroup := (projectiveIdentity.1,θ)

private theorem projectivePoint_rotation (θ x : UnitCircle) :
    projectivePoint (projectiveRotation θ) x = θ+x := by
  unfold projectivePoint
  change θ + x - ((Real.arctan ((1-star (0 : ℂ)*(x.toCircle : ℂ)).im /
    (1-star (0 : ℂ)*(x.toCircle : ℂ)).re) / Real.pi : ℝ) : UnitCircle) = _
  simp

def projectiveGauge (φ : CircleDiffeomorphism) : ProjectiveGroup :=
  projectiveProduct (projectiveRotation φ.1) (gaugeMatrix φ)

theorem continuous_projectiveGauge : Continuous projectiveGauge := by
  have hRot : Continuous projectiveRotation := continuous_const.prodMk continuous_id
  exact continuous_projectiveProduct.comp₂ (hRot.comp continuous_fst) continuous_gaugeMatrix

theorem projectiveGauge_markers (φ : CircleDiffeomorphism) :
    projectivePoint (projectiveGauge φ) 0 = circleValue φ 0 ∧
      projectivePoint (projectiveGauge φ) ((firstCircleMarker : ℝ) : UnitCircle) =
        circleValue φ firstCircleMarker ∧
      projectivePoint (projectiveGauge φ) ((secondCircleMarker : ℝ) : UnitCircle) =
        circleValue φ secondCircleMarker := by
  simp only [projectiveGauge, projectivePoint_product, gaugeMatrix_zero, gaugeMatrix_first,
    gaugeMatrix_second, projectivePoint_rotation, add_zero, circleValue_zero]
  exact ⟨trivial, rfl, rfl⟩

private theorem projectiveGauge_eq_of_markers {φ : CircleDiffeomorphism} {g : ProjectiveGroup}
    (h₀ : projectivePoint g 0 = circleValue φ 0)
    (h₁ : projectivePoint g ((firstCircleMarker : ℝ) : UnitCircle) = circleValue φ firstCircleMarker)
    (h₂ : projectivePoint g ((secondCircleMarker : ℝ) : UnitCircle) = circleValue φ secondCircleMarker) :
    projectiveGauge φ = g := by
  obtain ⟨h01,h02,h12⟩ := circle_markers_distinct
  obtain ⟨h₀',h₁',h₂'⟩ := projectiveGauge_markers φ
  exact projectiveGroup_eq_of_three_points h01 h02 h12 (h₀'.trans h₀.symm) (h₁'.trans h₁.symm)
    (h₂'.trans h₂.symm)

def projectiveSlice (φ : CircleDiffeomorphism) : CircleGaugeSlice := by
  let g := projectiveGauge φ
  have h (t : unitInterval) (w : UnitCircle) (ht : projectivePoint g w = circleValue φ t) :
      circleValue (projectivePostcompose (projectiveInverse g) φ) t = w := by
    rw [projectivePostcompose_value, ← ht, ← projectivePoint_product, (projectiveProduct_inverse g).1,
      projectivePoint_identity]
  obtain ⟨h₀,h₁,h₂⟩ := projectiveGauge_markers φ
  exact ⟨projectivePostcompose (projectiveInverse g) φ,h 0 0 h₀,h _ _ h₁,h _ _ h₂⟩

theorem continuous_projectiveSlice : Continuous projectiveSlice := by
  apply Continuous.subtype_mk
  change Continuous fun φ => projectivePostcompose (projectiveInverse (projectiveGauge φ)) φ
  exact continuous_projectivePostcompose.comp₂
    (continuous_projectiveInverse.comp continuous_projectiveGauge) continuous_id

def projectiveGaugeHomeomorph : ProjectiveGroup × CircleGaugeSlice ≃ₜ CircleDiffeomorphism where
  toFun := fun p => projectivePostcompose p.1 p.2.val
  invFun := fun φ => (projectiveGauge φ, projectiveSlice φ)
  left_inv := by
    rintro ⟨g, ⟨φ,h₀,h₁,h₂⟩⟩
    have hG : projectiveGauge (projectivePostcompose g φ) = g := by
      apply projectiveGauge_eq_of_markers
      · rw [projectivePostcompose_value,h₀]
      · rw [projectivePostcompose_value,h₁]
      · rw [projectivePostcompose_value,h₂]
    apply Prod.ext hG
    apply Subtype.ext
    change projectivePostcompose (projectiveInverse (projectiveGauge (projectivePostcompose g φ)))
      (projectivePostcompose g φ) = φ
    rw [hG, ← projectivePostcompose_product, (projectiveProduct_inverse g).1,
      projectivePostcompose_identity]
  right_inv := by
    intro φ
    change projectivePostcompose (projectiveGauge φ)
      (projectivePostcompose (projectiveInverse (projectiveGauge φ)) φ) = φ
    rw [← projectivePostcompose_product, (projectiveProduct_inverse _).2, projectivePostcompose_identity]
  continuous_toFun :=
    continuous_projectivePostcompose.comp₂ continuous_fst
      (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := continuous_projectiveGauge.prodMk continuous_projectiveSlice

theorem projectiveCircleAction : ProjectiveCircleAction := by
  refine ⟨projectiveGroup_representsMatrix, fun _ _ _ _ => existsUnique_projectiveOfMatrix,
    projectiveProduct_assoc, ?_, continuous_projectiveProduct, continuous_projectiveInverse,
    projectivePoint_product, projectivePostcompose_identity, projectivePostcompose_product,
    projectivePostcompose_value, projectivePostcompose_derivative, continuous_projectivePostcompose,
    projectiveOrbit_eq_iff, ⟨projectiveGaugeHomeomorph,fun _ => rfl⟩⟩
  intro g
  exact ⟨(projectiveProduct_identity g).1,(projectiveProduct_identity g).2,
    (projectiveProduct_inverse g).1,(projectiveProduct_inverse g).2⟩

end KPZJT.Geometry
