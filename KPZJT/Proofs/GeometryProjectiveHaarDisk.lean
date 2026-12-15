import KPZJT.Proofs.GeometryProjectiveGroup
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.RingTheory.Complex
import Mathlib.Topology.Algebra.Module.Determinant

noncomputable section

open Set MeasureTheory Filter
open scoped ComplexConjugate ENNReal

namespace KPZJT.Geometry

theorem projectiveMap_disk_norm (g : ProjectiveGroup) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    1-‖projectiveMap g w‖^2 =
      (1-‖g.1.val‖^2)*(1-‖w‖^2)/‖1-star g.1.val*w‖^2 := by
  have hd := norm_ne_zero_iff.mpr (diskDenominator_ne_zero g hw)
  have h := disk_mobius_norm_difference g.1.val w
  simp only [Complex.normSq_eq_norm_sq] at h
  unfold projectiveMap
  change 1 - ‖(g.2.toCircle : ℂ) * (w-g.1.val) / (1-star g.1.val*w)‖^2 = _
  rw [norm_div,norm_mul,Circle.norm_coe,one_mul,div_pow,one_sub_div (pow_ne_zero _ hd),h]

theorem projectiveMap_norm_lt_one (g : ProjectiveGroup) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖projectiveMap g w‖ < 1 := by
  have h (z : ℂ) (hz : ‖z‖ < 1) : 0 < 1-‖z‖^2 := by
    apply sub_pos.mpr
    simpa only [one_pow] using (pow_lt_pow_left₀ hz (norm_nonneg _) (by norm_num : 2 ≠ 0))
  have hp : 0 < 1-‖projectiveMap g w‖^2 := by
    rw [projectiveMap_disk_norm g w hw.le]
    exact div_pos (mul_pos (h _ g.1.property) (h _ hw))
      (pow_pos (norm_pos_iff.mpr (diskDenominator_ne_zero g hw.le)) _)
  by_contra! hcontra
  have := pow_le_pow_left₀ zero_le_one hcontra (2 : ℕ)
  linarith

private theorem projectiveMap_hasDerivAt (g : ProjectiveGroup) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    HasDerivAt (projectiveMap g)
      ((g.2.toCircle : ℂ) * (1-(‖g.1.val‖^2 : ℝ)) / (1-star g.1.val*w)^2) w := by
  let z := g.1.val
  let a : ℂ := g.2.toCircle
  have hNum := ((hasDerivAt_id w).sub_const z).const_mul a
  have hDen := (hasDerivAt_const w (1 : ℂ)).sub ((hasDerivAt_id w).const_mul (star z))
  have h := hNum.div hDen (diskDenominator_ne_zero g hw)
  convert h using 1
  · rfl
  change a*(1-(↑(‖z‖^2) : ℂ))/(1-star z*w)^2 =
    ((a*1)*(1-star z*w) - a*(w-z)*(0-star z*1))/(1-star z*w)^2
  congr 1
  rw [← Complex.normSq_eq_norm_sq, show (↑(Complex.normSq z) : ℂ) = z * conj z from
    Complex.mul_conj z |>.symm]
  rw [← Complex.star_def]
  ring

private def diskDerivative (g : ProjectiveGroup) (w : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.toSpanSingleton ℂ
    ((g.2.toCircle : ℂ) * (1-(‖g.1.val‖^2 : ℝ)) / (1-star g.1.val*w)^2)).restrictScalars ℝ

private theorem diskDerivative_hasFDerivAt (g : ProjectiveGroup) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    HasFDerivAt (projectiveMap g) (diskDerivative g w) w :=
  (projectiveMap_hasDerivAt g w hw).hasFDerivAt.restrictScalars ℝ

private theorem diskDerivative_det (g : ProjectiveGroup) (w : ℂ) :
    (diskDerivative g w).det =
      (1-‖g.1.val‖^2)^2/‖1-star g.1.val*w‖^4 := by
  let b := (g.2.toCircle : ℂ) * (1-(‖g.1.val‖^2 : ℝ)) / (1-star g.1.val*w)^2
  change LinearMap.det ((ContinuousLinearMap.toSpanSingleton ℂ b).toLinearMap.restrictScalars ℝ) = _
  rw [LinearMap.det_restrictScalars, show (ContinuousLinearMap.toSpanSingleton ℂ b).toLinearMap.det = b
    from ContinuousLinearMap.det_toSpanSingleton b, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
  dsimp only [b]
  rw [norm_div, norm_mul, Circle.norm_coe, one_mul, norm_pow, div_pow, ← pow_mul,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs,sq_abs]

def diskMap (g : ProjectiveGroup) (z : UnitDisk) : UnitDisk :=
  ⟨projectiveMap g z.val, projectiveMap_norm_lt_one g z.property⟩

theorem continuous_diskMap (g : ProjectiveGroup) : Continuous (diskMap g) := by
  have h : Continuous (fun z : UnitDisk => z.val) := continuous_subtype_val
  apply Continuous.subtype_mk
  change Continuous (fun z : UnitDisk => (g.2.toCircle : ℂ) * (z.val-g.1.val) /
    (1-star g.1.val*z.val))
  exact (continuous_const.mul (h.sub continuous_const)).div
    (continuous_const.sub (continuous_const.mul h)) (fun x => diskDenominator_ne_zero g x.property.le)

theorem diskMap_inverse (g : ProjectiveGroup) (z : UnitDisk) :
    diskMap (projectiveInverse g) (diskMap g z) = z := by
  apply Subtype.ext
  change projectiveMap (projectiveInverse g) (projectiveMap g z.val) = _
  rw [← projectiveMap_product _ _ z.property.le, (projectiveProduct_inverse g).1, projectiveMap_identity]

theorem diskMap_inverse' (g : ProjectiveGroup) (z : UnitDisk) :
    diskMap g (diskMap (projectiveInverse g) z) = z := by
  apply Subtype.ext
  change projectiveMap g (projectiveMap (projectiveInverse g) z.val) = _
  rw [← projectiveMap_product _ _ z.property.le, (projectiveProduct_inverse g).2, projectiveMap_identity]

private theorem unitDisk_eq_ball : {z : ℂ | ‖z‖ < 1} = Metric.ball 0 1 := by
  ext z
  simp

private theorem measurable_unitDisk : MeasurableSet {z : ℂ | ‖z‖ < 1} :=
  unitDisk_eq_ball.symm ▸ Metric.isOpen_ball.measurableSet

def diskWeight (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (2 / (Real.pi * (1-‖z‖^2)^2))

def projectiveDiskHaar : Measure UnitDisk :=
  (volume.comap Subtype.val).withDensity (fun z => diskWeight z.val)

private theorem diskHaar_eq_lintegral (E : Set UnitDisk) (h : MeasurableSet E) :
    projectiveDiskHaar E = ∫⁻ z in Subtype.val '' E, diskWeight z := by
  rw [projectiveDiskHaar,withDensity_apply _ h]
  exact setLIntegral_subtype measurable_unitDisk E diskWeight

instance projectiveDiskHaar_openPos : projectiveDiskHaar.IsOpenPosMeasure where
  open_pos E hE hne := by
    apply ne_of_gt
    rw [diskHaar_eq_lintegral _ hE.measurableSet]
    have hEmb : IsOpen {z : ℂ | ‖z‖ < 1} := unitDisk_eq_ball.symm ▸ Metric.isOpen_ball
    have hOpen : IsOpen (Subtype.val '' E) := hEmb.isOpenEmbedding_subtypeVal.isOpenMap E hE
    have hm : Measurable diskWeight := by unfold diskWeight; fun_prop
    rw [setLIntegral_pos_iff hm]
    apply (hOpen.measure_pos volume (hne.image Subtype.val)).trans_le (measure_mono ?_)
    intro z hz
    rcases hz with ⟨w,hw,rfl⟩
    refine ⟨?_,⟨w,hw,rfl⟩⟩
    change diskWeight w.val ≠ 0
    have h := pow_lt_pow_left₀ w.property (norm_nonneg _) (by norm_num : 2 ≠ 0)
    have hR : 0 < 1 - ‖w.val‖ ^ 2 := by simpa using sub_pos.mpr h
    exact (ENNReal.ofReal_pos.mpr (div_pos two_pos (mul_pos Real.pi_pos (pow_pos hR _)))).ne'

private theorem diskWeight_transform (g : ProjectiveGroup) {w : ℂ} (hw : ‖w‖ < 1) :
    ENNReal.ofReal |(diskDerivative g w).det| * diskWeight (projectiveMap g w) = diskWeight w := by
  have hden := norm_pos_iff.mpr (diskDenominator_ne_zero g hw.le)
  have hg : ‖g.1.val‖^2 < 1 := by
    simpa only [one_pow] using pow_lt_pow_left₀ g.1.property (norm_nonneg _) (by norm_num : 2 ≠ 0)
  have hw' : ‖w‖^2 < 1 := by
    simpa only [one_pow] using pow_lt_pow_left₀ hw (norm_nonneg _) (by norm_num : 2 ≠ 0)
  rw [diskWeight,diskWeight,diskDerivative_det,abs_of_nonneg (by positivity),
    ← ENNReal.ofReal_mul (by positivity),projectiveMap_disk_norm g w hw.le]
  congr 1
  field_simp [hden.ne',Real.pi_ne_zero,(sub_pos.mpr hg).ne',(sub_pos.mpr hw').ne']

theorem projectiveDiskHaar_map (g : ProjectiveGroup) :
    projectiveDiskHaar.map (diskMap g) = projectiveDiskHaar := by
  ext E hE
  have hmeas := (continuous_diskMap g).measurable
  let F := diskMap g ⁻¹' E
  have hF : MeasurableSet F := hmeas hE
  rw [Measure.map_apply hmeas hE, diskHaar_eq_lintegral F hF, diskHaar_eq_lintegral E hE]
  have hSet : Subtype.val '' E = projectiveMap g '' (Subtype.val '' F) := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨(diskMap (projectiveInverse g) w).val, ⟨_,?_,rfl⟩, ?_⟩
      · show diskMap g (diskMap (projectiveInverse g) w) ∈ E
        rwa [diskMap_inverse']
      · exact congrArg Subtype.val (diskMap_inverse' g w)
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨diskMap g w, hw, rfl⟩
  have hEmb := MeasurableEmbedding.subtype_coe measurable_unitDisk
  rw [hSet]
  symm
  refine (lintegral_image_eq_lintegral_abs_det_fderiv_mul (f := projectiveMap g)
    (f' := diskDerivative g) volume (hEmb.measurableSet_image.2 hF) ?_ ?_ diskWeight).trans ?_
  · rintro _ ⟨w,hw,rfl⟩
    exact (diskDerivative_hasFDerivAt g _ w.property.le).hasFDerivWithinAt
  · rintro _ ⟨w,hw,rfl⟩ _ ⟨z,hz,rfl⟩ h
    have h' : diskMap g w = diskMap g z := Subtype.ext h
    exact congrArg Subtype.val ((diskMap_inverse g w).symm.trans
      ((congrArg (diskMap (projectiveInverse g)) h').trans (diskMap_inverse g z)))
  · exact (setLIntegral_congr_fun (hEmb.measurableSet_image.2 hF)
      (fun _ ⟨w,_,hw⟩ => hw ▸ diskWeight_transform g w.property))

abbrev HaarRadius := Ico (0 : ℝ) 1

def radialWeight (r : ℝ) : ℝ≥0∞ := ENNReal.ofReal (4*r/(1-r^2)^2)

def radialHaar : Measure HaarRadius :=
  (volume.comap Subtype.val).withDensity fun r => radialWeight r.val

def diskRadius (z : UnitDisk) : HaarRadius := ⟨‖z.val‖,norm_nonneg _,z.property⟩

theorem continuous_diskRadius : Continuous diskRadius :=
  (continuous_subtype_val.norm : Continuous (fun z : UnitDisk => ‖z.val‖)).subtype_mk _

private theorem radialHaar_eq_lintegral (E : Set HaarRadius) (hE : MeasurableSet E) :
    radialHaar E = ∫⁻ r in Subtype.val '' E, radialWeight r := by
  rw [radialHaar,withDensity_apply _ hE]
  exact setLIntegral_subtype measurableSet_Ico E radialWeight

private theorem volume_angle_interval : volume (Ioo (-Real.pi) Real.pi) = ENNReal.ofReal (2*Real.pi) := by
  rw [Real.volume_Ioo]
  congr 1
  ring

set_option maxHeartbeats 800000 in
theorem projectiveDiskHaar_map_radius : projectiveDiskHaar.map diskRadius = radialHaar := by
  ext E hE
  let A : Set ℝ := Subtype.val '' E
  let F : Set UnitDisk := diskRadius ⁻¹' E
  let H : Set ℂ := Subtype.val '' F
  have hm : Measurable diskRadius := continuous_diskRadius.measurable
  have hA : MeasurableSet A := (MeasurableEmbedding.subtype_coe measurableSet_Ico).measurableSet_image.2 hE
  have hF : MeasurableSet F := hm hE
  have hH : MeasurableSet H := (MeasurableEmbedding.subtype_coe measurable_unitDisk).measurableSet_image.2 hF
  have hMem (z : ℂ) : z ∈ H ↔ ‖z‖ ∈ A := by
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨diskRadius w,hw,rfl⟩
    · rintro ⟨r,hr,hrz⟩
      have hz : ‖z‖ < 1 := hrz ▸ r.property.2
      refine ⟨⟨z,hz⟩,?_,rfl⟩
      change diskRadius ⟨z,hz⟩ ∈ E
      rwa [show diskRadius ⟨z,hz⟩ = r from Subtype.ext hrz.symm]
  have hAInterval : A ⊆ Ico 0 1 := fun _ ⟨r,_,hr⟩ => hr ▸ r.property
  let j : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (2 / (Real.pi*(1-r^2)^2))
  let k : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal r * A.indicator j r
  have hJ : Measurable j := by unfold j; fun_prop
  have hK : Measurable k := measurable_id.ennreal_ofReal.mul (hJ.indicator hA)
  rw [Measure.map_apply hm hE, diskHaar_eq_lintegral F hF, radialHaar_eq_lintegral E hE]
  change (∫⁻ z in H, diskWeight z) = ∫⁻ r in A, radialWeight r
  rw [← lintegral_indicator hH, ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
  have hPolar : (∫⁻ p : ℝ × ℝ in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 • H.indicator diskWeight (Complex.polarCoord.symm p)) =
      ∫⁻ p : ℝ × ℝ in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi, k p.1 := by
    apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    have hp₀ : 0 ≤ p.1 := hp.1.le
    have hNorm : ‖Complex.polarCoord.symm p‖ = p.1 := by rw [Complex.norm_polarCoord_symm,abs_of_nonneg hp₀]
    have hTest : Complex.polarCoord.symm p ∈ H ↔ p.1 ∈ A := (hMem _).trans (hNorm ▸ Iff.rfl)
    change ENNReal.ofReal p.1 • H.indicator diskWeight (Complex.polarCoord.symm p) = k p.1
    simp only [k]
    by_cases ha : p.1 ∈ A
    · rw [indicator_of_mem (hTest.mpr ha),indicator_of_mem ha,smul_eq_mul,diskWeight,hNorm]
    · simp only [indicator_of_notMem (mt hTest.mp ha),indicator_of_notMem ha,smul_eq_mul,mul_zero]
  rw [hPolar]
  change (∫⁻ p : ℝ × ℝ in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi,
      k p.1 ∂((volume : Measure ℝ).prod volume)) = _
  have hK' : Measurable (fun p : ℝ × ℝ => k p.1) := hK.comp measurable_fst
  rw [← Measure.prod_restrict, lintegral_prod _ hK'.aemeasurable]
  simp only [lintegral_const,Measure.restrict_apply_univ,volume_angle_interval]
  have hScale : (∫⁻ r in Ioi (0 : ℝ), k r * ENNReal.ofReal (2 * Real.pi)) =
      ∫⁻ r in Ioi (0 : ℝ), A.indicator radialWeight r := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change k r * ENNReal.ofReal (2*Real.pi) = A.indicator radialWeight r
    simp only [k]
    by_cases hAr : r ∈ A
    · simp only [indicator_of_mem hAr,j,radialWeight]
      have hp : 0 ≤ r * (2 / (Real.pi * (1-r^2)^2)) :=
        mul_nonneg hr.le (div_nonneg (by norm_num) (mul_nonneg Real.pi_pos.le (sq_nonneg _)))
      rw [← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul hp]
      congr 1
      have hLt : r < 1 := (hAInterval hAr).2
      have hDen : 1-r^2 ≠ 0 := by
        nlinarith [mul_pos (sub_pos.mpr hLt) (show 0 < 1 + r by linarith [(mem_Ioi.mp hr).le])]
      field_simp [Real.pi_ne_zero,hDen]
      ring
    · rw [indicator_of_notMem hAr,indicator_of_notMem hAr,mul_zero,zero_mul]
  rw [hScale,lintegral_indicator hA, Measure.restrict_restrict hA]
  have hSub : A \ Ioi (0 : ℝ) ⊆ {(0 : ℝ)} := by
    intro r hr
    exact mem_singleton_iff.mpr (le_antisymm (le_of_not_gt hr.2) (hAInterval hr.1).1)
  have hNull : volume (A \ Ioi (0 : ℝ)) = 0 := measure_mono_null hSub (measure_singleton 0)
  apply setLIntegral_congr
  have hAE : ∀ᵐ r ∂(volume : Measure ℝ), r ∉ A \ Ioi (0 : ℝ) := by
    rw [ae_iff]
    change volume {r : ℝ | ¬ (r ∉ A \ Ioi (0 : ℝ))} = 0
    have hEq : {r : ℝ | ¬ (r ∉ A \ Ioi (0 : ℝ))} = A \ Ioi (0 : ℝ) := by
      ext r
      simp
    rwa [hEq]
  filter_upwards [hAE] with r hr
  exact ⟨fun h => h.1, fun h => ⟨h,not_not.mp (fun hn => hr ⟨h,hn⟩)⟩⟩

end KPZJT.Geometry
