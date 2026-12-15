import KPZJT.Proofs.GeometryProjectiveHaarDisk

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal ComplexConjugate

namespace KPZJT.Geometry

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private instance uniformRotation_prob : IsProbabilityMeasure uniformRotation := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 1))
  infer_instance

private instance uniformRotation_haar : uniformRotation.IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure (AddCircle.haarAddCircle (T := 1))
  infer_instance

def polarDisk (p : HaarRadius × UnitCircle) : UnitDisk :=
  ⟨(p.1.val : ℂ) * (p.2.toCircle : ℂ), by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p.1.property.1,Circle.norm_coe,mul_one]
    exact p.1.property.2⟩

theorem polarDisk_radius (p : HaarRadius × UnitCircle) : diskRadius (polarDisk p) = p.1 := by
  apply Subtype.ext
  change ‖(p.1.val : ℂ) * (p.2.toCircle : ℂ)‖ = p.1.val
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p.1.property.1,Circle.norm_coe,mul_one]

theorem continuous_polarDisk : Continuous polarDisk := by
  apply Continuous.subtype_mk
  change Continuous (fun p : HaarRadius × UnitCircle => (p.1.val : ℂ) * (p.2.toCircle : ℂ))
  exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_snd))

private def polarGroup (p : HaarRadius × UnitCircle × UnitCircle) : ProjectiveGroup :=
  (polarDisk (p.1,p.2.1),p.2.2)

private theorem continuous_polarGroup : Continuous polarGroup := by
  apply Continuous.prodMk
  · exact continuous_polarDisk.comp₂ continuous_fst (continuous_fst.comp continuous_snd)
  · exact continuous_snd.comp continuous_snd

private theorem projectiveHaar_eq_polarGroup :
    projectiveHaar = (radialHaar.prod (uniformRotation.prod uniformRotation)).map polarGroup := rfl

theorem projectiveHaar_map_radius :
    projectiveHaar.map (fun g => diskRadius g.1) = radialHaar := by
  have hm : Measurable (fun g : ProjectiveGroup => diskRadius g.1) :=
    (continuous_diskRadius.comp continuous_fst).measurable
  rw [projectiveHaar_eq_polarGroup,Measure.map_map hm
    continuous_polarGroup.measurable]
  have hEq : (fun g : ProjectiveGroup => diskRadius g.1) ∘ polarGroup =
      (Prod.fst : HaarRadius × UnitCircle × UnitCircle → HaarRadius) := by
    funext p
    exact polarDisk_radius _
  rw [hEq, Measure.map_fst_prod,measure_univ,one_smul]

theorem projectiveDiskHaar_sigmaFinite : SigmaFinite projectiveDiskHaar := by
  let r (n : ℕ) : ℝ := 1-1/(n+1)
  have h₀ (n : ℕ) : 0 ≤ r n := by
    dsimp only [r]
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have h₁ (n : ℕ) : r n < 1 := by
    dsimp only [r]
    linarith [show 0 < 1 / ((n : ℝ)+1) by positivity]
  let S (t : ℝ) : Set HaarRadius := {s | s.val ≤ t}
  have hS (t : ℝ) : MeasurableSet (S t) := measurableSet_le measurable_subtype_coe measurable_const
  have hm : Measurable (fun g : ProjectiveGroup => diskRadius g.1) :=
    (continuous_diskRadius.comp continuous_fst).measurable
  let ball (n : ℕ) : Set UnitDisk := diskRadius ⁻¹' S (r n)
  refine Measure.sigmaFinite_of_countable (countable_range ball) ?_ ?_
  · rintro _ ⟨n,rfl⟩
    change projectiveDiskHaar (diskRadius ⁻¹' S (r n)) < ∞
    rw [← Measure.map_apply continuous_diskRadius.measurable (hS _), projectiveDiskHaar_map_radius,
      ← projectiveHaar_map_radius,Measure.map_apply hm (hS _)]
    change projectiveHaar {g | ‖g.1.val‖ ≤ r n} < ∞
    rw [projectiveHaar_subdisk _ (h₀ n) (h₁ n)]
    exact ENNReal.ofReal_lt_top
  · apply eq_univ_of_forall
    intro z
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr z.property)
    exact mem_sUnion.mpr ⟨ball n,mem_range_self n,show ‖z.val‖ ≤ r n from by
      dsimp only [r]; linarith⟩

def diskRotation (θ : UnitCircle) : UnitDisk → UnitDisk :=
  diskMap (projectiveIdentity.1,θ)

theorem diskRotation_val (θ : UnitCircle) (z : UnitDisk) :
    (diskRotation θ z).val = (θ.toCircle : ℂ)*z.val := by
  change (θ.toCircle : ℂ)*(z.val-0)/(1-star (0 : ℂ)*z.val) = _
  simp

theorem continuous_diskRotation :
    Continuous (fun p : UnitCircle × UnitDisk => diskRotation p.1 p.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun p : UnitCircle × UnitDisk => (diskRotation p.1 p.2).val)
  simp only [diskRotation_val]
  exact (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_fst)).mul
    (continuous_subtype_val.comp continuous_snd)

theorem diskRotation_preserving (θ : UnitCircle) :
    MeasurePreserving (diskRotation θ) projectiveDiskHaar projectiveDiskHaar :=
  ⟨(continuous_diskMap _).measurable, projectiveDiskHaar_map _⟩

private theorem exists_disk_polar (z : UnitDisk) : ∃ θ : UnitCircle, polarDisk (diskRadius z,θ) = z := by
  by_cases h : z.val = 0
  · refine ⟨0,Subtype.ext ?_⟩
    change (↑‖z.val‖ : ℂ)*(AddCircle.toCircle (0 : UnitCircle) : ℂ) = z.val
    simp [h]
  · have hNorm : ‖z.val / (‖z.val‖ : ℂ)‖ = 1 := by
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h)]
    let w : Circle := ⟨z.val/(‖z.val‖ : ℂ), mem_sphere_zero_iff_norm.mpr hNorm⟩
    obtain ⟨θ,hθ⟩ := (AddCircle.homeomorphCircle (T := 1) one_ne_zero).surjective w
    rw [AddCircle.homeomorphCircle_apply] at hθ
    refine ⟨θ,Subtype.ext ?_⟩
    change (↑‖z.val‖ : ℂ)*(θ.toCircle : ℂ) = z.val
    rw [hθ,mul_div_cancel₀ _]
    exact_mod_cast norm_ne_zero_iff.mpr h

private theorem diskRotation_polarDisk (θ : UnitCircle) (p : HaarRadius × UnitCircle) :
    diskRotation θ (polarDisk p) = polarDisk (p.1,θ+p.2) := by
  apply Subtype.ext
  rw [diskRotation_val]
  change (θ.toCircle : ℂ) * ((p.1.val : ℂ)*(p.2.toCircle : ℂ)) =
    (p.1.val : ℂ)*((AddCircle.toCircle (θ+p.2)) : ℂ)
  rw [AddCircle.toCircle_add,Circle.coe_mul]
  ring

private theorem lintegral_diskRotation_as_polar (f : UnitDisk → ℝ≥0∞) (hf : Measurable f) (z : UnitDisk) :
    (∫⁻ θ, f (diskRotation θ z) ∂uniformRotation) =
      ∫⁻ θ, f (polarDisk (diskRadius z,θ)) ∂uniformRotation := by
  obtain ⟨θ₀,hθ₀⟩ := exists_disk_polar z
  have hEq (θ : UnitCircle) :
      diskRotation θ z = polarDisk (diskRadius z,θ+θ₀) := by
    rw [← hθ₀,diskRotation_polarDisk,polarDisk_radius]
  simp_rw [hEq]
  exact (measurePreserving_add_right uniformRotation θ₀).lintegral_comp
    ((hf.comp (continuous_polarDisk.comp₂ continuous_const continuous_id).measurable))

theorem radialHaar_map_polarDisk :
    (radialHaar.prod uniformRotation).map polarDisk = projectiveDiskHaar := by
  letI : SigmaFinite projectiveDiskHaar := projectiveDiskHaar_sigmaFinite
  refine Measure.ext_of_lintegral _ (fun f hf => ?_)
  let F := fun p : UnitDisk × UnitCircle => f (diskRotation p.2 p.1)
  have hF : Measurable F := hf.comp (continuous_diskRotation.comp₂ continuous_snd continuous_fst).measurable
  have hPolar : Measurable fun p : HaarRadius × UnitCircle => f (polarDisk p) :=
    hf.comp continuous_polarDisk.measurable
  have hRotation : (∫⁻ p, F p ∂(projectiveDiskHaar.prod uniformRotation)) = ∫⁻ z, f z ∂projectiveDiskHaar := by
    rw [lintegral_prod_symm _ hF.aemeasurable]
    simp only [F]
    simp_rw [(diskRotation_preserving _).lintegral_comp hf, lintegral_const,measure_univ,mul_one]
  rw [lintegral_map hf continuous_polarDisk.measurable, lintegral_prod _ hPolar.aemeasurable,
    ← hRotation, lintegral_prod _ hF.aemeasurable]
  simp_rw [F,lintegral_diskRotation_as_polar f hf]
  rw [← projectiveDiskHaar_map_radius, lintegral_map hPolar.lintegral_prod_right' continuous_diskRadius.measurable]

theorem projectiveHaar_eq_prod :
    projectiveHaar = projectiveDiskHaar.prod uniformRotation := by
  haveI : SigmaFinite radialHaar := by
    let r (n : ℕ) : ℝ := 1-1/(n+1)
    let S (n : ℕ) : Set HaarRadius := {s | s.val ≤ r n}
    have hS (n : ℕ) : MeasurableSet (S n) := measurableSet_le measurable_subtype_coe measurable_const
    have hm : Measurable (fun g : ProjectiveGroup => diskRadius g.1) :=
      (continuous_diskRadius.comp continuous_fst).measurable
    refine Measure.sigmaFinite_of_countable (countable_range S) ?_ ?_
    · rintro _ ⟨n,rfl⟩
      have h₀ : 0 ≤ r n := by
        dsimp only [r]
        exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      have h₁ : r n < 1 := by
        dsimp only [r]
        linarith [show 0 < 1 / ((n : ℝ)+1) by positivity]
      rw [← projectiveHaar_map_radius,Measure.map_apply hm (hS n)]
      change projectiveHaar {g | ‖g.1.val‖ ≤ r n} < ∞
      rw [projectiveHaar_subdisk _ h₀ h₁]
      exact ENNReal.ofReal_lt_top
    · apply eq_univ_of_forall
      intro z
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr z.property.2)
      exact mem_sUnion.mpr ⟨S n,mem_range_self n,show z.val ≤ r n from by
        dsimp only [r]; linarith⟩
  let e : (HaarRadius × UnitCircle) × UnitCircle ≃ᵐ HaarRadius × UnitCircle × UnitCircle :=
    MeasurableEquiv.prodAssoc
  rw [projectiveHaar_eq_polarGroup, ← Measure.prodAssoc_prod,
    Measure.map_map continuous_polarGroup.measurable e.measurable]
  change (((radialHaar.prod uniformRotation).prod uniformRotation).map
    (Prod.map polarDisk id)) = _
  rw [← Measure.map_prod_map _ _ continuous_polarDisk.measurable measurable_id, Measure.map_id,
    radialHaar_map_polarDisk]

instance projectiveHaar_openPos : projectiveHaar.IsOpenPosMeasure := by
  rw [projectiveHaar_eq_prod]
  infer_instance

theorem projectiveHaar_map_right (h : ProjectiveGroup) :
    projectiveHaar.map (fun g => projectiveProduct g h) = projectiveHaar := by
  let T := fun g : ProjectiveGroup => projectiveProduct g h
  let d : UnitDisk → UnitDisk := diskMap (projectiveInverse h)
  let a : UnitDisk → UnitCircle := fun z => (projectiveProduct (z,0) h).2
  have hT : Measurable T := (continuous_projectiveProduct.comp₂ continuous_id continuous_const).measurable
  have hθ : ∀ z θ, T (z,θ) = (d z, θ+a z) := by
    intro z θ
    exact Prod.ext (Subtype.ext (projectiveProduct_disk_right (z,θ) h))
      (projectiveProduct_angle_right (z,θ) h)
  have hPres : MeasurePreserving d projectiveDiskHaar projectiveDiskHaar :=
    ⟨(continuous_diskMap _).measurable, projectiveDiskHaar_map _⟩
  rw [projectiveHaar_eq_prod]
  refine Measure.ext_of_lintegral _ (fun f hf => ?_)
  rw [lintegral_map hf hT]
  have hPair : Measurable (fun p : UnitDisk × UnitCircle => f (T p)) := hf.comp hT
  rw [lintegral_prod _ hPair.aemeasurable, lintegral_prod _ hf.aemeasurable]
  simp_rw [hθ]
  have hFiber (z : UnitDisk) :
      (∫⁻ θ, f (d z, θ+a z) ∂uniformRotation) = ∫⁻ θ, f (d z,θ) ∂uniformRotation :=
    (measurePreserving_add_right uniformRotation (a z)).lintegral_comp
      (hf.comp (measurable_const.prodMk measurable_id))
  simp_rw [hFiber]
  exact hPres.lintegral_comp hf.lintegral_prod_right'

theorem projectiveHaar_map_inverse :
    projectiveHaar.map projectiveInverse = projectiveHaar := by
  letI : SigmaFinite projectiveDiskHaar := projectiveDiskHaar_sigmaFinite
  have hCoord (z : UnitDisk) (θ : UnitCircle) :
      projectiveInverse (z,θ) = (diskRotation (θ + ((1/2 : ℝ) : UnitCircle)) z,-θ) := by
    apply Prod.ext
    · apply Subtype.ext
      rw [diskRotation_val,AddCircle.toCircle_add,Circle.coe_mul]
      change -((θ.toCircle : ℂ)*z.val) =
        (θ.toCircle : ℂ)*(AddCircle.toCircle ((1/2 : ℝ) : UnitCircle) : ℂ)*z.val
      rw [addCircle_exp, show 2*Real.pi*(1/2) = Real.pi by ring, Complex.exp_pi_mul_I]
      ring
    · rfl
  rw [projectiveHaar_eq_prod]
  refine Measure.ext_of_lintegral _ (fun f hf => ?_)
  rw [lintegral_map hf continuous_projectiveInverse.measurable]
  have hPair : Measurable (fun p => f (projectiveInverse p)) := hf.comp continuous_projectiveInverse.measurable
  rw [lintegral_prod_symm _ hPair.aemeasurable, lintegral_prod_symm _ hf.aemeasurable]
  simp_rw [hCoord]
  have hFiber (θ : UnitCircle) :
      (∫⁻ z, f (diskRotation (θ + ((1/2 : ℝ) : UnitCircle)) z,-θ) ∂projectiveDiskHaar) =
        ∫⁻ z, f (z,-θ) ∂projectiveDiskHaar :=
    (diskRotation_preserving _).lintegral_comp (hf.comp (measurable_id.prodMk measurable_const))
  simp_rw [hFiber]
  exact (Measure.measurePreserving_neg uniformRotation).lintegral_comp hf.lintegral_prod_left'

local instance projectiveGroupOperations : Group ProjectiveGroup where
  mul := projectiveProduct
  one := projectiveIdentity
  inv := projectiveInverse
  mul_assoc := projectiveProduct_assoc
  one_mul g := (projectiveProduct_identity g).1
  mul_one g := (projectiveProduct_identity g).2
  inv_mul_cancel g := (projectiveProduct_inverse g).1

theorem projectiveHaar_map_left (h : ProjectiveGroup) :
    projectiveHaar.map (projectiveProduct h) = projectiveHaar := by
  let T := fun g : ProjectiveGroup => projectiveProduct g (projectiveInverse h)
  have hT : Measurable T := (continuous_projectiveProduct.comp₂ continuous_id continuous_const).measurable
  have hEq : projectiveProduct h = projectiveInverse ∘ T ∘ projectiveInverse := by
    funext g
    change h*g = (g⁻¹*h⁻¹)⁻¹
    simp
  rw [hEq, ← Measure.map_map continuous_projectiveInverse.measurable
    (hT.comp continuous_projectiveInverse.measurable),
    ← Measure.map_map hT continuous_projectiveInverse.measurable,
    projectiveHaar_map_inverse, projectiveHaar_map_right, projectiveHaar_map_inverse]

theorem normalizedProjectiveHaar : NormalizedProjectiveHaar :=
  ⟨projectiveHaar_sigmaFinite, fun g => ⟨projectiveHaar_map_left g,projectiveHaar_map_right g⟩,
    projectiveHaar_subdisk⟩

end KPZJT.Geometry
