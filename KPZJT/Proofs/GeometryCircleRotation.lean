import KPZJT.Proofs.GeometryCircleAssembly

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal

namespace KPZJT.Geometry

/-- A projective group element whose action is a circle rotation. -/
def projectiveRotation (θ : UnitCircle) : ProjectiveGroup := (projectiveIdentity.1, θ)

@[simp] theorem projectivePoint_rotation (θ x : UnitCircle) :
    projectivePoint (projectiveRotation θ) x = θ + x := by
  simp [projectivePoint, projectiveAngleShift, projectiveDenominator, projectiveRotation,
    projectiveIdentity]

@[simp] theorem projectivePostcompose_rotation (θ : UnitCircle) (φ : CircleDiffeomorphism) :
    projectivePostcompose (projectiveRotation θ) φ = (θ + φ.1, φ.2) := by
  apply Prod.ext (projectivePoint_rotation _ _)
  apply Subtype.ext
  ext t
  change (pinProfile (φ.2.val + projectiveLogCorrection (projectiveRotation θ) φ)).val t =
    φ.2.val t
  simp [pinProfile, projectiveLogCorrection, projectiveDenominator, projectiveRotation,
    projectiveIdentity, φ.2.property.1, φ.2.property.2]

/-- The rotation coordinate is Haar uniform, and the bridge enhancement depends on the
pinned logarithmic derivative alone. -/
theorem unquotientedSchwarzian_map_rotation (sig : ℝ) (θ : UnitCircle) :
    (unquotientedSchwarzian sig).map (projectivePostcompose (projectiveRotation θ)) =
      unquotientedSchwarzian sig := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let R : Profile × UnitCircle → Profile × UnitCircle := fun p => (p.1, θ + p.2)
  let ν := (bridgeLaw 1 sig 0).prod uniformRotation
  let w : Profile × UnitCircle → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (Real.exp (thermalCoefficient sig * circleEnergy (circleClock p)))
  have hR : Measurable R := by dsimp only [R]; fun_prop
  have hRot : uniformRotation.map (θ + ·) = uniformRotation :=
    Measure.IsAddLeftInvariant.map_add_left_eq_self θ
  have hRotate : Measurable ((θ + ·) : UnitCircle → UnitCircle) :=
    (continuous_const.add continuous_id).measurable
  have hRm : ν.map R = ν := by
    change (ν.map (Prod.map id (θ + ·))) = _
    unfold ν
    rw [← Measure.map_prod_map _ _ measurable_id hRotate,
      Measure.map_id,hRot]
  have hW : Measurable w := by
    let z : Profile → ℝ := fun η => circleEnergy (circleClock (η, (0 : UnitCircle)))
    have hZ : Continuous z := continuous_circleEnergy.comp
      (continuous_const.prodMk continuous_pinProfile)
    change Measurable (fun p : Profile × UnitCircle =>
      ENNReal.ofReal (Real.exp (thermalCoefficient sig * z p.1)))
    exact ((hZ.measurable.comp measurable_fst).const_mul _).exp.ennreal_ofReal
  have hWeq : w =ᵐ[ν] w ∘ R := ae_of_all _ fun p => rfl
  have hClock : Measurable circleClock :=
    (continuous_snd.prodMk (continuous_pinProfile.comp continuous_fst)).measurable
  have hComp : projectivePostcompose (projectiveRotation θ) ∘ circleClock = circleClock ∘ R := by
    funext p
    exact projectivePostcompose_rotation _ _
  have hP : Measurable (projectivePostcompose (projectiveRotation θ)) :=
    (continuous_projectivePostcompose.comp (continuous_const.prodMk continuous_id)).measurable
  unfold unquotientedSchwarzian
  change (_ • (ν.withDensity w).map circleClock).map _ = _
  rw [Measure.map_smul _ hP.aemeasurable, Measure.map_map hP hClock, hComp,
    ← Measure.map_map hClock hR, map_withDensity_of_ae_eq hR hW hWeq, hRm]

private theorem projectiveMap_rotation (θ : UnitCircle) (w : ℂ) :
    projectiveMap (projectiveRotation θ) w = (θ.toCircle : ℂ) * w := by
  change (θ.toCircle : ℂ) * (w - 0) / (1 - star (0 : ℂ) * w) = _
  simp

private theorem projectiveDilation_disk_param {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    ∃ (c : ℝ) (hc : 0 < c), (projectiveDilation c hc).1.val = (r : ℂ) := by
  let c := (1 + r) / (1 - r)
  have hc : 0 < c := div_pos (by linarith) (sub_pos.mpr hr₁)
  refine ⟨c, hc, ?_⟩
  change (((c - 1) / (c + 1) : ℝ) : ℂ) = (r : ℂ)
  congr 1
  dsimp only [c]
  field_simp [show 1 - r ≠ 0 from (sub_pos.mpr hr₁).ne']
  ring

set_option maxHeartbeats 550000 in
/-- Every disk projective map is a positive dilation between two rotations. -/
theorem projective_eq_rotation_dilation_rotation (g : ProjectiveGroup) :
    ∃ (θ ψ : UnitCircle) (c : ℝ) (hc : 0 < c), g = projectiveProduct (projectiveRotation θ)
      (projectiveProduct (projectiveDilation c hc) (projectiveRotation ψ)) := by
  let z := g.1.val
  let r := ‖z‖
  have hr : 0 ≤ r := norm_nonneg _
  have hr₁ : r < 1 := g.1.property
  obtain ⟨c, hc, hDisk⟩ := projectiveDilation_disk_param hr hr₁
  have hDir : ∃ u : UnitCircle, (r : ℂ) * (u.toCircle : ℂ) = z := by
    by_cases hz : z = 0
    · exact ⟨0, by simp [r,hz]⟩
    · have hRn : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      let q : Circle := ⟨z / (r : ℂ), by
        change z / (r : ℂ) ∈ Metric.sphere (0 : ℂ) 1
        rw [Metric.mem_sphere, dist_zero_right, norm_div, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hr,
          div_self (norm_ne_zero_iff.mpr hz)]⟩
      obtain ⟨u, hu⟩ := (AddCircle.homeomorphCircle one_ne_zero : UnitCircle ≃ₜ Circle).surjective q
      rw [AddCircle.homeomorphCircle_apply] at hu
      refine ⟨u, ?_⟩
      rw [hu]
      change (r : ℂ) * (z / (r : ℂ)) = z
      field_simp
  obtain ⟨u, hu⟩ := hDir
  let ζ : ℂ := u.toCircle
  let ρ : ℂ := g.2.toCircle
  have hζ : ζ * star ζ = 1 := by
    change (u.toCircle : ℂ) * star (u.toCircle : ℂ) = 1
    rw [Complex.star_def, Complex.mul_conj', Circle.norm_coe]
    norm_num
  have hUs : ((-u).toCircle : ℂ) = star ζ := by
    rw [AddCircle.toCircle_neg, Circle.coe_inv_eq_conj, Complex.star_def]
  have hUadd : ((g.2 + u).toCircle : ℂ) = ρ * ζ := by
    rw [AddCircle.toCircle_add, Circle.coe_mul]
  refine ⟨g.2 + u, -u, c, hc, ?_⟩
  apply projectiveGroup_ext
  intro w hw
  rw [projectiveMap_product _ _ hw, projectiveMap_product _ _ hw,
    projectiveMap_rotation, projectiveMap_rotation, hUs, hUadd]
  change ρ * (w - z) / (1 - star z * w) =
    (ρ * ζ) * (((0 : UnitCircle).toCircle : ℂ) * (star ζ * w - (projectiveDilation c hc).1.val) /
      (1 - star (projectiveDilation c hc).1.val * (star ζ * w)))
  simp only [AddCircle.toCircle_zero, Circle.coe_one, hDisk, ← hu, star_mul, Complex.star_def,
    Complex.conj_ofReal]
  have hζ' : ζ * (star ζ * w - (r : ℂ)) = w - (r : ℂ) * ζ := by
    rw [mul_sub, ← mul_assoc, hζ, one_mul,mul_comm ζ (r : ℂ)]
  change ρ * (w - (r : ℂ) * ζ) / (1 - star ζ * (r : ℂ) * w) =
    (ρ * ζ) * (1 * (star ζ * w - (r : ℂ)) / (1 - (r : ℂ) * (star ζ * w)))
  rw [one_mul, ← mul_div_assoc, mul_assoc ρ ζ, hζ']
  congr 1
  ring

/-- The noncompact one-parameter dilations suffice for projective invariance of the
unquotiented Schwarzian measure, since its rotations already preserve it. -/
theorem unquotientedSchwarzian_invariant_of_dilations (sig : ℝ)
    (hD : ∀ c (hc : 0 < c), (unquotientedSchwarzian sig).map
      (projectivePostcompose (projectiveDilation c hc)) = unquotientedSchwarzian sig) :
    ProjectivelyInvariant (unquotientedSchwarzian sig) := by
  intro g
  obtain ⟨θ,ψ,c,hc,rfl⟩ := projective_eq_rotation_dilation_rotation g
  have hMeas (g : ProjectiveGroup) : Measurable (projectivePostcompose g) :=
    (continuous_projectivePostcompose.comp (continuous_const.prodMk continuous_id)).measurable
  simp only [show ∀ g h : ProjectiveGroup,
      projectivePostcompose (projectiveProduct g h) =
        projectivePostcompose g ∘ projectivePostcompose h from
      fun g h => funext (projectivePostcompose_product g h)]
  rw [← Measure.map_map (hMeas _) ((hMeas _).comp (hMeas _)),
    ← Measure.map_map (hMeas _) (hMeas _), unquotientedSchwarzian_map_rotation,
    hD, unquotientedSchwarzian_map_rotation]

end KPZJT.Geometry
