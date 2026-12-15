import KPZJT.Proofs.CircleJensen
import KPZJT.Proofs.CircleRadial
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Real
namespace KPZJT.Geometry.PartitionMass

variable {f : UnitCircle → ℝ} {φ : CircleDiffeomorphism}

def boundaryDen (y : UnitCircle) (p : unitInterval × UnitCircle) : ℂ :=
  1 - star ((p.1.val:ℂ)*(y.toCircle : ℂ)) * (p.2.toCircle : ℂ)

theorem boundaryDen_ne {y : UnitCircle} {p : unitInterval × UnitCircle} (hp : p.2 ≠ y) :
    boundaryDen y p ≠ 0 := by
  intro h
  have he := (sub_eq_zero.mp h).symm
  have hr : p.1.val = 1 := by
    simpa only [norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p.1.property.1,
      Circle.norm_coe,mul_one,norm_one] using congrArg norm he
  rw [hr,Complex.ofReal_one,one_mul] at he
  have hY : star (y.toCircle : ℂ)*(y.toCircle : ℂ) = 1 := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj',Circle.norm_coe,Complex.ofReal_one,one_pow]
  exact hp (AddCircle.injective_toCircle one_ne_zero (Subtype.ext
    (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hY) (he.trans hY.symm))))

theorem kernel_tail_bound (hf : Continuous f) {y : UnitCircle} {b : ℝ} (hb : f y < b) :
    ∃ C : ℝ, ∀ (r : HaarRadius) (x : UnitCircle),
      (projectiveDerivative (polarDisk (r,y),0) x)^2 * f x ≤
        (projectiveDerivative (polarDisk (r,y),0) x)^2 * b + C := by
  let S : Set (unitInterval × UnitCircle) := {p | b ≤ f p.2}
  have hc : IsCompact S := (isClosed_le continuous_const (hf.comp continuous_snd)).isCompact
  have hd : Continuous (boundaryDen y) := by
    have h1 : Continuous (fun p : unitInterval × UnitCircle => (p.1.val:ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
    have h2 : Continuous (fun p : unitInterval × UnitCircle => (p.2.toCircle:ℂ)) :=
      continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_snd)
    exact continuous_const.sub (((h1.mul continuous_const).star).mul h2)
  let F := fun p : unitInterval × UnitCircle =>
    ((1-p.1.val^2)/‖boundaryDen y p‖^2)^2 * (f p.2-b)
  have hF : ContinuousOn F S := by
    have hn (p) (hp : p ∈ S) : ‖boundaryDen y p‖^2 ≠ 0 := by
      refine pow_ne_zero _ (norm_ne_zero_iff.mpr (boundaryDen_ne ?_))
      intro he
      exact hb.not_ge (he ▸ (show b ≤ f p.2 from hp))
    exact ((((continuous_const.sub ((continuous_subtype_val.comp continuous_fst).pow 2)).continuousOn.div
      (hd.norm.pow 2).continuousOn hn).pow 2).mul ((hf.comp continuous_snd).sub continuous_const).continuousOn)
  obtain ⟨C,hC⟩ := hc.bddAbove_image hF
  refine ⟨max C 0,fun r x => ?_⟩
  by_cases hx : b ≤ f x
  · let p : unitInterval × UnitCircle := (⟨r.val,r.property.1,r.property.2.le⟩,x)
    have hu : F p ≤ max C 0 := (hC (mem_image_of_mem F (show p ∈ S from hx))).trans (le_max_left _ _)
    have hn : ‖(polarDisk (r,y)).val‖ = r.val := congrArg Subtype.val (polarDisk_radius (r,y))
    rw [projectiveDerivative,hn]
    rw [← sub_le_iff_le_add',← mul_sub]
    exact hu
  exact (mul_le_mul_of_nonneg_left (le_of_not_ge hx) (sq_nonneg _)).trans
    (le_add_of_nonneg_right (le_max_right _ _))

theorem orbit_upper (hf : Continuous f) (he : ∀ t, f (circleValue φ t) = circleDerivative φ t)
    {y : UnitCircle} {b : ℝ} (hb : f y < b) :
    ∃ C : ℝ, ∀ r : HaarRadius, orbitEnergy φ r y ≤ level r * b + C := by
  obtain ⟨C,hC⟩ := kernel_tail_bound hf hb
  refine ⟨C,fun r => ?_⟩
  let g : ProjectiveGroup := (polarDisk (r,y),0)
  have hi : Integrable (fun x => (projectiveDerivative g x)^2) uniformRotation :=
    rot_int ((continuous_projectiveDerivative g).pow 2)
  have hi' : Integrable (fun x => (projectiveDerivative g x)^2*f x) uniformRotation :=
    rot_int (((continuous_projectiveDerivative g).pow 2).mul hf)
  have h := integral_mono hi' ((hi.mul_const b).add (integrable_const C)) (hC r)
  have hn : ‖g.1.val‖ = r.val := congrArg Subtype.val (polarDisk_radius (r,y))
  simp only [Pi.add_apply,integral_add (hi.mul_const _) (integrable_const _),integral_mul_const,
    derivative_sq,hn,integral_const,probReal_univ,one_smul] at h
  rw [orbitEnergy,energy_change hf he]
  exact h

end KPZJT.Geometry.PartitionMass
