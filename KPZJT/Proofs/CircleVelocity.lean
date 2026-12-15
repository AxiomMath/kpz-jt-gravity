import KPZJT.Proofs.CircleAbel
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Real
namespace KPZJT.Geometry.PartitionMass

theorem rotation_eq : uniformRotation = volume := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  rfl

theorem rot_int {f : UnitCircle → ℝ} (hf : Continuous f) : Integrable f uniformRotation :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

set_option maxHeartbeats 800000 in
theorem velocity_exists (φ : CircleDiffeomorphism) :
    ∃ f : UnitCircle → ℝ, Continuous f ∧ (∀ x, 0 < f x) ∧
      ∀ t, f (circleValue φ t) = circleDerivative φ t := by
  let v := intervalClock φ.2.val
  have h1 : intervalValue v 1 = 1 := v.property.2
  have hc : Continuous (intervalValue v) := (unitPrimitive v.val).continuous
  have hex (x : UnitCircle) : ∃ t : unitInterval, t < 1 ∧ circleValue φ t = x := by
    obtain ⟨y,hy,he⟩ := AddCircle.eq_coe_Ico (x-φ.1)
    have hi := intermediate_value_univ 0 1 hc
    rw [intervalValue_zero,h1] at hi
    obtain ⟨t,rfl⟩ := hi (Ico_subset_Icc_self hy)
    refine ⟨t,(intervalValue_strictMono v).lt_iff_lt.mp (hy.2.trans_eq h1.symm),?_⟩
    change φ.1 + (intervalValue v t : UnitCircle) = x
    rw [he,add_sub_cancel]
  choose T hT hT' using hex
  let f := fun x => circleDerivative φ (T x)
  have hp {t : unitInterval} (ht : t < 1) :
      f (circleValue φ t) = circleDerivative φ t := by
    have mem {u : unitInterval} (hu : u < 1) : intervalValue v u ∈ Ico 0 (0+1) := by
      rw [zero_add,← h1]
      exact ⟨(intervalValue_zero v).symm.trans_le
        ((intervalValue_strictMono v).monotone (show 0 ≤ u from u.property.1)),
        intervalValue_strictMono v hu⟩
    have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico (mem (hT (circleValue φ t))) (mem ht)).mp
      (add_left_cancel (hT' (circleValue φ t)))
    exact congrArg (circleDerivative φ) ((intervalValue_strictMono v).injective he)
  have hcomp (t) : f (circleValue φ t) = circleDerivative φ t := by
    rcases lt_or_eq_of_le (show t ≤ 1 from t.property.2) with h|rfl
    · exact hp h
    rw [circleValue_one,circleDerivative_endpoints,← circleValue_zero]
    exact hp zero_lt_one
  refine ⟨f,?_,fun _ => circleDerivative_pos_at _ _,hcomp⟩
  have hcv : Continuous (circleValue φ) := continuous_circleValue_joint.comp₂ continuous_const continuous_id
  apply (hcv.isClosedMap.isQuotientMap hcv (fun x => ⟨_,hT' x⟩)).continuous_iff.mpr
  rw [show f ∘ circleValue φ = circleDerivative φ from funext hcomp]
  exact v.val.continuous.div_const 1

theorem clock_change (φ : CircleDiffeomorphism) {f : UnitCircle → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂uniformRotation) =
      ∫ t in (0:ℝ)..1, f (circleValue φ (clampUnit t)) * circleDerivative φ (clampUnit t) := by
  have hd (x : ℝ) (hx : x ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (liftCircle φ) (circleDerivative φ (clampUnit x)) x := by
    rw [uIcc_of_le zero_le_one] at hx
    rw [show clampUnit x = ⟨x,hx⟩ from projIcc_of_mem _ hx]
    exact liftCircle_hasDerivAt φ ⟨x,hx⟩
  have hc : Continuous (circleDerivative φ) := (intervalClock φ.2.val).val.continuous.div_const 1
  rw [rotation_eq,← AddCircle.intervalIntegral_preimage 1 (liftCircle φ 0),
    ← liftCircle_period,← intervalIntegral.integral_comp_mul_deriv (g := fun y : ℝ => f (y : UnitCircle)) hd
      (hc.comp continuous_projIcc).continuousOn (hf.comp (AddCircle.continuous_mk' _))]
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only [Function.comp_apply]
  rw [uIcc_of_le zero_le_one] at hx
  rw [show clampUnit x = ⟨x,hx⟩ from projIcc_of_mem _ hx]
  have he := liftCircle_coe φ ⟨x,hx⟩
  dsimp only at he
  rw [he]

variable {f : UnitCircle → ℝ} {φ : CircleDiffeomorphism}

theorem reciprocal_velocity (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (he : ∀ t, f (circleValue φ t) = circleDerivative φ t) :
    (∫ x, (f x)⁻¹ ∂uniformRotation) = 1 := by
  rw [clock_change (f := fun x => (f x)⁻¹) φ (hf.inv₀ (fun x => (hp x).ne'))]
  simp only [he,inv_mul_cancel₀ (circleDerivative_pos_at _ _).ne']
  simp

theorem energy_change (hf : Continuous f) (he : ∀ t, f (circleValue φ t) = circleDerivative φ t)
    (g : ProjectiveGroup) :
    circleEnergy (projectivePostcompose g φ) =
      ∫ x, (projectiveDerivative g x)^2 * f x ∂uniformRotation := by
  rw [clock_change (f := fun x => (projectiveDerivative g x)^2 * f x) φ (((continuous_projectiveDerivative g).pow 2).mul hf),circleEnergy,
    intervalDerivativeEnergy,one_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  change (circleDerivative (projectivePostcompose g φ) (clampUnit x))^2 = _
  rw [projectivePostcompose_derivative,he]
  ring

end KPZJT.Geometry.PartitionMass
