import KPZJT.Proofs.CirclePoisson
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Real
namespace KPZJT.Geometry.PartitionMass

variable {f : UnitCircle → ℝ} {φ : CircleDiffeomorphism}

theorem exp_average {k b : UnitCircle → ℝ} (hk : Continuous k) (hb : Continuous b)
    (hp : ∀ x, 0 ≤ k x) (hm : (∫ x, k x ∂uniformRotation) = 1) :
    Real.exp (∫ x, k x * b x ∂uniformRotation) ≤ ∫ x, k x * Real.exp (b x) ∂uniformRotation := by
  let c := ∫ x, k x * b x ∂uniformRotation
  have h1 (x) : k x * b x * Real.exp c + k x * ((1-c)*Real.exp c) ≤
      k x * Real.exp (b x) := by
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (b x-c)) (Real.exp_pos c).le) (hp x)
    rw [← Real.exp_add,sub_add_cancel] at h
    linarith
  have hi : Integrable (fun x => k x * b x) uniformRotation := rot_int (hk.mul hb)
  have he := integral_mono ((hi.mul_const (Real.exp c)).add
    ((rot_int hk).mul_const ((1-c)*Real.exp c))) (rot_int (hk.mul hb.rexp)) h1
  simp only [Pi.add_apply,Pi.mul_apply] at he
  rw [integral_add (hi.mul_const _) ((rot_int hk).mul_const _),integral_mul_const,integral_mul_const,
    hm] at he
  change c * Real.exp c + 1 * ((1-c)*Real.exp c) ≤ _ at he
  change Real.exp c ≤ _
  linarith

theorem kernel_cont (r : HaarRadius) :
    Continuous (fun p : UnitCircle × UnitCircle => kernel r p.1 p.2) := by
  let g (y) : ProjectiveGroup := (polarDisk (r,y),0)
  have hz : Continuous (fun p : UnitCircle × UnitCircle => (g p.1).1.val) :=
    continuous_subtype_val.comp (continuous_polarDisk.comp₂ continuous_const continuous_fst)
  have hw : Continuous (fun p : UnitCircle × UnitCircle => (p.2.toCircle : ℂ)) :=
    continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_snd)
  have hd : Continuous (fun p : UnitCircle × UnitCircle => projectiveDenominator (g p.1) p.2) :=
    continuous_const.sub (hz.star.mul hw)
  exact (((continuous_const.sub (hz.norm.pow 2)).div (hd.norm.pow 2)
    (fun p => pow_ne_zero _ (norm_ne_zero_iff.mpr
      (projectiveDenominator_ne_zero (g p.1) p.2)))).pow 2).div_const _

def orbitEnergy (φ : CircleDiffeomorphism) (r : HaarRadius) (y : UnitCircle) :=
  circleEnergy (projectivePostcompose (polarDisk (r,y),0) φ)

theorem orbit_cont (φ : CircleDiffeomorphism) :
    Continuous (fun p : HaarRadius × UnitCircle => orbitEnergy φ p.1 p.2) :=
  continuous_circleEnergy.comp (continuous_projectivePostcompose.comp₂
    (continuous_polarDisk.prodMk continuous_const) continuous_const)

theorem orbit_jensen (hf : Continuous f) (he : ∀ t, f (circleValue φ t) = circleDerivative φ t)
    (t : ℝ) (r : HaarRadius) (y : UnitCircle) :
    Real.exp (-t * orbitEnergy φ r y) ≤ ∫ x, kernel r y x *
        Real.exp (-t * (level r * f x)) ∂uniformRotation := by
  have hk : Continuous (kernel r y) := (kernel_cont r).comp₂ continuous_const continuous_id
  have hb : Continuous (fun x => -t * (level r * f x)) := by fun_prop
  refine le_trans (le_of_eq (congrArg Real.exp ?_)) (exp_average hk hb
    (kernel_nonneg r · y) (kernel_mass r y))
  rw [orbitEnergy,energy_change hf he,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold kernel
  have := level_pos r
  field_simp

theorem angle_jensen (hf : Continuous f) (he : ∀ t, f (circleValue φ t) = circleDerivative φ t)
    (t : ℝ) (r : HaarRadius) :
    (∫ y, Real.exp (-t * orbitEnergy φ r y) ∂uniformRotation) ≤
      ∫ x, Real.exp (-t * (level r * f x)) ∂uniformRotation := by
  let b := fun x => Real.exp (-t * (level r * f x))
  have hb : Continuous b := by unfold b;fun_prop
  have hc : Continuous (fun p : UnitCircle × UnitCircle => kernel r p.1 p.2 * b p.2) :=
    (kernel_cont r).mul (hb.comp continuous_snd)
  have hi : Integrable (fun p : UnitCircle × UnitCircle => kernel r p.1 p.2 * b p.2)
      (uniformRotation.prod uniformRotation) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hy : Continuous (orbitEnergy φ r) := (orbit_cont φ).comp₂ continuous_const continuous_id
  refine (integral_mono (rot_int ((continuous_const.mul hy).rexp)) hi.integral_prod_left
    (orbit_jensen hf he t r)).trans_eq ?_
  rw [← integral_prod _ hi,integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards with x
  simp only [integral_mul_const,kernel_symm r x,kernel_mass,one_mul,b]

end KPZJT.Geometry.PartitionMass
