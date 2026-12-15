import KPZJT.Proofs.CircleConcentration
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Real
namespace KPZJT.Geometry.PartitionMass

variable {f : UnitCircle → ℝ} {φ : CircleDiffeomorphism} {t σ : ℝ}

def pointReg (φ : CircleDiffeomorphism) (t : ℝ) (r : HaarRadius) (y : UnitCircle) :=
  ENNReal.ofReal t * ENNReal.ofReal (Real.exp (-t*orbitEnergy φ r y))

theorem point_meas (φ : CircleDiffeomorphism) (t : ℝ) :
    Measurable (Function.uncurry (pointReg φ t)) :=
  measurable_const.mul ((continuous_const.mul (orbit_cont φ)).rexp.measurable.ennreal_ofReal)

def orbital (φ : CircleDiffeomorphism) (t : ℝ) :=
  ∫⁻ g, regulator t (projectivePostcompose g φ) ∂projectiveHaar

def polarMap (p : HaarRadius × UnitCircle × UnitCircle) : ProjectiveGroup :=
  (polarDisk (p.1,p.2.1),p.2.2)

theorem haar_eq : projectiveHaar =
    (radialHaar.prod (uniformRotation.prod uniformRotation)).map polarMap := rfl

theorem reg_eq (φ : CircleDiffeomorphism) (t : ℝ) (p : HaarRadius × UnitCircle × UnitCircle) :
    regulator t (projectivePostcompose (polarMap p) φ) = pointReg φ t p.1 p.2.1 := rfl

theorem reg_inner (φ : CircleDiffeomorphism) (t : ℝ) (r : HaarRadius) :
    (∫⁻ p : UnitCircle × UnitCircle, pointReg φ t r p.1 ∂uniformRotation.prod uniformRotation) =
      ∫⁻ y, pointReg φ t r y ∂uniformRotation := by
  have hy : Continuous (orbitEnergy φ r) := (orbit_cont φ).comp₂ continuous_const continuous_id
  have hp : Measurable (pointReg φ t r) := by unfold pointReg; fun_prop
  exact measurePreserving_fst.lintegral_comp hp

theorem orbital_eq (φ : CircleDiffeomorphism) (t : ℝ) :
    orbital φ t = ∫⁻ r, ∫⁻ y, pointReg φ t r y ∂uniformRotation ∂radialHaar := by
  have hP : Continuous polarMap := (continuous_polarDisk.comp₂ continuous_fst
    (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)
  have hm : Measurable (fun g => regulator t (projectivePostcompose g φ)) :=
    (regulator_meas _).comp (continuous_projectivePostcompose.comp₂ continuous_id continuous_const).measurable
  have hm' : Measurable (fun p => regulator t (projectivePostcompose (polarMap p) φ)) :=
    hm.comp hP.measurable
  rw [orbital,haar_eq,lintegral_map hm hP.measurable,lintegral_prod _ hm'.aemeasurable]
  simp only [reg_eq,reg_inner]

theorem reciprocal_int (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (he : ∀ t, f (circleValue φ t) = circleDerivative φ t) :
    (∫⁻ x, ENNReal.ofReal (f x)⁻¹ ∂uniformRotation) = 1 := by
  have hi : Integrable (fun x => (f x)⁻¹) uniformRotation :=
    rot_int (hf.inv₀ (fun x => (hp x).ne'))
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (inv_pos.mpr (hp x)).le),
    reciprocal_velocity hf hp he, ENNReal.ofReal_one]

theorem orbital_le_one (φ : CircleDiffeomorphism) (ht : 0 < t) : orbital φ t ≤ 1 := by
  obtain ⟨f,hf,hp,he⟩ := velocity_exists φ
  have hm : Measurable (fun p : HaarRadius × UnitCircle => radialTest t (f p.2) 0 p.1) := by
    unfold radialTest level
    fun_prop
  rw [orbital_eq]
  refine le_trans (b := ∫⁻ r, ∫⁻ x, radialTest t (f x) 0 r ∂uniformRotation ∂radialHaar) ?_ ?_
  · apply lintegral_mono
    intro r
    have hy : Continuous (orbitEnergy φ r) := (orbit_cont φ).comp₂ continuous_const continuous_id
    have hi : Integrable (fun y => Real.exp (-t*orbitEnergy φ r y)) uniformRotation :=
      rot_int ((continuous_const.mul hy).rexp)
    have hi' : Integrable (fun x => Real.exp (-t*(level r*f x))) uniformRotation :=
      rot_int ((continuous_const.mul (continuous_const.mul hf)).rexp)
    simp only [pointReg,radialTest,add_zero,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le),
      ← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (angle_jensen hf he t r)) _
  rw [← lintegral_prod _ hm.aemeasurable,lintegral_prod_symm _ hm.aemeasurable,← reciprocal_int hf hp he]
  apply lintegral_mono
  intro x
  dsimp only
  rw [radial_eval ht (hp x),add_zero]
  apply ENNReal.ofReal_le_ofReal
  rw [← one_div]
  exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr ht.le) (hp x).le)) (hp x).le

theorem point_liminf (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (he : ∀ t, f (circleValue φ t) = circleDerivative φ t) (y : UnitCircle) :
    ENNReal.ofReal (f y)⁻¹ ≤ liminf (fun t => ∫⁻ r, pointReg φ t r y ∂radialHaar) (𝓝[>] 0) := by
  have hlim : Tendsto (fun b => ENNReal.ofReal b⁻¹) (𝓝[>] (f y)) (𝓝 (ENNReal.ofReal (f y)⁻¹)) :=
    ENNReal.tendsto_ofReal ((tendsto_id.mono_left nhdsWithin_le_nhds).inv₀ (hp y).ne')
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with b hb
  obtain ⟨C,hC⟩ := orbit_upper hf he (show f y < b from hb)
  have hb' := (hp y).trans (show f y < b from hb)
  have hlim' : Tendsto (fun t => ENNReal.ofReal (Real.exp (-t*(b+C))/b)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal b⁻¹)) := by
    have hc : Continuous (fun t => Real.exp (-t*(b+C))/b) := by fun_prop
    simpa using ENNReal.tendsto_ofReal ((hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0)))
  rw [← hlim'.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← radial_eval (show 0 < t from ht) hb']
  apply lintegral_mono
  intro r
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (hC r) (neg_nonpos.mpr (le_of_lt ht))))) _

theorem orbital_lower (φ : CircleDiffeomorphism) :
    1 ≤ liminf (orbital φ) (𝓝[>] 0) := by
  obtain ⟨f,hf,hp,he⟩ := velocity_exists φ
  have hc (t) : orbital φ t = ∫⁻ y, ∫⁻ r, pointReg φ t r y ∂radialHaar ∂uniformRotation := by
    have hm : Measurable (fun p : HaarRadius × UnitCircle => pointReg φ t p.1 p.2) := point_meas φ t
    rw [orbital_eq,← lintegral_prod _ hm.aemeasurable,lintegral_prod_symm _ hm.aemeasurable]
  rw [show orbital φ = _ from funext hc,← reciprocal_int hf hp he]
  refine le_trans (lintegral_mono (point_liminf hf hp he)) ?_
  exact lintegral_liminf_le (fun t => (point_meas φ t).lintegral_prod_left')

end KPZJT.Geometry.PartitionMass
