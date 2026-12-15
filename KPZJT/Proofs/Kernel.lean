import KPZJT.Proofs.Continuation

noncomputable section
open MeasureTheory Set
namespace KPZJT

theorem bridgeChart_joint : Continuous (fun z : ℝ × Profile => bridgeChart z.1 z.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (ℝ × Profile) × unitInterval =>
    z.1.2 z.2 - (z.2 : ℝ) * z.1.2 1 + (z.2 : ℝ) * z.1.1)
  fun_prop

theorem bridgeChart_continuous (a : ℝ) : Continuous (bridgeChart a) :=
  bridgeChart_joint.comp (continuous_const.prodMk continuous_id)

theorem pathArea_eq_Icc (t : ℝ) (f : Profile) :
    pathArea t f = t * ∫ x in Icc (0 : ℝ) 1, Real.exp (f (unitPosition 1 x)) := by
  rw [pathArea, ← integral_subtype measurableSet_Icc]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  have hx : unitPosition 1 x.val = x := by
    ext
    simp [unitPosition, min_eq_right x.property.2, max_eq_right x.property.1]
  rw [hx]

theorem liouvilleKernel_bridge (t a b : ℝ) :
    liouvilleKernel t a b = varianceTwoHeatDensity t a b *
      ∫ f, Real.exp (-Real.exp (-a) * pathArea t (-bridgeChart (b-a) f)) ∂wienerLaw t 2 := by
  have he (f : Profile) :
      Real.exp (-t * ∫ x in Icc (0 : ℝ) 1, Real.exp (-(a + f (unitPosition 1 x)))) =
      Real.exp (-Real.exp (-a) * pathArea t (-f)) := by
    simp_rw [pathArea_eq_Icc, ContinuousMap.neg_apply, neg_add, Real.exp_add, integral_const_mul]
    congr 1
    ring
  unfold liouvilleKernel bridgeLaw
  simp_rw [he]
  rw [integral_map (bridgeChart_continuous _).aemeasurable]
  have hc := Geometry.continuous_pathArea t
  fun_prop

theorem bridgeSurvival_le (t a b : ℝ) (ht : 0 < t) (f : Profile) :
    ‖Real.exp (-Real.exp (-a) * pathArea t (-bridgeChart (b-a) f))‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_pos _).le) (area_pos ht _).le

theorem bridgeSurvival_integrable {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    Integrable (fun f => Real.exp (-Real.exp (-a) * pathArea t (-bridgeChart (b-a) f)))
      (wienerLaw t 2) := by
  have hc := Geometry.continuous_pathArea t
  have hb := bridgeChart_continuous (b-a)
  exact (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ (bridgeSurvival_le t a b ht))

theorem continuous_liouvilleKernel {t : ℝ} (ht : 0 < t) :
    Continuous (fun z : ℝ × ℝ => liouvilleKernel t z.1 z.2) := by
  simp_rw [liouvilleKernel_bridge]
  have hheat : Continuous (fun z : ℝ × ℝ => varianceTwoHeatDensity t z.1 z.2) := by
    unfold varianceTwoHeatDensity
    fun_prop
  refine hheat.mul (continuous_of_dominated (μ := wienerLaw t 2)
    (F := fun (z : ℝ × ℝ) f => Real.exp (-Real.exp (-z.1) * pathArea t (-bridgeChart (z.2-z.1) f)))
    (bound := fun _ => (1 : ℝ))
    (fun z => (bridgeSurvival_integrable ht z.1 z.2).aestronglyMeasurable)
    (fun z => ae_of_all _ (bridgeSurvival_le t z.1 z.2 ht)) (integrable_const _) ?_)
  filter_upwards with f
  have hc := Geometry.continuous_pathArea t
  have hb : Continuous (fun z : ℝ × ℝ => bridgeChart (z.2 - z.1) f) :=
    bridgeChart_joint.comp ((continuous_snd.sub continuous_fst).prodMk continuous_const)
  fun_prop

theorem varianceTwoHeatDensity_pos {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    0 < varianceTwoHeatDensity t a b := by
  unfold varianceTwoHeatDensity
  positivity

theorem liouvilleKernel_pos {t : ℝ} (ht : 0 < t) (a b : ℝ) : 0 < liouvilleKernel t a b := by
  rw [liouvilleKernel_bridge]
  exact mul_pos (varianceTwoHeatDensity_pos ht _ _)
    (Geometry.integral_pos_of_pos_weight (bridgeSurvival_integrable ht _ _) fun _ => Real.exp_pos _)

theorem integral_strict_of_everywhere {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [NeZero μ] {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (h : ∀ x, f x < g x) :
    (∫ x, f x ∂μ) < ∫ x, g x ∂μ := by
  rw [← sub_pos, ← integral_sub hg hf]
  have he : Function.support (fun x => g x - f x) = univ :=
    eq_univ_of_forall fun x => (sub_pos.mpr (h x)).ne'
  rw [integral_pos_iff_support_of_nonneg (fun x => (sub_pos.mpr (h x)).le) (hg.sub hf), he]
  exact Measure.measure_univ_pos.mpr (NeZero.ne _)

theorem liouvilleKernel_shift {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    liouvilleKernel t a b < liouvilleKernel t (a+1) (b+1) := by
  rw [liouvilleKernel_bridge, liouvilleKernel_bridge, add_sub_add_right_eq_sub,
    show varianceTwoHeatDensity t (a + 1) (b + 1) = varianceTwoHeatDensity t a b by
      simp [varianceTwoHeatDensity]]
  apply mul_lt_mul_of_pos_left _ (varianceTwoHeatDensity_pos ht a b)
  have hg := bridgeSurvival_integrable ht (a+1) (b+1)
  rw [add_sub_add_right_eq_sub] at hg
  apply integral_strict_of_everywhere (bridgeSurvival_integrable ht a b) hg
  intro f
  apply Real.exp_lt_exp.mpr
  exact mul_lt_mul_of_pos_right (neg_lt_neg (Real.exp_lt_exp.mpr (by linarith))) (area_pos ht _)

theorem jtKernel_pos {t : ℝ} (ht : 0 < t) (a b : ℝ × ℝ) : 0 < jtKernel t a b :=
  mul_pos (liouvilleKernel_pos ht _ _) (varianceTwoHeatDensity_pos ht _ _)

theorem continuous_tiltedJtKernel {t : ℝ} (ht : 0 < t) (lam : ℂ) :
    Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) => tiltedJtKernel lam t z.1 z.2) := by
  have hc : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) => liouvilleKernel t z.1.1 z.2.1 :=
    (continuous_liouvilleKernel ht).comp (f := fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.1.1, z.2.1))
      ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
  unfold tiltedJtKernel jtHeight jtKernel varianceTwoHeatDensity
  fun_prop

theorem tiltedJtKernel_norm_pos {t : ℝ} (ht : 0 < t) (lam : ℂ) (a b : ℝ × ℝ) :
    0 < ‖tiltedJtKernel lam t a b‖ := by
  rw [tiltedJtKernel, norm_mul, Complex.norm_exp, Complex.norm_real,
    Real.norm_of_nonneg (jtKernel_pos ht a b).le]
  exact mul_pos (Real.exp_pos _) (jtKernel_pos ht a b)

theorem tiltedJtKernel_shift {t : ℝ} (ht : 0 < t) (lam : ℂ) (a b : ℝ × ℝ) :
    ‖tiltedJtKernel lam t a b‖ < ‖tiltedJtKernel lam t (a+(1,0)) (b+(1,0))‖ := by
  have he : jtHeight (b+(1,0)) - jtHeight (a+(1,0)) = jtHeight b - jtHeight a := by
    simp [jtHeight]
    ring
  simp only [tiltedJtKernel, he, norm_mul, Complex.norm_real, Complex.norm_exp,
    Real.norm_of_nonneg (jtKernel_pos ht _ _).le]
  apply mul_lt_mul_of_pos_left _ (Real.exp_pos _)
  simp only [jtKernel, Prod.fst_add, Prod.snd_add, add_zero]
  exact mul_lt_mul_of_pos_right (liouvilleKernel_shift ht _ _) (varianceTwoHeatDensity_pos ht _ _)

end KPZJT
