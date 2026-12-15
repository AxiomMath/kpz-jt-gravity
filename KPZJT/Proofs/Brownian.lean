import KPZJT.Proofs.Laplace
import KPZJT.Proofs.Assembly
import KPZJT.Proofs.Wiener
import KPZJT.Proofs.GeometryInterval


noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace KPZJT

variable {L : ℝ} {d : ℕ}

theorem abs_log_area_le (hL : 0 < L) (f : Profile) :
    |Real.log (pathArea L f)| ≤ |Real.log L| + ‖f‖ := by
  rw [Geometry.pathArea_eq_physical_unitArea,
    Real.log_mul hL.ne' (Geometry.exponentialUnitArea_pos f).ne']
  exact (abs_add_le _ _).trans (add_le_add le_rfl (Geometry.log_unitArea_abs_le f))

theorem abs_increment_le (p : Partition L d) (i : Fin d) (f : Profile) :
    |p.increment f i| ≤ 2 * ‖f‖ := by
  rw [Partition.increment, ← Real.norm_eq_abs, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))

def brownianForm (p : Partition L d) (b : Profile × Profile) :
    BarnesParams d →ₗ[ℂ] ℂ where
  toFun z := -(z.1 + z.2.1) * (Real.log (pathArea L (-gap b)) : ℂ) -
    z.2.1 * (pathEnd (gap b) : ℂ) + (∑ i, z.2.2 i * (p.increment b.1 i : ℂ))
  map_add' z w := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c z := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_assoc, ← Finset.mul_sum]
    ring

def brownianBound (L : ℝ) (d : ℕ) (b : Profile × Profile) :=
  2 * |Real.log L| + (3 + 2 * (d : ℝ)) * (‖b.1‖ + ‖b.2‖)

theorem brownianForm_bound (hL : 0 < L) (p : Partition L d) (b : Profile × Profile)
    (z : BarnesParams d) : ‖brownianForm p b z‖ ≤ ‖z‖ * brownianBound L d b := by
  have hu : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
  have hv : ‖z.2.1‖ ≤ ‖z‖ := (norm_fst_le z.2).trans (norm_snd_le z)
  have hw (i : Fin d) : ‖z.2.2 i‖ ≤ ‖z‖ :=
    (norm_le_pi_norm z.2.2 i).trans ((norm_snd_le z.2).trans (norm_snd_le z))
  have hgap : ‖gap b‖ ≤ ‖b.1‖ + ‖b.2‖ := norm_sub_le _ _
  have hl : |Real.log (pathArea L (-gap b))| ≤ |Real.log L| + (‖b.1‖ + ‖b.2‖) :=
    (abs_log_area_le hL _).trans (add_le_add le_rfl ((norm_neg _).le.trans hgap))
  have he : |pathEnd (gap b)| ≤ ‖b.1‖ + ‖b.2‖ := ((gap b).norm_coe_le_norm 1).trans hgap
  have hs : ‖∑ i, z.2.2 i * (p.increment b.1 i : ℂ)‖ ≤ d * (‖z‖ * (2 * ‖b.1‖)) := by
    refine (norm_sum_le _ _).trans ?_
    simpa using Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin d))
      (fun i => ‖z.2.2 i * (p.increment b.1 i : ℂ)‖) (‖z‖ * (2 * ‖b.1‖)) (fun i _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hw i) (abs_increment_le p i b.1) (abs_nonneg _) (norm_nonneg _))
  change ‖-(z.1 + z.2.1) * (Real.log (pathArea L (-gap b)) : ℂ) -
    z.2.1 * (pathEnd (gap b) : ℂ) + (∑ i, z.2.2 i * (p.increment b.1 i : ℂ))‖ ≤ _
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) hs).trans ?_)
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  have hsum := (norm_add_le _ _).trans (add_le_add hu hv)
  refine (add_le_add (add_le_add (mul_le_mul hsum hl (abs_nonneg _) (by positivity))
    (mul_le_mul hv he (abs_nonneg _) (norm_nonneg _))) le_rfl).trans ?_
  unfold brownianBound
  linarith [show 0 ≤ (d : ℝ) * ‖z‖ * ‖b.2‖ by positivity]

private def brownianData (hL : 0 < L) (p : Partition L d) :
    LaplaceData (layerLaw L) (BarnesParams d) where
  form := brownianForm p
  measurable z := by
    have hc : Continuous fun b : Profile × Profile => Real.log (pathArea L (-gap b)) :=
      ((Geometry.continuous_pathArea L).comp (continuous_fst.sub continuous_snd).neg).log
        fun _ => (area_pos hL _).ne'
    apply Continuous.measurable
    simp only [brownianForm, LinearMap.coe_mk, AddHom.coe_mk]
    unfold pathEnd Partition.increment
    have hg : Continuous gap := continuous_fst.sub continuous_snd
    fun_prop
  bound := brownianBound L d
  nonneg b := by unfold brownianBound; positivity
  estimate := brownianForm_bound hL p
  moments c := by
    have hi := wiener_exp_norm L 1 (c * (3 + 2 * (d : ℝ)))
    apply ((hi.mul_prod hi).const_mul (Real.exp (c * (2 * |Real.log L|)))).congr
    filter_upwards with b
    simp only [brownianBound, ← Real.exp_add]
    congr 1
    ring

private theorem brownianData_exp (hL : 0 < L) (p : Partition L d) (z : BarnesParams d)
    (b : Profile × Profile) :
    Complex.exp ((brownianData hL p).form b z) = brownianIntegrand p z.1 z.2.1 z.2.2 b :=
  Complex.exp_add _ _

theorem brownian_integrable (hL : 0 < L) (p : Partition L d)
    (u v : ℂ) (lam : Fin d → ℂ) :
    Integrable (brownianIntegrand p u v lam) (layerLaw L) :=
  ((brownianData hL p).integrable (u,v,lam)).congr (ae_of_all _ (brownianData_exp hL p _))

theorem brownian_entire (hL : 0 < L) (p : Partition L d) :
    AnalyticOnNhd ℂ (fun z : BarnesParams d => brownianNumerator p z.1 z.2.1 z.2.2)
      Set.univ := by
  have h := (brownianData hL p).analytic
  simp_rw [brownianData_exp hL p] at h
  exact h


theorem brownianIntegrand_zero (hL : 0 < L) (p : Partition L d) (u v : ℝ)
    (b : Profile × Profile) :
    brownianIntegrand p u v 0 b = (layerWeight L u v b : ℂ) := by
  simp [brownianIntegrand_real hL, incrementObservable]

theorem integrable_layerWeight (hL : 0 < L) (u v : ℝ) :
    Integrable (layerWeight L u v) (layerLaw L) := by
  apply (brownian_integrable hL (oneBlock L hL) u v 0).re.congr
  filter_upwards with b
  simp [brownianIntegrand_zero hL]

theorem brownianZ_pos (hL : 0 < L) (u v : ℝ) : 0 < brownianZ L u v :=
  Geometry.integral_pos_of_pos_weight (integrable_layerWeight hL u v) (layerWeight_pos hL u v)

theorem brownian_zero (hL : 0 < L) (p : Partition L d) (u v : ℝ) :
    brownianNumerator p u v 0 = (brownianZ L u v : ℂ) := by
  simp_rw [brownianNumerator, brownianIntegrand_zero hL, integral_complex_ofReal, brownianZ]

theorem tiltedLayerLaw_probability (hL : 0 < L) (u v : ℝ) :
    IsProbabilityMeasure (tiltedLayerLaw L u v) :=
  Geometry.normalizedWeight_probability (integrable_layerWeight hL u v)
    (fun b => (layerWeight_pos hL u v b).le) (brownianZ_pos hL u v)

theorem profileLaw_probability (hL : 0 < L) (u v : ℝ) :
    IsProbabilityMeasure (profileLaw L u v) := by
  exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr
    (tiltedLayerLaw_probability hL u v)

theorem anchoredLaw_probability (hL : 0 < L) (u v : ℝ) :
    IsProbabilityMeasure (anchoredLaw L u v) := by
  have h : Continuous anchor := by
    apply Continuous.subtype_mk
    exact continuous_id.sub (ContinuousMap.continuous_const'.comp (continuous_eval_const (0 : unitInterval)))
  exact (Measure.isProbabilityMeasure_map_iff h.aemeasurable).mpr (profileLaw_probability hL u v)

theorem transform_eq_brownian (hL : 0 < L) (p : Partition L d) (u v : ℝ)
    (lam : Fin d → ℂ) :
    stationaryTransform p u v lam = brownianNumerator p u v lam / (brownianZ L u v : ℂ) := by
  have hz := brownianZ_pos hL u v
  have hw := integrable_layerWeight hL u v
  rw [stationaryTransform, profileLaw,
    integral_map measurable_fst.aemeasurable (continuous_incrementObservable p lam).aestronglyMeasurable,
    tiltedLayerLaw, integral_withDensity_eq_integral_toReal_smul₀
      (hw.div_const _).aemeasurable.ennreal_ofReal (by simp),
    brownianNumerator, ← integral_div]
  apply integral_congr_ae
  filter_upwards with b
  rw [brownianIntegrand_real hL, ENNReal.toReal_ofReal
    (div_nonneg (layerWeight_pos hL u v b).le hz.le), Complex.real_smul, Complex.ofReal_div]
  ring

end KPZJT
