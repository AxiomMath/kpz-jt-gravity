import KPZJT.Proofs.GeometryHartmanWatsonInitial
import KPZJT.Proofs.GeometryOscillatorDuhamel
import Mathlib.Probability.Kernel.MeasurableIntegral

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace KPZJT.Geometry

theorem measurable_hartmanWatson_pair : Measurable (fun p : ℝ × ℝ => hartmanWatson p.1 p.2) := by
  let k : (ℝ × ℝ) × ℝ → ℝ := fun p =>
    Real.exp (-p.2^2/(2*p.1.2) - p.1.1 * Real.cosh p.2) * Real.sinh p.2 * Real.sin (Real.pi*p.2/p.1.2)
  have hk : Measurable k := by unfold k; fun_prop
  have hI := (hk.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable
  unfold hartmanWatson
  exact (show Measurable (fun p : ℝ × ℝ =>
    p.1 * Real.exp (Real.pi^2/(2*p.2)) / Real.sqrt (2*Real.pi^3*p.2)) by fun_prop).mul hI

theorem measurable_standardOscillatorDensity (ω : ℝ) :
    Measurable (fun p : ℝ × ℝ × ℝ => standardOscillatorDensity p.1 ω p.2) := by
  have h := measurable_hartmanWatson_pair.comp (show Measurable (fun p : ℝ × ℝ × ℝ =>
    (ω*Real.exp p.2.2 / Real.sinh (ω*p.2.1),p.1)) by fun_prop)
  unfold standardOscillatorDensity
  exact (Measurable.mul (by fun_prop) h).ite
    (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)) measurable_const

theorem standardOscillatorDensity_nonneg {t ω : ℝ} (ht : 0 < t) (hω : 0 < ω) (p : ℝ × ℝ) :
    0 ≤ standardOscillatorDensity t ω p := by
  unfold standardOscillatorDensity
  split_ifs with h
  · have hs := Real.sinh_pos_iff.mpr (mul_pos hω h)
    exact mul_nonneg (mul_nonneg (div_nonneg hω.le hs.le) (Real.exp_pos _).le)
      (hartmanWatson_nonneg (div_pos (mul_pos hω (Real.exp_pos _)) hs) ht)
  · exact le_rfl

/-- The joint measure defined by the candidate area and endpoint density. -/
def standardOscillatorDensityMeasure (t ω : ℝ) : Measure (ℝ × ℝ) :=
  (volume.prod volume).withDensity (fun p => ENNReal.ofReal (standardOscillatorDensity t ω p))

theorem standardOscillatorDensityMeasure_mass_le {t ω : ℝ} (ht : 0 < t) (hω : 0 < ω) :
    standardOscillatorDensityMeasure t ω univ ≤ 1 := by
  have h := standardOscillatorDensity_endpoint_le ht hω univ
  have hG : gaussianReal 0 t.toNNReal univ = 1 := measure_univ
  rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ, hG] at h
  exact h

theorem integrable_standardOscillatorDensity {t ω : ℝ} (ht : 0 < t) (hω : 0 < ω) :
    Integrable (standardOscillatorDensity t ω) (volume.prod volume) := by
  refine ⟨((measurable_standardOscillatorDensity ω).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (standardOscillatorDensity_nonneg ht hω)),
    ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
  exact (standardOscillatorDensityMeasure_mass_le ht hω).trans_lt ENNReal.one_lt_top

theorem integral_standardOscillatorDensityMeasure {t ω : ℝ} (ht : 0 < t) (hω : 0 < ω) (f : ℝ × ℝ → ℝ) :
    (∫ p, f p ∂standardOscillatorDensityMeasure t ω) =
      ∫ p, standardOscillatorDensity t ω p * f p ∂volume.prod volume := by
  have hD : Measurable (standardOscillatorDensity t ω) :=
    (measurable_standardOscillatorDensity ω).comp (measurable_const.prodMk measurable_id)
  rw [standardOscillatorDensityMeasure, integral_withDensity_eq_integral_toReal_smul hD.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    change (ENNReal.ofReal (standardOscillatorDensity t ω p)).toReal • f p = standardOscillatorDensity t ω p * f p
    rw [ENNReal.toReal_ofReal (standardOscillatorDensity_nonneg ht hω p), smul_eq_mul]

/-- The endpoint marginal after a Laplace transform in the positive area coordinate. -/
def standardOscillatorLaplaceMeasure (t ω lam : ℝ) : Measure ℝ :=
  ((standardOscillatorDensityMeasure t ω).withDensity
    (fun p => ENNReal.ofReal (Real.exp (-lam * max 0 p.1)))).map Prod.snd

theorem measurable_standardOscillatorLaplaceMeasure (ω lam : ℝ) :
    Measurable (fun t => standardOscillatorLaplaceMeasure t ω lam) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  let V : Set (ℝ × ℝ) := Prod.snd ⁻¹' S
  let d (t : ℝ) (p : ℝ × ℝ) := ENNReal.ofReal (standardOscillatorDensity t ω p)
  let e (p : ℝ × ℝ) := ENNReal.ofReal (Real.exp (-lam*max 0 p.1))
  have hV : MeasurableSet V := measurable_snd hS
  have hd : Measurable (Function.uncurry d) := (measurable_standardOscillatorDensity ω).ennreal_ofReal
  have he : Measurable e := by unfold e; fun_prop
  have hEq (t : ℝ) : standardOscillatorLaplaceMeasure t ω lam S =
      ∫⁻ p, d t p * V.indicator e p ∂volume.prod volume := by
    rw [standardOscillatorLaplaceMeasure, Measure.map_apply measurable_snd hS]
    change ((standardOscillatorDensityMeasure t ω).withDensity e) V = _
    rw [withDensity_apply _ hV, ← lintegral_indicator hV]
    have hdt : Measurable (d t) := hd.comp (measurable_const.prodMk measurable_id)
    change (∫⁻ p, V.indicator e p ∂(volume.prod volume).withDensity (d t)) = _
    exact lintegral_withDensity_eq_lintegral_mul _ hdt (he.indicator hV)
  simp_rw [hEq]
  exact (hd.mul ((he.indicator hV).comp measurable_snd)).lintegral_prod_right'

theorem measurable_integral_standardOscillatorLaplaceMeasure (ω lam : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun t => ∫ x, f x ∂standardOscillatorLaplaceMeasure t ω lam) := by
  let κ : Kernel ℝ ℝ := ⟨fun t => standardOscillatorLaplaceMeasure t ω lam,
    measurable_standardOscillatorLaplaceMeasure ω lam⟩
  exact (hf.stronglyMeasurable.integral_kernel (κ := κ)).measurable

theorem standardOscillatorLaplaceMeasure_le {t ω lam : ℝ} (ht : 0 < t) (hω : 0 < ω) (hLam : 0 ≤ lam) :
    standardOscillatorLaplaceMeasure t ω lam ≤ gaussianReal 0 t.toNNReal := by
  have hD : (standardOscillatorDensityMeasure t ω).withDensity
      (fun p => ENNReal.ofReal (Real.exp (-lam * max 0 p.1))) ≤
      (standardOscillatorDensityMeasure t ω).withDensity 1 := by
    apply withDensity_mono
    exact ae_of_all _ fun p => by
      simpa using ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hLam) (le_max_left _ _)))
  rw [withDensity_one] at hD
  exact (Measure.map_mono hD measurable_snd).trans (standardOscillatorDensity_endpoint_le ht hω)

private theorem integral_standardOscillatorLaplaceMeasure_eq_density {t ω lam : ℝ}
    {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ b, f b ∂standardOscillatorLaplaceMeasure t ω lam) =
      ∫ p, Real.exp (-lam*max 0 p.1) * f p.2 ∂standardOscillatorDensityMeasure t ω := by
  have hW : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-lam * max 0 p.1))) := by fun_prop
  rw [standardOscillatorLaplaceMeasure, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hW (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    change (ENNReal.ofReal (Real.exp (-lam*max 0 p.1))).toReal • f p.2 = Real.exp (-lam*max 0 p.1) * f p.2
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul]

theorem integral_standardOscillatorLaplaceMeasure {t ω lam : ℝ} (ht : 0 < t) (hω : 0 < ω)
    {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ b, f b ∂standardOscillatorLaplaceMeasure t ω lam) =
      ∫ p, standardOscillatorDensity t ω p * Real.exp (-lam*p.1) * f p.2 ∂volume.prod volume := by
  rw [integral_standardOscillatorLaplaceMeasure_eq_density hf, integral_standardOscillatorDensityMeasure ht hω]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    change standardOscillatorDensity t ω p * (Real.exp (-lam*max 0 p.1) * f p.2) =
      standardOscillatorDensity t ω p * Real.exp (-lam*p.1) * f p.2
    by_cases hp : 0 < p.1
    · rw [max_eq_right hp.le,mul_assoc]
    · simp [standardOscillatorDensity,hp]

theorem standardOscillatorLaplaceMeasure_tendsto_initial {ω lam : ℝ} (hω : 0 < ω) (hLam : 0 ≤ lam)
    (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun t => ∫ b, f b ∂standardOscillatorLaplaceMeasure t ω lam) (𝓝[>] 0) (𝓝 (f 0)) := by
  let g : C(ℝ × ℝ, ℝ) :=
    ⟨fun p => Real.exp (-lam*max 0 p.1) * f p.2, by have h := f.continuous; fun_prop⟩
  have hBound (p : ℝ × ℝ) : ‖g p‖ ≤ ‖f‖ := by
    change ‖Real.exp (-lam*max 0 p.1) * f p.2‖ ≤ ‖f‖
    have hE : Real.exp (-lam*max 0 p.1) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hLam) (le_max_left _ _))
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hE).trans (f.norm_coe_le_norm _)
  let G := BoundedContinuousFunction.mkOfBound g (2*‖f‖) (fun x y => by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hBound x,hBound y]))
  have hG : G (0,0) = f 0 := by change Real.exp (-lam*max 0 0) * f 0 = f 0; simp
  have hLim : Tendsto (fun t => ∫ p, G p ∂standardOscillatorDensityMeasure t ω) (𝓝[>] 0) (𝓝 (f 0)) := by
    simpa only [hG,standardOscillatorDensityMeasure] using standardOscillatorDensity_tendsto_initial hω G
  convert hLim using 1
  funext t
  exact integral_standardOscillatorLaplaceMeasure_eq_density f.continuous.measurable

theorem integrable_standardOscillatorLaplace_density_mul {t ω lam : ℝ} (ht : 0 < t) (hω : 0 < ω)
    (hLam : 0 ≤ lam) {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f (gaussianReal 0 t.toNNReal)) :
    Integrable (fun p => standardOscillatorDensity t ω p * Real.exp (-lam*p.1) * f p.2)
      (volume.prod volume) := by
  have hW : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-lam * max 0 p.1))) := by fun_prop
  have hD : Measurable (standardOscillatorDensity t ω) :=
    (measurable_standardOscillatorDensity ω).comp (measurable_const.prodMk measurable_id)
  have hμ := hfI.mono_measure (standardOscillatorLaplaceMeasure_le ht hω hLam)
  rw [standardOscillatorLaplaceMeasure, integrable_map_measure hf.aestronglyMeasurable measurable_snd.aemeasurable] at hμ
  have h₁ := (integrable_withDensity_iff_integrable_smul' hW (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hμ
  change Integrable _ ((volume.prod volume).withDensity (fun p => ENNReal.ofReal (standardOscillatorDensity t ω p))) at h₁
  have h₂ := (integrable_withDensity_iff_integrable_smul' hD.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp h₁
  refine h₂.congr (ae_of_all _ fun p => ?_)
  change (ENNReal.ofReal (standardOscillatorDensity t ω p)).toReal •
      ((ENNReal.ofReal (Real.exp (-lam*max 0 p.1))).toReal • f p.2) =
      standardOscillatorDensity t ω p * Real.exp (-lam*p.1) * f p.2
  rw [ENNReal.toReal_ofReal (standardOscillatorDensity_nonneg ht hω p), ENNReal.toReal_ofReal (Real.exp_pos _).le]
  simp only [smul_eq_mul]
  by_cases hp : 0 < p.1
  · rw [max_eq_right hp.le,mul_assoc]
  · simp [standardOscillatorDensity,hp]

/-- The oscillator-weighted Brownian endpoint after a Laplace transform in its area. -/
def standardOscillatorPathLaplaceMeasure (t ω lam : ℝ) : Measure ℝ :=
  ((wienerLaw t 1).withDensity
    (fun η => ENNReal.ofReal (Real.exp (-oscillatorCumulativePotential t ω lam η t)))).map pathEnd

theorem standardOscillatorPathLaplaceMeasure_le {t ω lam : ℝ} (ht : 0 < t) (hLam : 0 ≤ lam) :
    standardOscillatorPathLaplaceMeasure t ω lam ≤ gaussianReal 0 t.toNNReal := by
  have hD : ((wienerLaw t 1).withDensity
      (fun η => ENNReal.ofReal (Real.exp (-oscillatorCumulativePotential t ω lam η t)))) ≤
      (wienerLaw t 1).withDensity 1 := by
    apply withDensity_mono
    exact ae_of_all _ fun η => by
      simpa using ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (oscillatorCumulativePotential_nonneg ht ht.le hLam η)))
  have hEnd : Measurable pathEnd := (continuous_eval_const _).measurable
  rw [withDensity_one] at hD
  exact (Measure.map_mono hD hEnd).trans (by rw [endpoint_wiener_law, one_mul])

theorem integral_standardOscillatorPathLaplaceMeasure {t ω lam : ℝ} (ht : 0 < t)
    {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ b, f b ∂standardOscillatorPathLaplaceMeasure t ω lam) =
      ∫ η, Real.exp (-oscillatorCumulativePotential t ω lam η t) * f (pathEnd η) ∂wienerLaw t 1 := by
  have hC : Continuous (fun η => oscillatorCumulativePotential t ω lam η t) := by
    simp_rw [oscillatorCumulativePotential_terminal ht]
    have hA := continuous_pathArea t
    have hQ := continuous_quadraticArea t
    fun_prop
  have hEnd : Measurable pathEnd := (continuous_eval_const _).measurable
  have hW : Measurable (fun η => ENNReal.ofReal (Real.exp (-oscillatorCumulativePotential t ω lam η t))) :=
    hC.neg.rexp.measurable.ennreal_ofReal
  rw [standardOscillatorPathLaplaceMeasure, integral_map hEnd.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hW
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun η => by
    change (ENNReal.ofReal (Real.exp (-oscillatorCumulativePotential t ω lam η t))).toReal • f (pathEnd η) = _
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul]

end KPZJT.Geometry
