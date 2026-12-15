import KPZJT.Proofs.Walk

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace KPZJT

variable {L : ℝ} {d : ℕ}

def normalStep (t : ℝ) := gaussianReal 0 (2*t).toNNReal

def planeNormal (t : ℝ) := (normalStep t).prod (normalStep t)

instance normalStep_prob (t : ℝ) : IsProbabilityMeasure (normalStep t) := by
  unfold normalStep
  infer_instance

instance planeNormal_prob (t : ℝ) : IsProbabilityMeasure (planeNormal t) := by
  unfold planeNormal
  infer_instance

def planePDF (t : ℝ) (z : Plane) :=
  gaussianPDFReal 0 (2*t).toNNReal z.1 * gaussianPDFReal 0 (2*t).toNNReal z.2

theorem planePDF_nonneg (t : ℝ) (z : Plane) : 0 ≤ planePDF t z :=
  mul_nonneg (gaussianPDFReal_nonneg ..) (gaussianPDFReal_nonneg ..)

theorem planePDF_integrable (t : ℝ) : Integrable (planePDF t) :=
  Integrable.mul_prod (integrable_gaussianPDFReal ..) (integrable_gaussianPDFReal ..)

theorem planeNormal_density {t : ℝ} (ht : 0 < t) :
    planeNormal t = volume.withDensity (fun z => ENNReal.ofReal (planePDF t z)) := by
  have hv := (Real.toNNReal_pos.mpr (show 0 < 2*t by positivity)).ne'
  rw [planeNormal, normalStep, gaussianReal_of_var_ne_zero 0 hv,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
  congr 1
  funext z
  rw [planePDF, ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..)]
  rfl

theorem gaussian_heat_eq {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    gaussianPDFReal 0 (2*t).toNNReal (b-a) = varianceTwoHeatDensity t a b := by
  rw [gaussianPDFReal, varianceTwoHeatDensity, Real.coe_toNNReal _ (by positivity)]
  simp only [sub_zero, show 2 * Real.pi * (2 * t) = 4 * Real.pi * t by ring,
    show 2 * (2*t) = 4*t by ring]

theorem planePDF_heat {t : ℝ} (ht : 0 < t) (a b : Plane) :
    planePDF t (b-a) = varianceTwoHeatDensity t a.1 b.1 * varianceTwoHeatDensity t a.2 b.2 := by
  simp only [planePDF, Prod.fst_sub, Prod.snd_sub, gaussian_heat_eq ht]

def stepDensity (p : Partition L d) (z : Fin d → Plane) := ∏ i, planePDF (p.width i) (z i)

theorem stepDensity_nonneg (p : Partition L d) (z : Fin d → Plane) : 0 ≤ stepDensity p z :=
  Finset.prod_nonneg fun _ _ => planePDF_nonneg ..

@[fun_prop] theorem stepDensity_measurable (p : Partition L d) : Measurable (stepDensity p) := by
  unfold stepDensity planePDF
  fun_prop

theorem stepDensity_law (p : Partition L d) :
    Measure.pi (fun i => planeNormal (p.width i)) =
      volume.withDensity (fun z => ENNReal.ofReal (stepDensity p z)) := by
  apply Measure.pi_eq
  intro s hs
  have hi := Integrable.fintype_prod (μ := fun i => (volume : Measure Plane).restrict (s i))
    (fun i => (planePDF_integrable (p.width i)).restrict)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change (∫⁻ z in Set.univ.pi s, ENNReal.ofReal (stepDensity p z)
    ∂Measure.pi (fun _ => (volume : Measure Plane))) = _
  unfold stepDensity
  rw [Measure.restrict_pi_pi, ← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ (stepDensity_nonneg p)), integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (planePDF_nonneg _))]
  apply Finset.prod_congr rfl
  intro i _
  rw [planeNormal_density (p.width_pos i), withDensity_apply _ (hs i),
      ofReal_integral_eq_lintegral_ofReal (planePDF_integrable _).restrict
        (ae_of_all _ (planePDF_nonneg _))]

def stepLaw (p : Partition L d) : Measure (AmplitudePoints d) :=
  volume.prod (Measure.pi (fun i => planeNormal (p.width i)))

instance stepLaw_sigmaFinite (p : Partition L d) : SigmaFinite (stepLaw p) := by
  unfold stepLaw
  infer_instance

theorem stepLaw_density (p : Partition L d) :
    stepLaw p = volume.withDensity (fun w => ENNReal.ofReal (stepDensity p w.2)) := by
  rw [stepLaw, stepDensity_law, prod_withDensity_right (by fun_prop)]
  rfl

theorem stepLaw_transfer (p : Partition L d) (F : AmplitudePoints d → ℂ)
    (hi : Integrable F (stepLaw p)) :
    Integrable (fun w => (stepDensity p w.2 : ℂ) * F w) ∧
      (∫ w, (stepDensity p w.2 : ℂ) * F w) = ∫ w, F w ∂stepLaw p := by
  rw [stepLaw_density] at hi ⊢
  have hm : Measurable (fun w : AmplitudePoints d => (stepDensity p w.2).toNNReal) := by fun_prop
  constructor
  · have h := (integrable_withDensity_iff_integrable_smul hm).mp hi
    simpa only [NNReal.smul_def, Real.coe_toNNReal _ (stepDensity_nonneg _ _),
      Complex.real_smul] using h
  · rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) F]
    simp only [ENNReal.toReal_ofReal (stepDensity_nonneg _ _), Complex.real_smul]

end KPZJT
