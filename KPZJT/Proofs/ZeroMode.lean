import KPZJT.Proofs.Increments
import KPZJT.Proofs.SpectralMellin

noncomputable section

open MeasureTheory
namespace KPZJT

variable {L : ℝ} {d : ℕ}

def freeCumulant (p : Partition L d) (lam : Fin d → ℂ) : ℂ :=
  (∑ i, (p.width i : ℂ) * (lam i)^2) / 4

def normalizedFreeTilt (p : Partition L d) (lam : Fin d → ℂ) (f : Profile) : ℂ :=
  Complex.exp (-freeCumulant p lam) * incrementObservable p (fun i => lam i / 2) f

def gapNumeratorIntegrand (p : Partition L d) (u v : ℂ) (lam : Fin d → ℂ) (f : Profile) : ℂ :=
  Complex.exp (freeCumulant p lam - (u+v) * Real.log (pathArea L (-f)) -
    v * (pathEnd f : ℂ) + (∑ i, lam i * (p.increment f i : ℂ))/2)

theorem freeTilt_integral (hL : 0 < L) (p : Partition L d) (lam : Fin d → ℂ) :
    (∫ f, normalizedFreeTilt p lam f ∂wienerLaw L 2) = 1 := by
  unfold normalizedFreeTilt incrementObservable
  rw [integral_const_mul, wiener_increments hL p (fun i => lam i / 2) Finset.univ,
    ← Complex.exp_add]
  convert Complex.exp_zero using 2
  rw [neg_add_eq_zero, freeCumulant, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem gapNumerator_continuous (hL : 0 < L) (p : Partition L d) (u v : ℂ)
    (lam : Fin d → ℂ) : Continuous (gapNumeratorIntegrand p u v lam) := by
  have hc : Continuous fun f : Profile => Real.log (pathArea L (-f)) :=
    ((Geometry.continuous_pathArea L).comp continuous_neg).log fun _ => (area_pos hL _).ne'
  unfold gapNumeratorIntegrand pathEnd Partition.increment
  fun_prop

theorem brownianIntegrand_factor (p : Partition L d) (u v : ℂ) (lam : Fin d → ℂ)
    (b : Profile × Profile) :
    brownianIntegrand p u v lam b =
      gapNumeratorIntegrand p u v lam (gapAndFree b).1 *
        normalizedFreeTilt p lam (gapAndFree b).2 := by
  unfold brownianIntegrand gapNumeratorIntegrand gapAndFree normalizedFreeTilt incrementObservable
  simp only [← Complex.exp_add]
  congr 1
  have h : (∑ i, lam i * (p.increment b.1 i : ℂ)) =
      (∑ i, lam i * (p.increment (gap b) i : ℂ))/2 +
      ∑ i, lam i / 2 * (p.increment (b.1+b.2) i : ℂ) := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [Partition.increment, gap]
    ring
  rw [h]
  ring

theorem gapNumerator_integral (hL : 0 < L) (p : Partition L d) (u v : ℂ)
    (lam : Fin d → ℂ) :
    Integrable (gapNumeratorIntegrand p u v lam) (wienerLaw L 2) ∧
      (∫ f, gapNumeratorIntegrand p u v lam f ∂wienerLaw L 2) = brownianNumerator p u v lam := by
  let F := gapNumeratorIntegrand p u v lam
  let G := normalizedFreeTilt p lam
  let P := wienerLaw L 2
  have hc : Continuous (fun b : Profile × Profile => F b.1 * G b.2) :=
    ((gapNumerator_continuous hL p u v lam).comp continuous_fst).mul
      (continuous_const.mul ((continuous_incrementObservable p _).comp continuous_snd))
  have he : (fun b : Profile × Profile => F b.1 * G b.2) ∘ gapAndFree =
      brownianIntegrand p u v lam := funext fun b => (brownianIntegrand_factor p u v lam b).symm
  have hi : Integrable (fun b : Profile × Profile => F b.1 * G b.2) (P.prod P) := by
    rw [← (gapAndFree_preserving L).integrable_comp hc.aestronglyMeasurable, he]
    exact brownian_integrable hL p u v lam
  have hg : (∫ f, G f ∂P) = 1 := freeTilt_integral hL p lam
  constructor
  · have hint := hi.integral_prod_left
    simp only [integral_const_mul, hg, mul_one] at hint
    exact hint
  · have h := integral_map (gapAndFree_preserving L).measurable.aemeasurable
      (hc.aestronglyMeasurable (μ := (layerLaw L).map gapAndFree))
    rw [(gapAndFree_preserving L).map_eq, integral_prod_mul, freeTilt_integral hL,
      mul_one] at h
    simpa only [F, G, ← brownianIntegrand_factor, brownianNumerator] using h

theorem zeroMode_factor (hL : 0 < L) (p : Partition L d) (u v : ℂ) (lam : Fin d → ℂ)
    (x : ℝ) (f : Profile) :
    zeroModeIntegrand p u v lam (x,f) =
      gammaLogIntegrand (u+v) (Real.log (pathArea L (-f)) - x) *
        gapNumeratorIntegrand p u v lam f := by
  unfold zeroModeIntegrand gammaLogIntegrand gapNumeratorIntegrand freeCumulant
  rw [← Complex.exp_add, sub_eq_add_neg (Real.log _), Real.exp_add,
    Real.exp_log (area_pos hL _)]
  push_cast
  congr 1
  ring

theorem zeroMode_evaluation (hL : 0 < L) (p : Partition L d)
    (u v : ℂ) (lam : Fin d → ℂ) (hs : 0 < (u+v).re) :
    Integrable (zeroModeIntegrand p u v lam) (zeroModeReference L) ∧
    (∫ w, zeroModeIntegrand p u v lam w ∂zeroModeReference L) =
      Complex.Gamma (u+v) * brownianNumerator p u v lam := by
  have hc : Continuous (zeroModeIntegrand p u v lam) := by
    have harea := Geometry.continuous_pathArea L
    unfold zeroModeIntegrand pathEnd Partition.increment
    fun_prop
  obtain ⟨hi, he⟩ := gapNumerator_integral hL p u v lam
  have hint : Integrable (zeroModeIntegrand p u v lam) (zeroModeReference L) := by
    apply (integrable_prod_iff' hc.aestronglyMeasurable).mpr
    constructor
    · filter_upwards with f
      simp_rw [zeroMode_factor hL]
      exact ((gammaLogIntegrand_integrable hs).comp_sub_left _).mul_const _
    · simp_rw [zeroMode_factor hL, norm_mul, integral_mul_const,
        integral_sub_left_eq_self (fun x => ‖gammaLogIntegrand (u+v) x‖)]
      exact hi.norm.const_mul _
  refine ⟨hint, ?_⟩
  rw [zeroModeReference, integral_prod_symm _ hint]
  simp_rw [zeroMode_factor hL, integral_mul_const, integral_sub_left_eq_self,
    integral_gammaLogIntegrand hs, integral_const_mul, he]

end KPZJT
