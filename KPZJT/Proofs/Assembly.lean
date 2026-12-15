module

public import KPZJT.Statements

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped ENNReal

namespace KPZJT

theorem area_pos {L : ℝ} (hL : 0 < L) (f : Profile) : 0 < pathArea L f := by
  rw [← Geometry.areaAt_terminal_eq_pathArea]
  exact mul_pos hL (Geometry.exponentialUnitArea_pos f)

theorem layerWeight_pos {L : ℝ} (hL : 0 < L) (u v : ℝ) (b : Profile × Profile) :
    0 < layerWeight L u v b :=
  mul_pos (Real.rpow_pos_of_pos (area_pos hL _) _) (Real.exp_pos _)

theorem brownianIntegrand_real {L : ℝ} {d : ℕ} (hL : 0 < L)
    (p : Partition L d) (u v : ℝ) (lam : Fin d → ℂ) (b : Profile × Profile) :
    brownianIntegrand p u v lam b =
      (layerWeight L u v b : ℂ) * incrementObservable p lam b.1 := by
  unfold brownianIntegrand layerWeight
  rw [Real.rpow_def_of_pos (area_pos hL _), ← Real.exp_add, Complex.ofReal_exp]
  push_cast
  congr 2
  ring

theorem continuous_incrementObservable {L : ℝ} {d : ℕ} (p : Partition L d)
    (lam : Fin d → ℂ) : Continuous (incrementObservable p lam) := by
  unfold incrementObservable Partition.increment
  fun_prop

theorem integrable_observable_of_numerator {L : ℝ} {d : ℕ} (hL : 0 < L)
    (p : Partition L d) (u v : ℝ) (lam : Fin d → ℂ)
    (hZ : 0 < brownianZ L u v)
    (hi : Integrable (brownianIntegrand p u v lam) (layerLaw L)) :
    Integrable (incrementObservable p lam) (profileLaw L u v) := by
  have hw : Integrable (layerWeight L u v) (layerLaw L) := by
    by_contra hn
    exact hZ.ne' (integral_undef hn)
  rw [profileLaw, integrable_map_measure
    (continuous_incrementObservable p lam).aestronglyMeasurable measurable_fst.aemeasurable,
    tiltedLayerLaw, integrable_withDensity_iff_integrable_smul₀'
      (hw.div_const _).aemeasurable.ennreal_ofReal (by simp)]
  apply (hi.div_const (brownianZ L u v : ℂ)).congr
  exact Eventually.of_forall fun b => by
    dsimp only [Function.comp_apply]
    rw [brownianIntegrand_real hL, ENNReal.toReal_ofReal
      (div_nonneg (layerWeight_pos hL u v b).le hZ.le), Complex.real_smul]
    simp only [Function.comp_apply, Complex.ofReal_div]
    ring

theorem assembleContinuum (stationarity : StationarityClaim)
    (amp : AmplitudeClaim) (barnes : BarnesContourClaim) : AssemblyContinuum := by
  refine ⟨stationarity, ?_⟩
  intro L hL d p
  obtain ⟨hi, ha, ho, _, _, _, he, hr⟩ := amp.2 hL p
  let one := oneBlock L hL
  obtain ⟨_, _, ho₁, _, _, _, he₁, _⟩ := amp.2 hL one
  refine ⟨resolveFromPackage barnes amp hL p, resolveFromPackage barnes amp hL one,
    hi, ha, ?_⟩
  intro u v lam
  obtain ⟨hz, _, hden, hT⟩ := hr u v lam
  have hn : regularizedAmplitude one u v 0 ≠ 0 := by
    rw [show regularizedAmplitude one u v 0 = _ from hden]
    exact_mod_cast hz.ne'
  obtain ⟨hb, hratio⟩ := (barnes L hL d p).2.2.2.2.2 u v lam
  refine ⟨hz, integrable_observable_of_numerator hL p u v lam hz (hi _ _ _),
    (he₁ _ _ _).symm.trans hden, ?_, hn, hT, hb, hratio.symm, ?_⟩
  · exact hT.trans (by rw [he, he₁])
  intro hs
  have hc : 0 < ((u : ℂ) + v).re := by simpa
  obtain ⟨hp, _, _, hp'⟩ := ho u v lam hc
  obtain ⟨h1, _, _, h1'⟩ := ho₁ u v 0 hc
  have hg := Complex.Gamma_ne_zero_of_re_pos hc
  exact ⟨hp, h1, h1'.symm ▸ mul_ne_zero hg hn,
    hT.trans (by rw [hp', h1', mul_div_mul_left _ _ hg])⟩

theorem assemblePaper (stationarity : StationarityClaim) (amp : AmplitudeClaim)
    (barnes : BarnesContourClaim) (finite : AssemblyFiniteContours)
    (transfer : AssemblyTransfer) (interval : ∀ L variance : ℝ, 0 < L → 0 < variance →
      ∀ u v : ℝ, Geometry.IntervalGeometry L variance u v)
    (circle : AssemblyCircle) (variational : Geometry.VariationalClaim) :
    KPZJT.PaperFullTarget :=
  ⟨assembleContinuum stationarity amp barnes, finite, transfer,
    ⟨fun L hL u v => ((interval L 2 hL (by norm_num) u v).1.2.1.2.2.2.2 rfl).symm,
      interval⟩, circle, amp, barnes, variational⟩

end KPZJT
