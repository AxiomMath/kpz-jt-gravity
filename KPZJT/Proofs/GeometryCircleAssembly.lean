import KPZJT.Proofs.GeometryCircleWeights
import KPZJT.Proofs.GeometryEndpoint

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace KPZJT.Geometry

theorem projectiveHaar_mass : projectiveHaar univ = ∞ := by
  by_contra hfinite
  let C := (projectiveHaar univ).toReal + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  let r := Real.sqrt (C / (C+2))
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr₂ : r^2 = C/(C+2) := Real.sq_sqrt (div_nonneg hC.le (by positivity))
  have hr₂' : r^2 < 1 := by
    rw [hr₂,div_lt_one (by positivity)]
    linarith
  have hr₁ : r < 1 := by
    by_contra! h
    exact (not_le_of_gt hr₂') (by simpa using pow_le_pow_left₀ zero_le_one h (2 : ℕ))
  have hm : projectiveHaar {g | ‖g.1.val‖ ≤ r} = ENNReal.ofReal C := by
    rw [projectiveHaar_subdisk r hr hr₁,hr₂]
    congr 1
    have h := hC.ne'
    field_simp [show C+2 ≠ 0 by positivity]
    ring
  have h := measure_mono (subset_univ {g : ProjectiveGroup | ‖g.1.val‖ ≤ r}) (μ := projectiveHaar)
  rw [hm] at h
  have h' := ENNReal.toReal_mono hfinite h
  rw [ENNReal.toReal_ofReal hC.le] at h'
  dsimp only [C] at h'
  linarith

theorem unquotientedSchwarzian_mass_of_invariant {sig : ℝ} (hsig : 0 < sig)
    (hInv : ProjectivelyInvariant (unquotientedSchwarzian sig)) :
    unquotientedSchwarzian sig univ = ∞ := by
  let μ := unquotientedSchwarzian sig
  let M := circleSchwarzian sig
  letI : SigmaFinite μ := sigmaFinite_unquotientedSchwarzian sig
  have hD : HaarDisintegrates μ M := haarDisintegrates_haarQuotient μ hInv
  obtain ⟨G,hG,hPoint,hInt⟩ := hD (fun _ => 1) measurable_const
  have hEq : G = fun _ => ∞ := by
    funext q
    induction q using Quot.ind with
    | mk φ =>
      change G (projectiveOrbit φ) = _
      rw [hPoint,lintegral_const,projectiveHaar_mass,one_mul]
  rw [hEq,lintegral_const,lintegral_const,one_mul] at hInt
  have hN : M univ ≠ 0 := by
    intro hm
    rw [hm,mul_zero] at hInt
    exact unquotientedSchwarzian_ne_zero hsig (Measure.measure_univ_eq_zero.mp hInt)
  rw [ENNReal.top_mul hN] at hInt
  exact hInt

theorem circlePartition_pos {sig : ℝ} (hsig : 0 < sig) : 0 < circlePartition sig :=
  mul_pos (Real.rpow_pos_of_pos (div_pos (mul_pos two_pos Real.pi_pos) hsig) _) (Real.exp_pos _)

theorem circleConstruction_of_invariant_mass {L variance : ℝ} (hL : 0 < L) (hvar : 0 < variance)
    (u v : ℝ)
    (hInv : ProjectivelyInvariant (unquotientedSchwarzian (circleVariance variance L)))
    (hMass : circleSchwarzian (circleVariance variance L) univ =
      ENNReal.ofReal (circlePartition (circleVariance variance L))) :
    CircleConstruction L variance u v := by
  let sig := circleVariance variance L
  let μ := unquotientedSchwarzian sig
  let M := circleSchwarzian sig
  have hsig : 0 < sig := mul_pos hvar hL
  letI : SigmaFinite μ := sigmaFinite_unquotientedSchwarzian sig
  have hGap := gapCircleConstruction_eq_unquotiented hL hvar u v
  refine ⟨hGap,?_,inferInstance,unquotientedSchwarzian_mass_of_invariant hsig hInv,hInv,
    haarOrbitWindow,haarDisintegrates_haarQuotient μ hInv,fun _ hQ => haarDisintegrates_unique hQ,
    hMass,⟨hMass ▸ ENNReal.ofReal_lt_top⟩,?_,?_⟩
  · filter_upwards [endpointConditionedLaw_endpoints L variance (u+v) 0] with η hη
    exact fun θ => circleClock_identities hL η hη.1 hη.2 θ
  · have hp := circlePartition_pos hsig
    constructor
    change ENNReal.ofReal (circlePartition sig)⁻¹ * M univ = 1
    rw [hMass,← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne',ENNReal.ofReal_one]
  · intro u' v'
    rw [gapCircleConstruction_eq_unquotiented hL hvar u' v',hGap]
    exact ⟨rfl,rfl⟩

theorem circleGeometry_of_invariant_mass {L variance : ℝ} (hL : 0 < L) (hvar : 0 < variance)
    (u v : ℝ)
    (hInv : ProjectivelyInvariant (unquotientedSchwarzian (circleVariance variance L)))
    (hMass : circleSchwarzian (circleVariance variance L) univ =
      ENNReal.ofReal (circlePartition (circleVariance variance L))) :
    CircleGeometry L variance u v :=
  ⟨projectiveCircleAction,normalizedProjectiveHaar,circleObstructions hL hvar u v,
    canonicalEndpointConditioning hL hvar u v,circleConstruction_of_invariant_mass hL hvar u v hInv hMass,
    endpointPowerObstruction_of_invariant hL hvar u v hInv⟩

end KPZJT.Geometry
