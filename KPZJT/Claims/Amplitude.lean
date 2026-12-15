module

public import KPZJT.Defs.Amplitude

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
namespace KPZJT

/-- `thm:main-amplitude`, L671–698; `prop:zero-mode`, L4568–4579. Entire numerator,
ordinary amplitude and its divergent range, unique entire division by Γ, and normalized law. -/
def AmplitudeClaim : Prop :=
  FeynmanKacClaim ∧
  ∀ {L : ℝ} (hL : 0 < L) {d : ℕ} (p : Partition L (d+1)),
    (∀ (u v : ℂ) (lam : Fin (d+1) → ℂ), Integrable (brownianIntegrand p u v lam) (layerLaw L)) ∧
    AnalyticOnNhd ℂ (fun z : ℂ × ℂ × (Fin (d+1) → ℂ) =>
      brownianNumerator p z.1 z.2.1 z.2.2) univ ∧
    (∀ (u v : ℂ) (lam : Fin (d+1) → ℂ), 0 < (u+v).re →
      Integrable (amplitudeIntegrand p u v lam) ∧
      Integrable (zeroModeIntegrand p u v lam) (zeroModeReference L) ∧
      ordinaryAmplitude p u v lam = (∫ w, zeroModeIntegrand p u v lam w ∂zeroModeReference L) ∧
      ordinaryAmplitude p u v lam = Complex.Gamma (u+v) * regularizedAmplitude p u v lam) ∧
    (∀ (u v : ℝ) (lam : Fin (d+1) → ℝ), u+v ≤ 0 →
      amplitudeMass p u v (fun i => (lam i : ℂ)) = ⊤) ∧
    (∃! F, IsAmplitudeContinuation p F) ∧
    IsAmplitudeContinuation p (fun z => regularizedAmplitude p z.1 z.2.1 z.2.2) ∧
    (∀ u v lam, regularizedAmplitude p u v lam = brownianNumerator p u v lam) ∧
    (∀ (u v : ℝ) (lam : Fin (d+1) → ℂ),
      0 < brownianZ L u v ∧ IsProbabilityMeasure (profileLaw L u v) ∧
      regularizedAmplitude (oneBlock L hL) u v 0 = (brownianZ L u v : ℂ) ∧
      stationaryTransform p u v lam =
        regularizedAmplitude p u v lam / regularizedAmplitude (oneBlock L hL) u v 0)

end KPZJT
