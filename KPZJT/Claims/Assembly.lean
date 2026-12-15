module

public import KPZJT.Claims.Amplitude
public import KPZJT.Claims.Finite
public import KPZJT.Claims.FiniteLimit
public import KPZJT.Claims.SpectralContour
public import KPZJT.Claims.SpectralDictionary
public import KPZJT.Claims.SpectralTransfer
public import KPZJT.Claims.GeometryCircle
public import KPZJT.Defs.Robin

/-! The five mathematical assertions assembled in §12. -/

@[expose] public section

namespace KPZJT

/-- `def:regularized-amplitude`, L4597–4603 and `thm:assembly`, L5853–5860.
Both selected continuations realize their unique graphs. The ordinary amplitude starts
on the whole half-space of absolute convergence. -/
def ResolvedRegularization {L d} (hL : 0 < L) (p : Partition L (d+1)) : Prop :=
  ResolvedBarnes hL p ∧
  (∀ (u v : ℂ) (lam : Fin (d+1) → ℂ), 0 < (u+v).re →
    MeasureTheory.Integrable (amplitudeIntegrand p u v lam)) ∧
  (∃! F, IsAmplitudeContinuation p F) ∧
  IsAmplitudeContinuation p (fun z => regularizedAmplitude p z.1 z.2.1 z.2.2)

/-- `thm:main-contour`, L840–854 and `thm:main-amplitude`, L671–698. Project both
resolutions from the two analytic claims at a common partition. -/
theorem resolveFromPackage (contours : BarnesContourClaim) (amp : AmplitudeClaim)
    {L d} (hL : 0 < L) (p : Partition L (d+1)) : ResolvedRegularization hL p := by
  obtain ⟨_, _, integrals, _, uniqueA, realizedA, _⟩ := amp.2 hL p
  exact ⟨contours.resolve hL p, fun u v lam hs => (integrals u v lam hs).1, uniqueA, realizedA⟩

/-- `thm:assembly`, L5853–5860. The invariant transform is a ratio of Brownian numerators,
regularized amplitudes and regularized Barnes values, with both continuations realized
for numerator and denominator. A positive boundary sum also gives the ordinary ratio. -/
def AssemblyContinuum : Prop :=
  StationarityClaim ∧ ∀ {L : ℝ} (hL : 0 < L) {d : ℕ} (p : Partition L (d+1)),
    ResolvedRegularization hL p ∧ ResolvedRegularization hL (oneBlock L hL) ∧
    (∀ (u v : ℂ) (lam : Fin (d+1) → ℂ),
      MeasureTheory.Integrable (brownianIntegrand p u v lam) (layerLaw L)) ∧
    AnalyticOnNhd ℂ (fun z : ℂ × ℂ × (Fin (d+1) → ℂ) =>
      brownianNumerator p z.1 z.2.1 z.2.2) Set.univ ∧
    ∀ (u v : ℝ) (lam : Fin (d+1) → ℂ),
      let one := oneBlock L hL
      let transform := stationaryTransform p u v lam
      0 < brownianZ L u v ∧
      MeasureTheory.Integrable (incrementObservable p lam) (profileLaw L u v) ∧
      brownianNumerator one u v 0 = (brownianZ L u v : ℂ) ∧
      transform = brownianNumerator p u v lam / brownianNumerator one u v 0 ∧
      regularizedAmplitude one u v 0 ≠ 0 ∧
      transform = regularizedAmplitude p u v lam / regularizedAmplitude one u v 0 ∧
      barnesRegularized one u v 0 ≠ 0 ∧
      transform = barnesRegularized p u v lam / barnesRegularized one u v 0 ∧
      (0 < u+v →
        MeasureTheory.Integrable (amplitudeIntegrand p u v lam) ∧
        MeasureTheory.Integrable (amplitudeIntegrand one u v 0) ∧
        ordinaryAmplitude one u v 0 ≠ 0 ∧
        transform = ordinaryAmplitude p u v lam / ordinaryAmplitude one u v 0)

/-- `thm:assembly`, L5861–5872. Occupation and height ratios, the rational matrix at
resonances, removable normalized ratios, and all four parts of the scaling dictionary. -/
def AssemblyFiniteContours : Prop :=
  MainQContourClaim ∧ USWResonantClaim ∧ AWRemovableRatioClaim ∧ AWHeightGradingClaim ∧ DictionaryClaim

/-- `thm:assembly`, L5873–5881. The unique rational transfer, both static regimes,
the bulk and boundary limits, the oscillator pairing and the Bessel transform. -/
def AssemblyTransfer : Prop := FiniteTransferClaim ∧ ASEPLimitClaim ∧ ASEPLimitAllClaim ∧ TransferClaim

/-- `thm:assembly`, L5882–5886. The stationary gap is the variance-two specialization
of the raw interval law. The suppressive deformation has its own density and cutting rule. -/
def AssemblyInterval : Prop :=
  (∀ L : ℝ, 0 < L → ∀ u v : ℝ,
    (tiltedLayerLaw L u v).map (fun b => -gap b) = Geometry.rawGapLaw L 2 u v) ∧
  ∀ L variance : ℝ, 0 < L → 0 < variance → ∀ u v : ℝ,
    Geometry.IntervalGeometry L variance u v

/-- `thm:assembly`, L5887–5894. Obstructions and the canonical untilted, enhanced quotient. -/
def AssemblyCircle : Prop := ∀ L variance : ℝ, 0 < L → 0 < variance → ∀ u v : ℝ,
  Geometry.CircleGeometry L variance u v

end KPZJT
