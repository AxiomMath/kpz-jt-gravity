module

public import KPZJT.Defs.SpectralOperator
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Analytic.Basic

/-! Boundary amplitudes per unit volume in the free JT coordinate, §§1 and 8.1. -/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace KPZJT

/-- `eq:intro-amp-def`, L604–621; `eq:intro-amplitude`, L673–686. The coordinates of
the product kernel are the initial Liouville position and both final coordinates of each step. -/
abbrev AmplitudePoints (d : ℕ) := ℝ × (Fin d → ℝ × ℝ)

/-- `eq:intro-amp-def`, L604–621. Pin the initial free coordinate at zero. -/
def amplitudeVertices {d : ℕ} (w : AmplitudePoints d) : Fin (d+1) → ℝ × ℝ :=
  Fin.cons (w.1,0) w.2

/-- `eq:intro-amplitude`, L673–686; `eq:amplitude-Brownian`, L4546–4565.
Products of tilted transition densities, including both boundary insertions. -/
def amplitudeIntegrand {L d} (p : Partition L d) (u v : ℂ) (lam : Fin d → ℂ)
    (w : AmplitudePoints d) : ℂ :=
  let z := amplitudeVertices w
  Complex.exp (-u * w.1 - v * (z (Fin.last d)).1) *
    ∏ i : Fin d, tiltedJtKernel (lam i) (p.width i) (z i.castSucc) (z i.succ)

/-- `eq:intro-amplitude`, L673–686. Ordinary Lebesgue integral on its integrability domain. -/
def ordinaryAmplitude {L d} (p : Partition L d) (u v : ℂ) (lam : Fin d → ℂ) : ℂ :=
  ∫ w, amplitudeIntegrand p u v lam w

/-- `eq:amplitude-Brownian`, L4546–4565. Gap-path expression for the zero-mode
integrand with the independent free-coordinate Gaussian factor already integrated. -/
def zeroModeIntegrand {L d} (p : Partition L d) (u v : ℂ) (lam : Fin d → ℂ)
    (w : ℝ × Profile) : ℂ :=
  Complex.exp ((∑ i, (p.width i : ℂ) * (lam i)^2)/4 -
    (u+v)*w.1 - (Real.exp (-w.1) * pathArea L (-w.2) : ℝ) - v*pathEnd w.2 +
    (∑ i, lam i * (p.increment w.2 i : ℂ))/2)

/-- `eq:amplitude-Brownian`, L4546–4565. Lebesgue starting position, independent of the
variance-two Brownian gap increments. -/
def zeroModeReference (L : ℝ) : Measure (ℝ × Profile) := volume.prod (wienerLaw L 2)

/-- `prop:zero-mode`, L4568–4579. Absolute integral valued in the extended nonnegative reals.
For real insertions this is the unregularized positive integral even when it is infinite. -/
def amplitudeMass {L d} (p : Partition L d) (u v : ℂ) (lam : Fin d → ℂ) : ℝ≥0∞ :=
  ∫⁻ w, ‖amplitudeIntegrand p u v lam w‖ₑ

/-- `def:regularized-amplitude`, L4597–4603. An entire function extending the ordinary
Feynman–Kac boundary integral divided by Γ from its convergent half-space. -/
def IsAmplitudeContinuation {L d} (p : Partition L d) (F : ℂ × ℂ × (Fin d → ℂ) → ℂ) : Prop :=
  AnalyticOnNhd ℂ F Set.univ ∧ ∀ (u v : ℂ) (lam : Fin d → ℂ), 0 < (u+v).re →
    F (u,v,lam) = ordinaryAmplitude p u v lam / Complex.Gamma (u+v)

/-- `def:regularized-amplitude`, L4597–4603. Choose the continuation from the ordinary
integral. Unique existence and its value on all parameters are conclusions of `mainAmplitude`. -/
def regularizedAmplitude {L d} (p : Partition L d) (u v : ℂ) (lam : Fin d → ℂ) : ℂ :=
  Classical.epsilon (IsAmplitudeContinuation p) (u,v,lam)

/-- `eq:intro-HH`, L524–535; `eq:FK-KL-kernel`, L4724–4728. Concrete bridge kernels
represent the semigroups of the actual closed forms on continuous compactly supported tests. -/
def FeynmanKacClaim : Prop :=
  ∀ (t : ℝ≥0), 0 < t →
    (∀ (f : ℝ → ℂ) (hc : Continuous f) (hs : HasCompactSupport f),
      (fun a => (liouvilleSemigroup t (compactL2 f hc hs)) a) =ᵐ[volume]
        fun a => ∫ b : ℝ, (liouvilleKernel t a b : ℂ) * f b) ∧
    (∀ (f : ℝ × ℝ → ℂ) (hc : Continuous f) (hs : HasCompactSupport f),
      (fun a => (jtSemigroup t (compactL2 f hc hs)) a) =ᵐ[volume]
        fun a => ∫ b : ℝ × ℝ, (jtKernel t a b : ℂ) * f b)

end KPZJT
