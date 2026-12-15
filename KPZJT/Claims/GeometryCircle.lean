module

public import KPZJT.Defs.GeometryCircle
public import KPZJT.Claims.Geometry

/-! The projective action, conditional bridge construction and Haar-disintegrated circle result. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace KPZJT.Geometry

/-- thm:known-Schwarzian, L2428–2433, L2459–2467 and BLW (33)–(35).
The real PSL action on the circle in the disk chart, its derivative, and the
equivalence of the geometric orbit relation with equality in the quotient. -/
def ProjectiveCircleAction : Prop :=
  (∀ g, ∃ a b c d, RepresentsProjectiveMatrix g a b c d) ∧
  (∀ a b c d : ℝ, a*d-b*c = 1 → ∃! g, RepresentsProjectiveMatrix g a b c d) ∧
  (∀ g h k, projectiveProduct (projectiveProduct g h) k =
    projectiveProduct g (projectiveProduct h k)) ∧
  (∀ g, projectiveProduct projectiveIdentity g = g ∧
    projectiveProduct g projectiveIdentity = g ∧
    projectiveProduct (projectiveInverse g) g = projectiveIdentity ∧
    projectiveProduct g (projectiveInverse g) = projectiveIdentity) ∧
  Continuous (fun p : ProjectiveGroup × ProjectiveGroup => projectiveProduct p.1 p.2) ∧
  Continuous projectiveInverse ∧
  (∀ g h t, projectivePoint (projectiveProduct g h) t =
    projectivePoint g (projectivePoint h t)) ∧
  (∀ φ, projectivePostcompose projectiveIdentity φ = φ) ∧
  (∀ g h φ, projectivePostcompose (projectiveProduct g h) φ =
    projectivePostcompose g (projectivePostcompose h φ)) ∧
  (∀ g φ t, circleValue (projectivePostcompose g φ) t = projectivePoint g (circleValue φ t)) ∧
  (∀ g φ t, circleDerivative (projectivePostcompose g φ) t =
    projectiveDerivative g (circleValue φ t) * circleDerivative φ t) ∧
  Continuous (fun p : ProjectiveGroup × CircleDiffeomorphism => projectivePostcompose p.1 p.2) ∧
  (∀ φ ψ, projectiveOrbit φ = projectiveOrbit ψ ↔ ProjectiveRelated φ ψ) ∧
  (∃ e : (ProjectiveGroup × CircleGaugeSlice) ≃ₜ CircleDiffeomorphism,
    ∀ p, e p = projectivePostcompose p.1 p.2.val)

/-- thm:known-Schwarzian, L2459–2467 and referenced BLW (35).
The BLW coordinate density is a two-sided Haar measure, with the exact mass
of every subdisk of radius r. -/
def NormalizedProjectiveHaar : Prop :=
  SigmaFinite projectiveHaar ∧
  (∀ g, Measure.map (projectiveProduct g) projectiveHaar = projectiveHaar ∧
    Measure.map (fun h => projectiveProduct h g) projectiveHaar = projectiveHaar) ∧
  (∀ r : ℝ, 0 ≤ r → r < 1 →
    projectiveHaar {g | ‖g.1.val‖ ≤ r} = ENNReal.ofReal (2*r^2 / (1-r^2)))

/-- thm:known-Schwarzian, L2459–2467. Invariance under projective postcomposition. -/
def ProjectivelyInvariant (μ : Measure CircleDiffeomorphism) : Prop :=
  ∀ g, μ.map (projectivePostcompose g) = μ

/-- prop:circle-obstructions, L5653–5656 and eq:circle-action-sign, L5667–5679.
The local Schwarzian chain rule and integrated smooth-path sign. The integrated
formula uses its continuous extension through the poles of tan. -/
def SmoothSchwarzianSign (L variance : ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ 3 φ → (∀ x, φ (x+L) = φ x + 1) →
    (∀ x, 0 < deriv φ x) →
    (∀ x, Real.cos (Real.pi * φ x) ≠ 0 →
      schwarzianDerivative (fun y => Real.tan (Real.pi * φ y)) x =
        schwarzianDerivative φ x + 2*Real.pi^2*(deriv φ x)^2) ∧
    (1/variance) *
      (∫ x in (0 : ℝ)..L, schwarzianDerivative φ x + 2*Real.pi^2*(deriv φ x)^2) =
      -(1/(2*variance)) * (∫ x in (0 : ℝ)..L, (deriv (fun x => Real.log (deriv φ x)) x)^2) +
        thermalCoefficient variance * (∫ x in (0 : ℝ)..L, (deriv φ x)^2)

/-- prop:circle-obstructions, L5649–5664 and L5687–5690. Endpoint mismatch,
opposite thermal signs, and the projective change of representative length. -/
def CircleObstructions (L variance u v : ℝ) : Prop :=
  SmoothSchwarzianSign L variance ∧
  (∀ᵐ φ ∂rawIntervalLaw L variance u v, intervalDerivative L φ 1 ≠ intervalDerivative L φ 0) ∧
  (∀ᵐ φ ∂suppressiveIntervalLaw L variance u v, intervalDerivative L φ 1 ≠ intervalDerivative L φ 0) ∧
  (∀ φ : CircleDiffeomorphism, circleDerivative φ 1 = circleDerivative φ 0) ∧
  (∀ c : ℝ, ∀ hc : 0 < c, ∀ φ : CircleDiffeomorphism, φ.1 = 0 →
    circleRepresentativeLength L (projectivePostcompose (projectiveDilation c hc) φ) =
      circleRepresentativeLength L φ / c) ∧
  (∃ g φ, circleRepresentativeLength L (projectivePostcompose g φ) ≠ circleRepresentativeLength L φ)

/-- lem:bridge-conditioning, L5716–5740. Weakly continuous disintegration at all
endpoint values with full-support endpoint law, and the exact untilting identity. -/
def CanonicalEndpointConditioning (L variance u v : ℝ) : Prop :=
  let sig := circleVariance variance L
  let S := u+v
  let Q := rawGapLaw L variance u v
  let Qbr := conditionedGapBridge L variance u v
  IsConditionalLaw Q pathEnd id (fun η => endpointConditionedLaw L variance S (pathEnd η)) ∧
  (∀ z, IsProbabilityMeasure (endpointConditionedLaw L variance S z) ∧
    (∀ᵐ η ∂endpointConditionedLaw L variance S z, η 0 = 0 ∧ pathEnd η = z)) ∧
  (∀ f : BoundedContinuousFunction Profile ℝ,
    Continuous fun z => ∫ η, f η ∂endpointConditionedLaw L variance S z) ∧
  Q.map pathEnd = volume.withDensity (fun z => ENNReal.ofReal
    ((Real.exp (-z^2/(2*sig) + v*z) / Real.sqrt (2*Real.pi*sig)) *
      (∫ η, (pathArea L η)^(-S) ∂bridgeLaw L variance z) / rawZ L variance u v)) ∧
  (∀ U : Set ℝ, IsOpen U → U.Nonempty → 0 < (Q.map pathEnd) U) ∧
  0 < bridgeZ L variance S ∧
  Integrable (fun η => (pathArea L η)^(-S)) (bridgeLaw L variance 0) ∧
  Qbr.withDensity (fun η => ENNReal.ofReal (bridgeZ L variance S * (pathArea L η)^S)) =
    bridgeLaw L variance 0

/-- prop:bridge-parameters, L5816–5835. Keeping the area power gives the explicit
density L^(−S) Φ′(0)^S. A nonzero exponent breaks projective invariance. -/
def EndpointPowerObstruction (L variance u v : ℝ) : Prop :=
  let S := u+v
  let μ := unquotientedSchwarzian (circleVariance variance L)
  tiltedCircleConstruction L variance u v =
    μ.withDensity (fun φ => ENNReal.ofReal (L^(-S) * retainedEndpointPower S φ)) ∧
  (∀ (g : ProjectiveGroup) (φ : CircleDiffeomorphism),
    retainedEndpointPower S (projectivePostcompose g φ) =
      (projectiveDerivative g φ.1)^S * retainedEndpointPower S φ) ∧
  (S ≠ 0 → (∃ g φ, retainedEndpointPower S (projectivePostcompose g φ) ≠
      retainedEndpointPower S φ) ∧ ¬ ProjectivelyInvariant (tiltedCircleConstruction L variance u v)) ∧
  (S = 0 → conditionedGapBridge L variance u v = bridgeLaw L variance 0 ∧
    tiltedCircleConstruction L variance u v = μ)

/-- thm:circle-construction, L5768–5778 and Remark, L5808–5813, citing BLW
arXiv:2406.17068 (35) and (87). The window lies in a precompact disk region on each
orbit. Its Haar integral is constant on that orbit, positive and finite, which
gives an explicit Haar-mass-one test. -/
def HaarOrbitWindow : Prop :=
  Measurable normalizedQuotientWindow ∧
  (∀ φ, ∃ r : ℝ, 0 < r ∧ r < 1 ∧
    ∀ g, quotientWindow (projectivePostcompose g φ) ≠ 0 → ‖g.1.val‖ ≤ r) ∧
  (∀ g φ, quotientWindowHaarMass (projectivePostcompose g φ) = quotientWindowHaarMass φ) ∧
  (∀ φ, 0 < quotientWindowHaarMass φ ∧ quotientWindowHaarMass φ < ∞ ∧
    (∫⁻ g, normalizedQuotientWindow (projectivePostcompose g φ) ∂projectiveHaar) = 1)

/-- thm:circle-construction, L5757–5779. Identification with the BLW bridge
measure and uniqueness, mass, and normalization of the Haar-disintegrated quotient. -/
def CircleConstruction (L variance u v : ℝ) : Prop :=
  let sig := circleVariance variance L
  let μ := unquotientedSchwarzian sig
  let M := circleSchwarzian sig
  gapCircleConstruction L variance u v = μ ∧
  (∀ᵐ η ∂conditionedGapBridge L variance u v, ∀ θ,
    (∀ t, circleValue (circleClock (η,θ)) t =
      θ + ((areaAt L η t / pathArea L η) : UnitCircle)) ∧
    (∀ t, circleDerivative (circleClock (η,θ)) t = L * Real.exp (η t) / pathArea L η) ∧
    circleEnergy (circleClock (η,θ)) = L * quadraticArea L η / (pathArea L η)^2) ∧
  SigmaFinite μ ∧ μ univ = ∞ ∧ ProjectivelyInvariant μ ∧
  HaarOrbitWindow ∧
  HaarDisintegrates μ M ∧
  (∀ Q, HaarDisintegrates μ Q → Q = M) ∧
  M univ = ENNReal.ofReal (circlePartition sig) ∧ IsFiniteMeasure M ∧
  IsProbabilityMeasure (circleSchwarzianProbability sig) ∧
  (∀ u' v',
    gapCircleConstruction L variance u' v' = gapCircleConstruction L variance u v ∧
    haarQuotient (gapCircleConstruction L variance u' v') = M)

/-- thm:assembly, L5887–5892, citing prop:circle-obstructions,
thm:circle-construction and prop:bridge-parameters at L5906–5908. -/
def CircleGeometry (L variance u v : ℝ) : Prop :=
  ProjectiveCircleAction ∧ NormalizedProjectiveHaar ∧
    CircleObstructions L variance u v ∧ CanonicalEndpointConditioning L variance u v ∧
    CircleConstruction L variance u v ∧ EndpointPowerObstruction L variance u v

end KPZJT.Geometry
