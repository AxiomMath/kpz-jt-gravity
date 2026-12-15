module

public import KPZJT.Defs.GeometryInterval

/-! The exact interval law, cutting rules, and constrained variational statement. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology Asymptotics

namespace KPZJT.Geometry

/-- thm:interval-pushforward, L5067–5085 and eq:reparam-exact-identities, L5096–5101.
The derivative chart identities and C¹ homeomorphism. -/
def IntervalClockIdentities (L : ℝ) : Prop :=
  (∃ e : AnchoredProfile ≃ₜ IntervalDiffeomorphism,
    (∀ η, e η = intervalClock η.val) ∧ (∀ φ, e.symm φ = inverseIntervalClock φ)) ∧
  ∀ η : AnchoredProfile,
    let A := pathArea L η.val
    let φ := intervalClock η.val
    areaAt L η.val 1 = A ∧
      (∀ t, intervalValue φ t = areaAt L η.val t / A) ∧
      (∀ t, intervalDerivative L φ t = Real.exp (η.val t) / A) ∧
      intervalDerivativeEnergy L φ = quadraticArea L η.val / A^2

/-- eq:reparam-densities, L5074–5085. Raw pushforward and the stationary-gap
specialization at variance two. -/
def RawIntervalTransport (L variance u v : ℝ) : Prop :=
  Integrable (rawGapWeight L u v) (wienerLaw L variance) ∧
    0 < rawZ L variance u v ∧
    IsProbabilityMeasure (rawGapLaw L variance u v) ∧
    rawIntervalLaw L variance u v = (intervalMS L variance).withDensity
      (fun φ => ENNReal.ofReal (intervalEndpointWeight L u v φ / rawZ L variance u v)) ∧
    (variance = 2 → rawGapLaw L variance u v = (tiltedLayerLaw L u v).map (fun p => -gap p))

/-- eq:reparam-densities, L5074–5085 and thm:main-length, L1038–1046.
Suppressive pushforward, with the same normalizing constant before and after the clock map. -/
def SuppressiveIntervalTransport (L variance u v : ℝ) : Prop :=
  Integrable (suppressiveGapWeight L variance u v) (wienerLaw L variance) ∧
    0 < suppressiveZ L variance u v ∧
    IsProbabilityMeasure (suppressiveGapLaw L variance u v) ∧
    suppressiveIntervalLaw L variance u v = (intervalMS L variance).withDensity
      (fun φ => ENNReal.ofReal (intervalSuppressiveWeight L variance u v φ /
        suppressiveZ L variance u v))

/-- thm:interval-pushforward, L5067–5085. Both transports and the chart properties. -/
def IntervalTransport (L variance u v : ℝ) : Prop :=
  IntervalClockIdentities L ∧ RawIntervalTransport L variance u v ∧
    SuppressiveIntervalTransport L variance u v

/-- prop:area-endpoint, L5385–5396. Joint density under the quadratic weight before
the endpoint tilt and area power are applied. -/
def WeightedAreaEndpointLaw (L variance : ℝ) : Prop :=
  ((wienerLaw L variance).withDensity
    (fun η => ENNReal.ofReal (suppressiveFactor L variance η))).map
      (fun η => (pathArea L η, pathEnd η)) =
    (volume.prod volume).withDensity (fun p =>
      ENNReal.ofReal (areaEndpointDensity L variance p.1 p.2))

/-- thm:length-exact, L5465–5479. Normalization and the two laws of the length. -/
def ExactLengthLaw (L variance u v : ℝ) : Prop :=
  0 < lengthI u v (lengthTau L variance) ∧
    Measurable (lengthDensity L variance u v) ∧
    (∀ ℓ > 0, 0 < lengthDensity L variance u v ℓ) ∧
    suppressiveZ L variance u v = exactSuppressiveNormalization L variance u v ∧
    (suppressiveGapLaw L variance u v).map (lengthValue L) =
      volume.withDensity (fun ℓ => ENNReal.ofReal (lengthDensity L variance u v ℓ)) ∧
    (suppressiveIntervalLaw L variance u v).map (intervalLength L) =
      volume.withDensity (fun ℓ => ENNReal.ofReal (lengthDensity L variance u v ℓ))

/-- eq:intro-length-asymptotic, L1049–1057 and cor:length-all-orders, L5508–5523.
Positive leading coefficient, expansion through every finite order, and logarithmic rate. -/
def LengthExpansion (L variance u v : ℝ) : Prop :=
  0 < lengthAsymptoticConstant L variance u v ∧
    Asymptotics.IsEquivalent (𝓝[>] 0) (lengthDensity L variance u v)
      (fun ℓ => lengthAsymptoticConstant L variance u v * ℓ ^ (v-u-1) *
        Real.exp (-lengthExponentConstant / (variance*ℓ))) ∧
    (∀ J : ℕ, Asymptotics.IsBigO (𝓝[>] 0)
      (fun ℓ => lengthF v (lengthDStar variance * ℓ / Real.pi) (lengthTau L variance) -
        lengthExpansionPolynomial L variance v J ℓ)
      (fun ℓ => ℓ^(J+1))) ∧
    Tendsto (fun ℓ => variance * ℓ * Real.log (lengthDensity L variance u v ℓ))
      (𝓝[>] 0) (𝓝 (-lengthExponentConstant))

/-- prop:length-disintegration, L5538–5549. The residual conditional weights and
the corresponding area-to-length change of variables. -/
def FixedLengthDisintegration (L variance u v : ℝ) : Prop :=
  let P := wienerLaw L variance
  let Q := suppressiveGapLaw L variance u v
  P.map (pathArea L) = volume.withDensity
    (fun a => ENNReal.ofReal (referenceAreaDensity L variance a)) ∧
  IsConditionalLaw P (pathArea L) id (fun η => referenceAreaKernel L variance (pathArea L η)) ∧
  IsConditionalLaw Q (pathArea L) id (fun η => fixedAreaKernel L variance v (pathArea L η)) ∧
  ∀ᵐ a ∂volume.restrict (Ioi (0 : ℝ)),
    0 < fixedAreaH L variance v a ∧
    Integrable (fixedAreaWeight L variance v a) (referenceAreaKernel L variance a) ∧
    lengthDensity L variance u v (Real.pi * a) =
      (1 / (Real.pi * suppressiveZ L variance u v)) *
        a ^ (-(u+v)) * referenceAreaDensity L variance a * fixedAreaH L variance v a

/-- prop:resampling, L5116–5139. The two resampling rules, the conditional laws on
the Mellin-augmented space, and the obstruction for S<0. -/
def SubintervalResampling (L variance u v : ℝ) : Prop :=
  (∀ a b, 0 < a → a < b → b < L →
    IsConditionalLaw (rawGapLaw L variance u v) (exterior L a b) (segment L a b)
      (resamplingKernel false L variance u v a b) ∧
    IsConditionalLaw (suppressiveGapLaw L variance u v) (exterior L a b) (segment L a b)
      (resamplingKernel true L variance u v a b)) ∧
  (0 < u+v →
    let μ := mellinAugmentation L variance u v
    IsProbabilityMeasure μ ∧ μ.map Prod.fst = rawGapLaw L variance u v ∧
    IsConditionalLaw μ Prod.fst Prod.snd
      (fun p => mellinRateLaw (u+v) (pathArea L p.1)) ∧
    ∀ a b, 0 < a → a < b → b < L →
      IsConditionalLaw μ (fun p => (p.2, exterior L a b p.1)) (fun p => segment L a b p.1)
        (fun p => mellinBridgeKernel L variance a b p.2 p.1)) ∧
  (u+v < 0 → ¬ ∃ μ : Measure ℝ, ∀ A > 0,
    ENNReal.ofReal (A ^ (-(u+v))) =
      ∫⁻ r in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-r*A)) ∂μ)

/-- thm:cutting, L5160–5188. Augmented reference convolution and generator,
terminal tilt, and the Markov transition probabilities of the suppressive process. -/
def AugmentedCutting (L variance u v : ℝ) : Prop :=
  (∀ p q r, cuttingProduct (cuttingProduct p q) r = cuttingProduct p (cuttingProduct q r)) ∧
  cuttingLaw variance 0 = Measure.dirac ((0,0,0) : AugmentedState) ∧
  (∀ s t, 0 ≤ s → 0 ≤ t → cuttingLaw variance (s+t) =
    ((cuttingLaw variance s).prod (cuttingLaw variance t)).map
      (fun pq => cuttingProduct pq.1 pq.2)) ∧
  (∀ (f : AugmentedState → ℝ) (p : AugmentedState),
    ContDiff ℝ 2 f → HasCompactSupport f →
    Tendsto (fun t => ((∫ q, f q ∂cuttingTransition variance t p) - f p) / t)
      (𝓝[>] 0) (𝓝 (cuttingGenerator variance f p))) ∧
  suppressiveGapLaw L variance u v = (wienerLaw L variance).withDensity
    (fun η => ENNReal.ofReal (cuttingTerminalWeight variance u v (cuttingState L L η) /
      suppressiveZ L variance u v)) ∧
  (∀ t p, 0 ≤ t → t < L → CuttingReachable t p →
    0 < cuttingH L variance u v t p ∧ cuttingH L variance u v t p < ∞) ∧
  ∀ s t, 0 ≤ s → s < t → t ≤ L →
    (∀ p, CuttingReachable s p →
      (∫⁻ q, cuttingH L variance u v t q ∂cuttingTransition variance (t-s) p) =
        cuttingH L variance u v s p ∧
      IsProbabilityMeasure (cuttingTiltedTransition L variance u v s t p)) ∧
    IsConditionalLaw (wienerLaw L variance) (segment L 0 s) (cuttingState L t)
      (fun η => cuttingTransition variance (t-s) (cuttingState L s η)) ∧
    IsConditionalLaw (suppressiveGapLaw L variance u v) (segment L 0 s) (cuttingState L t)
      (fun η => cuttingTiltedTransition L variance u v s t (cuttingState L s η))

/-- thm:cutting, L5204–5216. For two successive anchored pieces, the law of the two
pieces and the two formulas for the glued interval map. -/
def IntervalGluing (L variance u v : ℝ) : Prop :=
  ∀ a, 0 < a → a < L →
    let F := fun η => (segment L 0 a η, (anchor (segment L a L η)).val)
    let P := (wienerLaw a variance).prod (wienerLaw (L-a) variance)
    (suppressiveGapLaw L variance u v).map F =
      P.withDensity (fun p => ENNReal.ofReal
        (cuttingTerminalWeight variance u v
          (cuttingProduct (cuttingState a a p.1) (cuttingState (L-a) (L-a) p.2)) /
            suppressiveZ L variance u v)) ∧
    ∀ η : AnchoredProfile,
      let p := F η.val
      let r := pathArea a p.1 / (pathArea a p.1 + Real.exp (pathEnd p.1)*pathArea (L-a) p.2)
      let φ := intervalClock η.val
      (∀ t : unitInterval,
        intervalValue φ (clampUnit (a*(t : ℝ)/L)) = r * intervalValue (intervalClock p.1) t) ∧
      (∀ t : unitInterval,
        intervalValue φ (clampUnit ((a+(L-a)*(t : ℝ))/L)) =
          r + (1-r) * intervalValue (intervalClock p.2) t) ∧
      (r * intervalDerivative a (intervalClock p.1) 1 =
        (1-r) * intervalDerivative (L-a) (intervalClock p.2) 0)

/-- thm:assembly, L5882–5886, and its cited results in L5904–5905.
The interval transport, exact length and all-orders expansion, and augmented cutting. -/
def IntervalGeometry (L variance u v : ℝ) : Prop :=
  IntervalTransport L variance u v ∧ ExactLengthLaw L variance u v ∧
  LengthExpansion L variance u v ∧ AugmentedCutting L variance u v ∧ IntervalGluing L variance u v

/-- thm:main-length, L1038–1058. Exact pushforward, positive normalization,
length density and asymptotics at every finite order, and variational rate. -/
def MainLengthClaim : Prop :=
  ∀ (L variance u v : ℝ), 0 < L → 0 < variance →
    SuppressiveIntervalTransport L variance u v ∧
      ExactLengthLaw L variance u v ∧ LengthExpansion L variance u v ∧ VariationalLimit L

/-- thm:variational, L5565–5583 and S-sl:thm:LL-variational, L10720–10735.
Constrained small-area limit and unique half-line minimizing profile. -/
def VariationalClaim : Prop :=
  ∀ (L : ℝ), 0 < L → VariationalLimit L ∧ HalfLineMinimum

end KPZJT.Geometry
