module

public import KPZJT.Defs.Geometry
public import KPZJT.Defs.Brownian
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Kernel.CondDistrib

/-! Probability laws, resampling and the augmented interval cutting process. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace KPZJT.Geometry

/-- eq:intro-clock, L625–637, and eq:reparam-objects, L5048–5050.
The physical area is the same in the Brownian and clock coordinates. -/
theorem areaAt_terminal_eq_pathArea (L : ℝ) (η : Profile) :
    areaAt L η 1 = pathArea L η := by
  unfold areaAt pathArea
  congr 1
  change (∫ s in (0 : ℝ)..1, Real.exp (η (clampUnit s))) = _
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ← integral_subtype measurableSet_Icc]
  congr 1
  ext t
  change Real.exp (η (Set.projIcc 0 1 zero_le_one t.val)) = Real.exp (η t)
  rw [Set.projIcc_of_mem _ t.property]

/-- eq:intro-clock, L625–637. Length uses the physical Brownian area. -/
theorem lengthValue_eq_pi_pathArea (L : ℝ) (η : Profile) :
    lengthValue L η = Real.pi * pathArea L η := by
  unfold lengthValue
  rw [areaAt_terminal_eq_pathArea]

/-- eq:reparam-gap-laws, L5055–5065. Unnormalized density of the raw stationary gap. -/
def rawGapWeight (L u v : ℝ) (η : Profile) : ℝ :=
  (pathArea L η) ^ (-(u+v)) * Real.exp (v * pathEnd η)

/-- eq:intro-suppressive, L638–648, and eq:reparam-gap-laws, L5055–5065.
The suppressing thermal factor. -/
def suppressiveFactor (L variance : ℝ) (η : Profile) : ℝ :=
  Real.exp (-thermalCoefficient variance * quadraticArea L η / (pathArea L η)^2)

/-- eq:reparam-gap-laws, L5055–5065. Unnormalized density of the suppressive gap. -/
def suppressiveGapWeight (L variance u v : ℝ) (η : Profile) : ℝ :=
  rawGapWeight L u v η * suppressiveFactor L variance η

/-- eq:reparam-gap-laws, L5055–5065. Raw partition function Z⁰. -/
def rawZ (L variance u v : ℝ) : ℝ :=
  ∫ η, rawGapWeight L u v η ∂wienerLaw L variance

/-- eq:reparam-gap-laws, L5055–5065. Suppressive partition function Z⁻. -/
def suppressiveZ (L variance u v : ℝ) : ℝ :=
  ∫ η, suppressiveGapWeight L variance u v η ∂wienerLaw L variance

/-- eq:reparam-gap-laws, L5055–5065. The law Q⁰. -/
def rawGapLaw (L variance u v : ℝ) : Measure Profile :=
  (wienerLaw L variance).withDensity fun η =>
    ENNReal.ofReal (rawGapWeight L u v η / rawZ L variance u v)

/-- eq:reparam-gap-laws, L5055–5065. The law Q⁻. -/
def suppressiveGapLaw (L variance u v : ℝ) : Measure Profile :=
  (wienerLaw L variance).withDensity fun η =>
    ENNReal.ofReal (suppressiveGapWeight L variance u v η / suppressiveZ L variance u v)

/-- thm:interval-pushforward, L5052–5054 and L5067–5085. The reference interval
Malliavin–Shavgulidze measure. -/
def intervalMS (L variance : ℝ) : Measure IntervalDiffeomorphism :=
  (wienerLaw L variance).map intervalClock

/-- eq:reparam-densities, L5072–5085. The raw endpoint-weighted interval law. -/
def rawIntervalLaw (L variance u v : ℝ) : Measure IntervalDiffeomorphism :=
  (rawGapLaw L variance u v).map intervalClock

/-- eq:reparam-densities, L5072–5085. The suppressive interval law. -/
def suppressiveIntervalLaw (L variance u v : ℝ) : Measure IntervalDiffeomorphism :=
  (suppressiveGapLaw L variance u v).map intervalClock

/-- eq:reparam-densities, L5074–5085. The raw density before division by Z⁰. -/
def intervalEndpointWeight (L u v : ℝ) (φ : IntervalDiffeomorphism) : ℝ :=
  (intervalDerivative L φ 0)^u * (intervalDerivative L φ 1)^v

/-- eq:reparam-densities, L5074–5085. The suppressive density before division by Z⁻. -/
def intervalSuppressiveWeight (L variance u v : ℝ) (φ : IntervalDiffeomorphism) : ℝ :=
  intervalEndpointWeight L u v φ *
    Real.exp (-thermalCoefficient variance * intervalDerivativeEnergy L φ)

/-- prop:resampling, L5116–5139, and eq:length-disintegration, L5538–5549.
Regular conditional law tested on measurable rectangles. The kernel is parametrized by
the source sample, with probabilities and measurability given the observed σ-algebra. -/
def IsConditionalLaw {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure X) (obs : X → Y) (target : X → Z)
    (κ : X → Measure Z) : Prop :=
  Measurable obs ∧ Measurable target ∧
    (∀ᵐ x ∂μ, IsProbabilityMeasure (κ x)) ∧
    ∀ E, MeasurableSet E →
      Measurable[MeasurableSpace.comap obs inferInstance] (fun x => κ x E) ∧
      ∀ F, MeasurableSet F →
        μ (obs ⁻¹' F ∩ target ⁻¹' E) = ∫⁻ x in obs ⁻¹' F, κ x E ∂μ

/-- prop:resampling, L5116–5129. Restrict a gap to [a,b] and express it
in unit-time coordinates for that segment. -/
def segment (L a b : ℝ) (η : Profile) : Profile :=
  ⟨fun t => η (clampUnit ((a+(b-a)*(t : ℝ))/L)),
    η.continuous.comp (continuous_projIcc.comp (by fun_prop))⟩

/-- prop:resampling, L5116–5129. The exterior time set retains both cut endpoints. -/
def ExteriorTime (L a b : ℝ) :=
  {t : unitInterval // (t : ℝ) * L ≤ a ∨ b ≤ (t : ℝ) * L}

/-- prop:resampling, L5116–5129. The space of exterior times with its subspace topology. -/
instance instTopologyExteriorTime (L a b : ℝ) : TopologicalSpace (ExteriorTime L a b) :=
  inferInstanceAs (TopologicalSpace {t : unitInterval // (t : ℝ) * L ≤ a ∨ b ≤ (t : ℝ) * L})

/-- prop:resampling, L5116–5129. The exterior observation and its uniform Borel structure. -/
def exterior (L a b : ℝ) (η : Profile) : C(ExteriorTime L a b, ℝ) :=
  ⟨fun t => η t.val, η.continuous.comp continuous_subtype_val⟩

/-- prop:resampling, L5116–5119. An affine bridge between the two observed levels. -/
def bridgeBetween (duration variance x y : ℝ) : Measure Profile :=
  (bridgeLaw duration variance (y-x)).map fun f => f + ContinuousMap.const _ x

/-- eq:raw-resampling and eq:suppressive-resampling, L5121–5129. Reassemble
total area and quadratic area using the fixed exterior and a resampled interior. -/
def resampledAreas (L a b : ℝ) (η β : Profile) : ℝ × ℝ :=
  let w := segment L a b η
  (pathArea L η - pathArea (b-a) w + pathArea (b-a) β,
   quadraticArea L η - quadraticArea (b-a) w + quadraticArea (b-a) β)

/-- eq:raw-resampling and eq:suppressive-resampling, L5121–5129. The bridge tilt with
the observed exterior and the two endpoint values held fixed. -/
def resamplingWeight (suppressive : Bool) (L variance u v a b : ℝ) (η β : Profile) : ℝ :=
  let ab := resampledAreas L a b η β
  ab.1 ^ (-(u+v)) *
    (if suppressive then Real.exp (-thermalCoefficient variance * ab.2 / ab.1^2) else 1)

/-- eq:raw-resampling and eq:suppressive-resampling, L5121–5129. Normalize a bridge tilt
for the specified exterior. -/
def resamplingKernel (suppressive : Bool) (L variance u v a b : ℝ) (η : Profile) :
    Measure Profile :=
  let w := segment L a b η
  let ref := bridgeBetween (b-a) variance (w 0) (w 1)
  let weight := resamplingWeight suppressive L variance u v a b η
  let Z := ∫ β, weight β ∂ref
  ref.withDensity fun β => ENNReal.ofReal (weight β / Z)

/-- eq:Mellin-augmentation, L5130–5138. Joint law of the path and the added Mellin variable. -/
def mellinAugmentation (L variance u v : ℝ) : Measure (Profile × ℝ) :=
  ((wienerLaw L variance).prod (volume.restrict (Ioi 0))).withDensity fun p =>
    ENNReal.ofReal (p.2 ^ (u+v-1) *
      Real.exp (-p.2 * pathArea L p.1 + v * pathEnd p.1) /
      (Real.Gamma (u+v) * rawZ L variance u v))

/-- prop:resampling, L5135–5138. Conditional Gamma density with shape S and rate A. -/
def mellinRateLaw (S A : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun r =>
    ENNReal.ofReal (A^S * r ^ (S-1) * Real.exp (-A*r) / Real.Gamma S)

/-- prop:resampling, L5135–5136. The local exponential bridge weight at fixed Mellin r. -/
def mellinBridgeKernel (L variance a b r : ℝ) (η : Profile) : Measure Profile :=
  let w := segment L a b η
  let ref := bridgeBetween (b-a) variance (w 0) (w 1)
  let weight := fun β => Real.exp (-r * pathArea (b-a) β)
  ref.withDensity fun β => ENNReal.ofReal (weight β / ∫ γ, weight γ ∂ref)

/-- thm:cutting, L5160–5169. (Endpoint, area, squared exponential area). -/
abbrev AugmentedState := ℝ × ℝ × ℝ

/-- eq:star-product, L5165–5170. Concatenate anchored pieces using the
endpoint shift of the first path piece. -/
def cuttingProduct (p q : AugmentedState) : AugmentedState :=
  (p.1+q.1, p.2.1 + Real.exp p.1 * q.2.1, p.2.2 + Real.exp (2*p.1) * q.2.2)

/-- thm:cutting, L5160–5164. Observation of the Brownian path at physical time t. -/
def cuttingState (L t : ℝ) (η : Profile) : AugmentedState :=
  (η (clampUnit (t/L)), areaAt L η (clampUnit (t/L)), quadraticAreaAt L η (clampUnit (t/L)))

/-- thm:cutting, L5160–5170. Reference law κₜ. -/
def cuttingLaw (variance t : ℝ) : Measure AugmentedState :=
  (wienerLaw t variance).map (cuttingState t t)

/-- eq:star-product and eq:augmented-h-transform, L5165–5187.
The reference transition probability Pᵃᵘᵍ. -/
def cuttingTransition (variance duration : ℝ) (p : AugmentedState) : Measure AugmentedState :=
  (cuttingLaw variance duration).map (cuttingProduct p)

/-- eq:augmented-generator, L5171–5175. Generator acting on smooth test functions. -/
def cuttingGenerator (variance : ℝ) (f : AugmentedState → ℝ) (p : AugmentedState) : ℝ :=
  variance / 2 * deriv (deriv fun z => f (z,p.2.1,p.2.2)) p.1 +
    Real.exp p.1 * deriv (fun a => f (p.1,a,p.2.2)) p.2.1 +
    Real.exp (2*p.1) * deriv (fun b => f (p.1,p.2.1,b)) p.2.2

/-- eq:augmented-h-transform, L5176–5187. Terminal tilt of the augmented process. -/
def cuttingTerminalWeight (variance u v : ℝ) (p : AugmentedState) : ℝ :=
  p.2.1 ^ (-(u+v)) *
    Real.exp (v*p.1 - thermalCoefficient variance * p.2.2 / p.2.1^2)

/-- eq:augmented-h-transform, L5176–5187. Backward harmonic function hₜ
expressed as a nonnegative expectation. -/
def cuttingH (L variance u v t : ℝ) (p : AugmentedState) : ℝ≥0∞ :=
  ∫⁻ q, ENNReal.ofReal (cuttingTerminalWeight variance u v (cuttingProduct p q))
    ∂cuttingLaw variance (L-t)

/-- eq:augmented-h-transform, L5176–5187. The nonhomogeneous suppressive transition. -/
def cuttingTiltedTransition (L variance u v s t : ℝ) (p : AugmentedState) :
    Measure AugmentedState :=
  (cuttingTransition variance (t-s) p).withDensity fun q =>
    cuttingH L variance u v t q / cuttingH L variance u v s p

/-- thm:cutting, L5185–5187. The triples from anchored continuous paths
over an interval of duration t, including the initial triple at t=0. -/
def CuttingReachable (t : ℝ) (p : AugmentedState) : Prop :=
  (t = 0 ∧ p = (0,0,0)) ∨
    (0 < t ∧ ∃ η : AnchoredProfile, cuttingState t t η.val = p)

/-- eq:reference-area-endpoint, L5431–5441. Joint density of reference Brownian area
and endpoint. Extended by zero outside positive areas. -/
def referenceAreaEndpointDensity (L variance a x : ℝ) : ℝ :=
  if 0 < a then
    (2*a)⁻¹ * Real.exp (-2*(1+Real.exp x)/(variance*a)) *
      hartmanWatson (4*Real.exp (x/2)/(variance*a)) (lengthTau L variance)
  else 0

/-- prop:length-disintegration, L5538–5549. Reference Brownian area density p_A. -/
def referenceAreaDensity (L variance a : ℝ) : ℝ :=
  ∫ x, referenceAreaEndpointDensity L variance a x

/-- prop:length-disintegration, L5538–5549. Residual endpoint and quadratic weights
at a prescribed exponential area. -/
def fixedAreaWeight (L variance v a : ℝ) (η : Profile) : ℝ :=
  Real.exp (v * pathEnd η - thermalCoefficient variance * quadraticArea L η / a^2)

/-- prop:length-disintegration, L5538–5549. Brownian conditional kernel given A. -/
def referenceAreaKernel (L variance : ℝ) (a : ℝ) : Measure Profile :=
  letI : IsProbabilityMeasure (wienerLaw L variance) :=
    inferInstanceAs (IsProbabilityMeasure (↑(ProbabilityTheory.wienerMeasure (variance * L).toNNReal) : Measure Profile))
  ProbabilityTheory.condDistrib (id : Profile → Profile) (pathArea L) (wienerLaw L variance) a

/-- eq:length-disintegration, L5541–5549. Conditional normalizer hᵥ(a). -/
def fixedAreaH (L variance v a : ℝ) : ℝ :=
  ∫ η, fixedAreaWeight L variance v a η ∂referenceAreaKernel L variance a

/-- eq:length-disintegration, L5543–5549. The canonical a.e. tilted conditional kernel. -/
def fixedAreaKernel (L variance v a : ℝ) : Measure Profile :=
  (referenceAreaKernel L variance a).withDensity fun η =>
    ENNReal.ofReal (fixedAreaWeight L variance v a η / fixedAreaH L variance v a)

end KPZJT.Geometry
