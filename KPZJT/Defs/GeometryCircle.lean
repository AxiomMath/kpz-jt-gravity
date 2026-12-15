module

public import KPZJT.Defs.GeometryInterval
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! Circle diffeomorphisms in the rotation/bridge chart and the BLW Haar quotient. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace KPZJT.Geometry

/-- thm:known-Schwarzian, L2428–2452. Circle endpoints in turns. -/
abbrev UnitCircle := AddCircle (1 : ℝ)

/-- eq:known-Schwarzian-measure, L2443–2459. Uniform rotation of total mass one. -/
def uniformRotation : Measure UnitCircle :=
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  AddCircle.haarAddCircle

/-- eq:known-Schwarzian-measure, L2443–2459. The continuous pinned bridge coordinates. -/
abbrev PinnedProfile := {f : Profile // f 0 = 0 ∧ f 1 = 0}

/-- eq:known-Schwarzian-measure, L2443–2459 and eq:circle-construction, L5748–5767.
A C¹ degree-one positive-derivative circle diffeomorphism is represented by its
rotation at zero and its logarithmic derivative minus the logarithmic derivative
at zero. These coordinates give the C¹ topology and its Borel structure. -/
abbrev CircleDiffeomorphism := UnitCircle × PinnedProfile

/-- eq:known-Schwarzian-measure, L2443–2459. Take the normalized log-derivative chart
on pinned paths. This extension to all continuous paths agrees with the identity on
paths pinned at both endpoints. -/
def pinProfile (f : Profile) : PinnedProfile :=
  ⟨⟨fun t => f t - f 0 - (t : ℝ) * (f 1 - f 0), by fun_prop⟩, by simp⟩

/-- eq:known-Schwarzian-measure, L2447–2459. Clock map into C¹ circle diffeomorphisms. -/
def circleClock (p : Profile × UnitCircle) : CircleDiffeomorphism :=
  (p.2, pinProfile p.1)

/-- eq:known-Schwarzian-measure, L2443–2459. The extension used by the chart preserves
the given logarithmic derivative on the pinned support of the bridge. -/
theorem pinProfile_of_pinned (f : Profile) (h0 : f 0 = 0) (h1 : f 1 = 0) :
    (pinProfile f).val = f := by
  ext t
  simp [pinProfile, h0, h1]

/-- eq:known-Schwarzian-measure, L2447–2459. Evaluate the lift modulo one in unit time. -/
def circleValue (φ : CircleDiffeomorphism) (t : unitInterval) : UnitCircle :=
  φ.1 + (intervalValue (intervalClock φ.2.val) t : UnitCircle)

/-- eq:known-Schwarzian-measure, L2447–2459 and L5788–5796.
The derivative in unit-time circle coordinates. -/
def circleDerivative (φ : CircleDiffeomorphism) (t : unitInterval) : ℝ :=
  intervalDerivative 1 (intervalClock φ.2.val) t

/-- eq:known-Schwarzian-measure, L2454–2459. The circle integral of the squared derivative. -/
def circleEnergy (φ : CircleDiffeomorphism) : ℝ :=
  intervalDerivativeEnergy 1 (intervalClock φ.2.val)

/-- thm:main-circle, L1077–1099. Σ is the variance on the unit-time bridge. -/
def circleVariance (variance L : ℝ) : ℝ := variance * L

/-- thm:circle-construction, L5788–5798. Paths already use normalized time, so the
physical bridge and the bridge at variance Σ are identical measures in these coordinates. -/
theorem bridgeLaw_circleVariance (L variance z : ℝ) :
    bridgeLaw L variance z = bridgeLaw 1 (circleVariance variance L) z := by
  unfold bridgeLaw wienerLaw circleVariance
  rw [mul_one]

/-- thm:circle-construction, L5788–5798. Brownian scaling of the circle enhancement;
the derivative integral on the unit circle is L times the physical derivative integral. -/
theorem circleThermalScaling {L variance : ℝ} (hL : 0 < L) (hvariance : 0 < variance)
    (a b : ℝ) :
    thermalCoefficient (circleVariance variance L) * (L * b / a^2) =
      thermalCoefficient variance * b / a^2 := by
  unfold thermalCoefficient circleVariance
  by_cases ha : a = 0
  · simp [ha]
  · field_simp

/-- lem:bridge-conditioning, L5716–5739. Both endpoint values of the affine
bridge are fixed, with the starting value supplied by Wiener support. -/
theorem bridgeLaw_endpoints (L variance z : ℝ) :
    ∀ᵐ η ∂bridgeLaw L variance z, η 0 = 0 ∧ pathEnd η = z := by
  have hc : Continuous (bridgeChart z) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous fun p : Profile × unitInterval =>
      p.1 p.2 - (p.2 : ℝ) * p.1 1 + (p.2 : ℝ) * z
    fun_prop
  have h0 : Measurable (fun η : Profile => η 0) := (continuous_eval_const _).measurable
  have h1 : Measurable pathEnd := (continuous_eval_const _).measurable
  have hset : MeasurableSet {η : Profile | η 0 = 0 ∧ pathEnd η = z} :=
    (h0 (measurableSet_singleton 0)).inter (h1 (measurableSet_singleton z))
  rw [bridgeLaw, ae_map_iff hc.measurable.aemeasurable hset]
  filter_upwards [ProbabilityTheory.ae_eval_zero_wienerMeasure (variance * L).toNNReal]
    with η hη
  simp [bridgeChart, pathEnd, hη]

/-- eq:bridge-tilt, L5705–5714. Partition function of the gap conditioned at its endpoint. -/
def bridgeZ (L variance S : ℝ) : ℝ :=
  ∫ η, (pathArea L η) ^ (-S) ∂bridgeLaw L variance 0

/-- lem:bridge-conditioning, L5716–5739. The raw conditional law at every endpoint z,
with the endpoint tilt canceled and the remaining global area tilt normalized. -/
def endpointConditionedLaw (L variance S z : ℝ) : Measure Profile :=
  let ref := bridgeLaw L variance z
  let weight := fun η => (pathArea L η) ^ (-S)
  let Z := ∫ η, weight η ∂ref
  ref.withDensity fun η => ENNReal.ofReal (weight η / Z)

/-- lem:bridge-conditioning, L5716–5739. The area tilt preserves the endpoint
support of each member of the canonical conditional family. -/
theorem endpointConditionedLaw_endpoints (L variance S z : ℝ) :
    ∀ᵐ η ∂endpointConditionedLaw L variance S z, η 0 = 0 ∧ pathEnd η = z := by
  unfold endpointConditionedLaw
  exact (withDensity_absolutelyContinuous _ _).ae_le (bridgeLaw_endpoints L variance z)

/-- eq:bridge-tilt, L5705–5714. The canonical bridge-conditioned stationary gap. -/
def conditionedGapBridge (L variance u v : ℝ) : Measure Profile :=
  endpointConditionedLaw L variance (u+v) 0

/-- eq:circle-construction, L5757–5768. Physical-time positive enhancement. -/
def circleEnhancement (L variance : ℝ) (η : Profile) : ℝ :=
  Real.exp (thermalCoefficient variance * quadraticArea L η / (pathArea L η)^2)

/-- eq:known-Schwarzian-measure, L2443–2459. Brownian-bridge reference measure,
positive enhancement, uniform rotation, and the unnormalized bridge factor.
The argument is already the unit-time variance Σ. -/
def unquotientedSchwarzian (sig : ℝ) : Measure CircleDiffeomorphism :=
  ENNReal.ofReal ((Real.sqrt (2 * Real.pi * sig))⁻¹) •
    Measure.map circleClock (((bridgeLaw 1 sig 0).prod uniformRotation).withDensity
      fun p => ENNReal.ofReal (Real.exp (thermalCoefficient sig * circleEnergy (circleClock p))))

/-- eq:circle-construction, L5757–5768. Untilting the conditioned gap by A^S,
positively enhancing it, and rotating to produce the unquotiented measure. -/
def gapCircleConstruction (L variance u v : ℝ) : Measure CircleDiffeomorphism :=
  ENNReal.ofReal (bridgeZ L variance (u+v) /
      Real.sqrt (2 * Real.pi * circleVariance variance L)) •
    Measure.map circleClock (((conditionedGapBridge L variance u v).prod uniformRotation).withDensity
      fun p => ENNReal.ofReal ((pathArea L p.1) ^ (u+v) * circleEnhancement L variance p.1))

/-- prop:bridge-parameters, L5816–5835. Enhancement and rotation retaining the endpoint
power, with the same bridge prefactor as in eq:circle-construction. -/
def tiltedCircleConstruction (L variance u v : ℝ) : Measure CircleDiffeomorphism :=
  ENNReal.ofReal (bridgeZ L variance (u+v) /
      Real.sqrt (2 * Real.pi * circleVariance variance L)) •
    Measure.map circleClock (((conditionedGapBridge L variance u v).prod uniformRotation).withDensity
      fun p => ENNReal.ofReal (circleEnhancement L variance p.1))

/-- prop:bridge-parameters, L5816–5835. The retained endpoint power on a circle representative. -/
def retainedEndpointPower (S : ℝ) (φ : CircleDiffeomorphism) : ℝ :=
  (circleDerivative φ 0)^S

/-- thm:known-Schwarzian, L2428–2433, L2459–2466. Unit disk for BLW's
disk-Möbius presentation of the real projective special linear group. -/
abbrev UnitDisk := {z : ℂ // ‖z‖ < 1}

/-- thm:known-Schwarzian, L2428–2433, L2459–2466. PSL(2,ℝ) in BLW's coordinates
(z,a), meaning the disk Möbius map w ↦ e^(2πia)(w−z)/(1−conj(z)w).
The disk model is conjugate to the determinant-one real matrix quotient via a Cayley chart. -/
abbrev ProjectiveGroup := UnitDisk × UnitCircle

/-- thm:known-Schwarzian, L2428–2433, L2459–2466. The Möbius denominator on the complex circle. -/
def projectiveDenominator (g : ProjectiveGroup) (t : UnitCircle) : ℂ :=
  1 - star g.1.val * (t.toCircle : ℂ)

/-- thm:known-Schwarzian, L2428–2433. The disk Möbius denominator has no zero on the circle. -/
theorem projectiveDenominator_ne_zero (g : ProjectiveGroup) (t : UnitCircle) :
    projectiveDenominator g t ≠ 0 := by
  have hb : ‖star g.1.val * (t.toCircle : ℂ)‖ < 1 := by
    rw [norm_mul, norm_star, Circle.norm_coe, mul_one]
    exact g.1.property
  intro h
  have he := sub_eq_zero.mp h
  rw [← he, norm_one] at hb
  exact (lt_irrefl (1 : ℝ)) hb

/-- thm:known-Schwarzian, L2428–2433. The angular correction in BLW's disk formula,
written with arctan since the Möbius denominator has positive real part. -/
def projectiveAngleShift (g : ProjectiveGroup) (t : UnitCircle) : ℝ :=
  let den := projectiveDenominator g t
  Real.arctan (den.im / den.re) / Real.pi

/-- thm:known-Schwarzian, L2428–2433. BLW's fractional-linear boundary map in turns. -/
def projectivePoint (g : ProjectiveGroup) (t : UnitCircle) : UnitCircle :=
  g.2 + t - (projectiveAngleShift g t : UnitCircle)

/-- thm:known-Schwarzian, L2428–2433. A real lift of the disk Möbius map.
The choice of representative of the rotation only shifts the lift by an integer. -/
def projectiveLift (g : ProjectiveGroup) (t : ℝ) : ℝ :=
  Complex.arg (g.2.toCircle : ℂ) / (2*Real.pi) + t -
    projectiveAngleShift g (t : UnitCircle)

/-- thm:known-Schwarzian, L2428–2433. Identify the disk presentation with an SL(2,ℝ)
matrix through homogeneous sine/cosine coordinates of tan(πt), including its poles. -/
def RepresentsProjectiveMatrix (g : ProjectiveGroup) (a b c d : ℝ) : Prop :=
  a*d-b*c = 1 ∧ ∀ t : ℝ,
    Real.sin (Real.pi * projectiveLift g t) *
      (c * Real.sin (Real.pi*t) + d * Real.cos (Real.pi*t)) =
    Real.cos (Real.pi * projectiveLift g t) *
      (a * Real.sin (Real.pi*t) + b * Real.cos (Real.pi*t))

/-- thm:known-Schwarzian, L2428–2433. The Poisson-kernel derivative of a disk Möbius map. -/
def projectiveDerivative (g : ProjectiveGroup) (t : UnitCircle) : ℝ :=
  (1-‖g.1.val‖^2) / ‖projectiveDenominator g t‖^2

/-- thm:known-Schwarzian, L2428–2433. The disk group identity. -/
def projectiveIdentity : ProjectiveGroup := (⟨0, by simp⟩, 0)

/-- thm:known-Schwarzian, L2428–2433. Write a disk Möbius composition in disk
coordinates. The squared norm difference certifies that the new parameter lies in the disk. -/
def projectiveProduct (g h : ProjectiveGroup) : ProjectiveGroup := by
  let a : ℂ := (g.2.toCircle : ℂ)
  let b : ℂ := (h.2.toCircle : ℂ)
  let z := g.1.val
  let w := h.1.val
  let num := b + z*star w
  let den := 1 + star z*b*w
  let q := (b*w+z)/num
  have hz : ‖z‖ < 1 := g.1.property
  have hw : ‖w‖ < 1 := h.1.property
  have hb : ‖b‖ = 1 := Circle.norm_coe _
  have hz2 : ‖z‖^2 < 1 := by
    nlinarith [mul_pos (sub_pos.mpr hz) (show 0 < 1+‖z‖ by positivity)]
  have hw2 : ‖w‖^2 < 1 := by
    nlinarith [mul_pos (sub_pos.mpr hw) (show 0 < 1+‖w‖ by positivity)]
  have hid :
      Complex.normSq num - Complex.normSq (b*w+z) =
        (Complex.normSq b - Complex.normSq z)*(1-Complex.normSq w) := by
    simp only [num, Complex.normSq_apply, Complex.star_def, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  simp only [Complex.normSq_eq_norm_sq, hb, one_pow] at hid
  have hs : ‖b*w+z‖^2 < ‖num‖^2 := sub_pos.mp
    (hid.symm ▸ mul_pos (sub_pos.mpr hz2) (sub_pos.mpr hw2))
  have hnorm : ‖b*w+z‖ < ‖num‖ := by
    by_contra! hle
    exact (not_le_of_gt hs) (pow_le_pow_left₀ (norm_nonneg _) hle 2)
  have hq : ‖q‖ < 1 := by
    dsimp only [q]
    rw [norm_div]
    exact (div_lt_one (lt_of_le_of_lt (norm_nonneg _) hnorm)).2 hnorm
  exact (⟨q,hq⟩, ((Complex.arg (a*num/den) / (2*Real.pi) : ℝ) : UnitCircle))

/-- thm:known-Schwarzian, L2428–2433. Inversion in disk Möbius coordinates. -/
def projectiveInverse (g : ProjectiveGroup) : ProjectiveGroup := by
  let a : ℂ := (g.2.toCircle : ℂ)
  refine (⟨-(a*g.1.val), ?_⟩, -g.2)
  rw [norm_neg, norm_mul]
  change ‖(g.2.toCircle : ℂ)‖ * ‖g.1.val‖ < 1
  simpa only [Circle.norm_coe, one_mul] using g.1.property

/-- thm:known-Schwarzian, L2428–2433. Log derivative correction for a Möbius
postcomposition. The constant log(1−|z|²) cancels on normalizing at the origin. -/
def projectiveLogCorrection (g : ProjectiveGroup) (φ : CircleDiffeomorphism) : Profile := by
  let F := fun t => projectiveDenominator g (circleValue φ t)
  have hF : Continuous F := by
    have hval : Continuous (circleValue φ) := by
      unfold circleValue intervalValue
      exact continuous_const.add
        ((AddCircle.continuous_mk' (1 : ℝ)).comp (unitPrimitive (intervalClock φ.2.val).val).continuous)
    unfold F projectiveDenominator
    exact continuous_const.sub (continuous_const.mul
      (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp hval)))
  exact ⟨fun t => -2 * Real.log ‖F t‖, continuous_const.mul
    (continuous_iff_continuousAt.mpr fun t => by
      have hn : ‖F t‖ ≠ 0 := norm_ne_zero_iff.mpr
        (projectiveDenominator_ne_zero g (circleValue φ t))
      exact (Real.continuousAt_log hn).comp (f := fun t => ‖F t‖) hF.norm.continuousAt)⟩

/-- thm:known-Schwarzian, L2428–2433 and L2459–2466. Projective postcomposition on
the circle-diffeomorphism chart. Subtracting the correction at zero anchors the
logarithmic derivative, and pins both endpoints since the projective multiplier is periodic. -/
def projectivePostcompose (g : ProjectiveGroup) (φ : CircleDiffeomorphism) : CircleDiffeomorphism :=
  (projectivePoint g φ.1, pinProfile (φ.2.val + projectiveLogCorrection g φ))

/-- prop:circle-obstructions, L5687–5690. The projective dilation
tan(πg_c(t))=c tan(πt) for c>0. -/
def projectiveDilation (c : ℝ) (hc : 0 < c) : ProjectiveGroup := by
  refine (⟨((c-1)/(c+1) : ℝ), ?_⟩, 0)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
  constructor
  · apply (lt_div_iff₀ (by linarith : 0 < c+1)).2
    nlinarith [hc]
  · apply (div_lt_iff₀ (by linarith : 0 < c+1)).2
    linarith

/-- prop:circle-obstructions, L5657–5663 and L5687–5690. Length of an interval
representative of a circle diffeomorphism, with physical domain [0,L]. -/
def circleRepresentativeLength (L : ℝ) (φ : CircleDiffeomorphism) : ℝ :=
  Real.pi / (circleDerivative φ 0 / L)

/-- thm:known-Schwarzian, L2459–2466, invoking BLW equation (35).
The BLW Haar density is transported from polar coordinates
4ρ/(1−ρ²)² dρ dθ da, where both angle laws have total mass one. -/
def projectiveHaar : Measure ProjectiveGroup :=
  let ρLaw : Measure (Ico (0 : ℝ) 1) :=
    (Measure.comap Subtype.val volume).withDensity
      (fun ρ => ENNReal.ofReal (4*(ρ : ℝ) / (1-(ρ : ℝ)^2)^2))
  let polar := ρLaw.prod (uniformRotation.prod uniformRotation)
  Measure.map (fun p : Ico (0 : ℝ) 1 × UnitCircle × UnitCircle =>
    let z : ℂ := ((p.1 : ℝ) : ℂ) * (p.2.1.toCircle : ℂ)
    let hz : ‖z‖ < 1 := by
      dsimp only [z]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg p.1.property.1,
        Circle.norm_coe, mul_one]
      exact p.1.property.2
    ((⟨z,hz⟩ : UnitDisk),p.2.2)) polar

/-- eq:known-Schwarzian-mass, L2460–2472. A pair of representatives lies on the
same projective orbit when it is related by postcomposition. -/
def ProjectiveRelated (φ ψ : CircleDiffeomorphism) : Prop :=
  ∃ g, projectivePostcompose g φ = ψ

/-- eq:known-Schwarzian-mass, L2460–2472. The projective orbit space.
The relation generated by projective postcomposition is the orbit equivalence. -/
def ProjectiveQuotient := Quot ProjectiveRelated

/-- eq:known-Schwarzian-mass, L2460–2472. Send a representative to its projective orbit. -/
def projectiveOrbit : CircleDiffeomorphism → ProjectiveQuotient := Quot.mk _

/-- eq:known-Schwarzian-mass, L2460–2472. Quotient topology of the projective orbit map. -/
instance instTopologyProjectiveQuotient : TopologicalSpace ProjectiveQuotient := TopologicalSpace.coinduced projectiveOrbit inferInstance

/-- eq:known-Schwarzian-mass, L2460–2472. Borel structure on projective orbits. -/
instance instMeasurableProjectiveQuotient : MeasurableSpace ProjectiveQuotient := borel ProjectiveQuotient

/-- eq:known-Schwarzian-mass, L2460–2472. The orbit projection is Borel
measurable by the quotient topology. -/
theorem measurable_projectiveOrbit : Measurable projectiveOrbit := by
  let : BorelSpace ProjectiveQuotient := ⟨rfl⟩
  exact (show Continuous projectiveOrbit from continuous_coinduced_rng).measurable

/-- eq:known-Schwarzian-mass, L2460–2472. Projective postcomposition preserves
the orbit of a representative. -/
theorem projectiveOrbit_postcompose (g : ProjectiveGroup) (φ : CircleDiffeomorphism) :
    projectiveOrbit (projectivePostcompose g φ) = projectiveOrbit φ :=
  (Quot.sound (show ProjectiveRelated φ (projectivePostcompose g φ) from ⟨g, rfl⟩)).symm

/-- eq:known-Schwarzian-mass, L2460–2472, and Ilya Losev, arXiv:2406.17069v3, (20) and following text.
The first interior marker for the three-point projective gauge. -/
def firstCircleMarker : unitInterval := ⟨1/3, by constructor <;> norm_num⟩

/-- eq:known-Schwarzian-mass, L2460–2472, and Ilya Losev, arXiv:2406.17069v3, (20) and following text.
The second interior marker for the three-point projective gauge. -/
def secondCircleMarker : unitInterval := ⟨2/3, by constructor <;> norm_num⟩

/-- eq:known-Schwarzian-mass, L2460–2472, and Ilya Losev, arXiv:2406.17069v3, (20) and following text.
The projective gauge fixing 0, 1/3, and 2/3. Any positively ordered triple of distinct
circle points can be carried to this triple by a unique projective map. -/
abbrev CircleGaugeSlice :=
  {φ : CircleDiffeomorphism //
    circleValue φ 0 = 0 ∧
      circleValue φ firstCircleMarker = ((firstCircleMarker : ℝ) : UnitCircle) ∧
      circleValue φ secondCircleMarker = ((secondCircleMarker : ℝ) : UnitCircle)}

/-- eq:known-Schwarzian-mass, L2460–2472 and Remark, L5808–5813.
A bounded orbit test selects triples with all pairwise complex chordal distances
greater than one. The equilateral triple lies in the open window and supports
strict positivity of its Haar volume. For two marked images away from the
disk parameter z, the Möbius chord formula bounds the output chord above by
a fixed multiple of 1−|z|². The profile's three marked images are distinct, so
two of the three always stay away from z, and the orbit window stays away from |z|=1. -/
def quotientWindow (φ : CircleDiffeomorphism) : ℝ≥0∞ :=
  let a : ℂ := ((circleValue φ 0).toCircle : ℂ)
  let b : ℂ := ((circleValue φ firstCircleMarker).toCircle : ℂ)
  let c : ℂ := ((circleValue φ secondCircleMarker).toCircle : ℂ)
  if 1 < ‖a-b‖ ∧ 1 < ‖b-c‖ ∧ 1 < ‖c-a‖ then 1 else 0

/-- eq:known-Schwarzian-mass, L2460–2472 and Remark, L5808–5813.
The window's normalizer is its Haar volume along the orbit. Its invariance on the
orbit uses right invariance of the BLW Haar measure, since replacing φ by h∘φ
changes the integration variable from g to g h. See BLW arXiv:2406.17068, Proposition 11. -/
def quotientWindowHaarMass (φ : CircleDiffeomorphism) : ℝ≥0∞ :=
  ∫⁻ g, quotientWindow (projectivePostcompose g φ) ∂projectiveHaar

/-- thm:circle-construction, L5768–5778 and Remark, L5808–5813.
A concrete Haar-volume-one weight on the orbits. -/
def normalizedQuotientWindow (φ : CircleDiffeomorphism) : ℝ≥0∞ :=
  quotientWindow φ / quotientWindowHaarMass φ

/-- eq:known-Schwarzian-mass, L2460–2472 and Remark, L5808–5813.
Quotient after removal of Haar orbit volume, by testing with the normalized
three-point window before taking the image of the measure on the orbit space. -/
def haarQuotient (μ : Measure CircleDiffeomorphism) : Measure ProjectiveQuotient :=
  (μ.withDensity normalizedQuotientWindow).map projectiveOrbit

/-- eq:known-Schwarzian-mass, L2460–2472 and Remark, L5808–5813.
The full Haar disintegration when evaluated on every nonnegative Borel test.
The three-point slice supplies a continuous orbit representative in which to realize
the descended Borel test. This is the Borel form of BLW arXiv:2406.17068, (87). -/
def HaarDisintegrates (μ : Measure CircleDiffeomorphism) (Q : Measure ProjectiveQuotient) : Prop :=
  ∀ F : CircleDiffeomorphism → ℝ≥0∞, Measurable F →
    ∃ G : ProjectiveQuotient → ℝ≥0∞, Measurable G ∧
      (∀ φ, G (projectiveOrbit φ) = ∫⁻ g, F (projectivePostcompose g φ) ∂projectiveHaar) ∧
      (∫⁻ φ, F φ ∂μ) = ∫⁻ q, G q ∂Q

/-- eq:known-Schwarzian-mass, L2460–2472 and Remark, L5808–5813. If the window
has unit orbit integral, the weighted image recovers any quotient satisfying
BLW's disintegration. Test with the window times the indicator of the orbit set. -/
theorem haarQuotient_eq_of_disintegration {μ : Measure CircleDiffeomorphism}
    {Q : Measure ProjectiveQuotient} (hW : Measurable normalizedQuotientWindow)
    (hunit : ∀ φ, (∫⁻ g, normalizedQuotientWindow (projectivePostcompose g φ)
      ∂projectiveHaar) = 1) (hQ : HaarDisintegrates μ Q) :
    haarQuotient μ = Q := by
  classical
  ext E hE
  have hpre := measurable_projectiveOrbit hE
  let F := (projectiveOrbit ⁻¹' E).indicator normalizedQuotientWindow
  have hF : Measurable F := hW.indicator hpre
  obtain ⟨G, _, hG, hInt⟩ := hQ F hF
  have hDesc : G = E.indicator (fun _ => 1) := by
    funext q
    induction q using Quot.ind with
    | mk φ =>
      change G (projectiveOrbit φ) = E.indicator (fun _ => 1) (projectiveOrbit φ)
      rw [hG φ]
      by_cases hm : projectiveOrbit φ ∈ E
      · have hval : (fun g => F (projectivePostcompose g φ)) =
          fun g => normalizedQuotientWindow (projectivePostcompose g φ) := by
          funext g
          simp [F, Set.indicator_of_mem, projectiveOrbit_postcompose, hm]
        rw [hval, hunit, Set.indicator_of_mem hm]
      · have hval : (fun g => F (projectivePostcompose g φ)) = (fun _ => 0) := by
          funext g
          simp [F, Set.indicator_of_notMem, projectiveOrbit_postcompose, hm]
        rw [hval, lintegral_zero, Set.indicator_of_notMem hm]
  rw [hDesc, lintegral_indicator hE] at hInt
  rw [haarQuotient, Measure.map_apply measurable_projectiveOrbit hE, withDensity_apply _ hpre]
  rwa [show F = (projectiveOrbit ⁻¹' E).indicator normalizedQuotientWindow from rfl,
    lintegral_indicator hpre, setLIntegral_const, one_mul] at hInt

/-- eq:known-Schwarzian-mass, L2460–2472. The quotient Schwarzian measure. -/
def circleSchwarzian (sig : ℝ) : Measure ProjectiveQuotient :=
  haarQuotient (unquotientedSchwarzian sig)

/-- eq:circle-partition, L5770–5778. Exact mass of the circle quotient. -/
def circlePartition (sig : ℝ) : ℝ :=
  (2 * Real.pi / sig) ^ (3/2 : ℝ) * Real.exp (2 * Real.pi^2 / sig)

/-- thm:circle-construction, L5770–5778. Standard normalized Schwarzian probability. -/
def circleSchwarzianProbability (sig : ℝ) : Measure ProjectiveQuotient :=
  ENNReal.ofReal (circlePartition sig)⁻¹ • circleSchwarzian sig

/-- prop:circle-obstructions, L5653–5656 and eq:circle-action-sign, L5667–5679.
Classical Schwarzian derivative on a real coordinate chart. -/
def schwarzianDerivative (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (deriv (deriv f)) x / deriv f x -
    (3/2) * (deriv (deriv f) x / deriv f x)^2

end KPZJT.Geometry
