module

public import KPZJT.Defs.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.ProjIcc

/-! The interval clock, exact length-density functions, and deterministic calibration. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace KPZJT.Geometry

/-- eq:reparam-objects, L5048–5054. Extend a unit-time path by its endpoint values. -/
def clampUnit : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one

/-- eq:reparam-objects, L5048–5054. The primitive from 0 of a continuous unit-time velocity. -/
def unitPrimitive (f : Profile) : Profile :=
  ⟨fun t => ∫ s in (0 : ℝ)..(t : ℝ), f (clampUnit s),
   (intervalIntegral.continuous_primitive
     (fun a b => (f.continuous.comp continuous_projIcc).intervalIntegrable a b) 0).comp
       continuous_subtype_val⟩

/-- eq:reparam-objects, L5048–5050. The unit-time exponential velocity. -/
def exponentialVelocity (η : Profile) : Profile :=
  ⟨fun t => Real.exp (η t), Real.continuous_exp.comp η.continuous⟩

/-- eq:reparam-objects, L5048–5050. Physical accumulated exponential area at unit coordinate t. -/
def areaAt (L : ℝ) (η : Profile) (t : unitInterval) : ℝ :=
  L * unitPrimitive (exponentialVelocity η) t

/-- eq:reparam-objects, L5048–5050 and thm:cutting, L5161–5164. Physical squared
exponential area accumulated through unit coordinate t. -/
def quadraticAreaAt (L : ℝ) (η : Profile) (t : unitInterval) : ℝ :=
  L * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (2 * η (clampUnit s))

/-- eq:reparam-objects, L5048–5050. The terminal quadratic area B. -/
def quadraticArea (L : ℝ) (η : Profile) : ℝ :=
  quadraticAreaAt L η 1

/-- eq:reparam-objects, L5052–5054. A positive continuous unit-time derivative with
integral one represents the unique endpoint-fixed C¹ reparametrization obtained by taking
its primitive. The induced uniform topology of derivatives is the C¹ topology in this chart. -/
def IntervalDiffeomorphism :=
  {d : Profile // (∀ t, 0 < d t) ∧ unitPrimitive d 1 = 1}

/-- thm:interval-pushforward, L5067–5071 and L5087–5094. C¹ topology via derivatives. -/
instance instTopologyIntervalDiffeomorphism : TopologicalSpace IntervalDiffeomorphism := inferInstanceAs
  (TopologicalSpace {d : Profile // (∀ t, 0 < d t) ∧ unitPrimitive d 1 = 1})

/-- thm:interval-pushforward, L5067–5085. Borel structure of the derivative chart. -/
instance instMeasurableIntervalDiffeomorphism : MeasurableSpace IntervalDiffeomorphism := inferInstanceAs
  (MeasurableSpace {d : Profile // (∀ t, 0 < d t) ∧ unitPrimitive d 1 = 1})

/-- eq:reparam-objects, L5048–5054. Positivity of the normalizer for the derivative chart. -/
theorem exponentialUnitArea_pos (η : Profile) :
    0 < unitPrimitive (exponentialVelocity η) 1 := by
  change 0 < ∫ s in (0 : ℝ)..1, Real.exp (η (clampUnit s))
  apply intervalIntegral.integral_pos zero_lt_one
  · exact (Real.continuous_exp.comp (η.continuous.comp continuous_projIcc)).continuousOn
  · exact fun _ _ => (Real.exp_pos _).le
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, Real.exp_pos _⟩

/-- eq:reparam-objects, L5048–5054. Exponential-clock map Θ in the derivative chart.
The chart derivative is L * φ′(L*t). -/
def intervalClock (η : Profile) : IntervalDiffeomorphism := by
  let q := unitPrimitive (exponentialVelocity η) 1
  have hq : 0 < q := exponentialUnitArea_pos η
  refine ⟨q⁻¹ • exponentialVelocity η, ?_, ?_⟩
  · exact fun t => mul_pos (inv_pos.mpr hq) (Real.exp_pos (η t))
  · change (∫ s in (0 : ℝ)..1, q⁻¹ * Real.exp (η (clampUnit s))) = 1
    rw [intervalIntegral.integral_const_mul]
    change q⁻¹ * q = 1
    exact inv_mul_cancel₀ hq.ne'

/-- eq:reparam-objects, L5048–5054. The value of φ at physical position L*t. -/
def intervalValue (φ : IntervalDiffeomorphism) (t : unitInterval) : ℝ :=
  unitPrimitive φ.val t

/-- eq:reparam-exact-identities, L5096–5101. Physical derivative at position L*t,
including the one-sided endpoint values. -/
def intervalDerivative (L : ℝ) (φ : IntervalDiffeomorphism) (t : unitInterval) : ℝ :=
  φ.val t / L

/-- eq:reparam-inverse, L5067–5071. Normalized logarithm of the derivative. -/
def inverseIntervalClock (φ : IntervalDiffeomorphism) : AnchoredProfile :=
  anchor ⟨fun t => Real.log (φ.val t),
    continuous_iff_continuousAt.mpr fun t =>
      (Real.continuousAt_log (φ.property.1 t).ne').comp φ.val.continuous.continuousAt⟩

/-- eq:reparam-exact-identities, L5096–5101. Physical Dirichlet energy of φ. -/
def intervalDerivativeEnergy (L : ℝ) (φ : IntervalDiffeomorphism) : ℝ :=
  L * ∫ t in (0 : ℝ)..1, (intervalDerivative L φ (clampUnit t))^2

/-- eq:intro-clock, L625–637 and eq:length-density, L5471–5478. Clock length ℓ=πA. -/
def lengthValue (L : ℝ) (η : Profile) : ℝ :=
  Real.pi * areaAt L η 1

/-- eq:length-density, L5477–5478. The clock length in interval coordinates. -/
def intervalLength (L : ℝ) (φ : IntervalDiffeomorphism) : ℝ :=
  Real.pi / intervalDerivative L φ 0

/-- eq:reparam-gap-laws, L5056–5060. The thermal weight coefficient. -/
def thermalCoefficient (variance : ℝ) : ℝ :=
  2 * Real.pi^2 / variance

/-- eq:length-constants, L5449–5454. Constant b*. -/
def lengthBStar (variance : ℝ) : ℝ :=
  4 * Real.pi / (variance * Real.sinh Real.pi)

/-- eq:length-constants, L5449–5454. Constant d*. -/
def lengthDStar (variance : ℝ) : ℝ :=
  variance * Real.sinh Real.pi * Real.cosh Real.pi / (8 * Real.pi)

/-- eq:length-constants, L5449–5454. The coefficient c* = 2π coth π. -/
def lengthVariationalConstant : ℝ :=
  2 * Real.pi * (Real.cosh Real.pi / Real.sinh Real.pi)

/-- eq:intro-length-asymptotic, L1049–1054, and eq:length-rate, L5519–5522.
The coefficient of 1/(variance*ℓ) in the exponent, π c*. -/
def lengthExponentConstant : ℝ :=
  2 * Real.pi^2 * (Real.cosh Real.pi / Real.sinh Real.pi)

/-- eq:length-constants, L5449–5454. The time τ=σ²L/4. -/
def lengthTau (L variance : ℝ) : ℝ := variance * L / 4

/-- eq:HW-definition, L5300–5306. Hartman–Watson function for r,t>0. -/
def hartmanWatson (r t : ℝ) : ℝ :=
  (r * Real.exp (Real.pi^2 / (2*t)) / Real.sqrt (2 * Real.pi^3 * t)) *
    ∫ z in Ioi (0 : ℝ), Real.exp (-z^2/(2*t) - r * Real.cosh z) *
      Real.sinh z * Real.sin (Real.pi*z/t)

/-- eq:HW-Mellin, L5315–5324. Mellin moment with exponent 2v−1. -/
def hwMellin (v τ : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), r ^ (2*v-1) * hartmanWatson r τ

/-- eq:length-transforms, L5455–5463. Laplace transform of the HW moment density. -/
def lengthF (v z τ : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), r ^ (2*v-1) * Real.exp (-z*r^2) * hartmanWatson r τ

/-- eq:length-transforms, L5455–5463 and L5491–5497. Standard real-order modified
Bessel function K, in the integral representation used by the normalization proof. -/
def realBesselK (ν x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-x * Real.cosh t) * Real.cosh (ν*t)

/-- eq:length-transforms, L5455–5463. Bessel-weighted HW Mellin integral. -/
def lengthI (u v τ : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), r ^ (u+v-1) * hartmanWatson r τ *
    realBesselK (v-u) (Real.cosh Real.pi * r)

/-- eq:length-normalization, L5465–5469. Exact special-function value of Z⁻. -/
def exactSuppressiveNormalization (L variance u v : ℝ) : ℝ :=
  2 * Real.pi / Real.sinh Real.pi * (lengthBStar variance) ^ (-u-v) *
    lengthI u v (lengthTau L variance)

/-- eq:area-endpoint-density, L5385–5395. Density of the Brownian area/endpoint
under the suppressing quadratic weight alone. It is zero outside positive areas. -/
def areaEndpointDensity (L variance a x : ℝ) : ℝ :=
  if 0 < a then
    Real.pi / (2*a*Real.sinh Real.pi) *
      Real.exp (-lengthVariationalConstant / (variance*a) * (1+Real.exp x)) *
      hartmanWatson (lengthBStar variance * Real.exp (x/2) / a) (lengthTau L variance)
  else 0

/-- eq:length-density, L5470–5478. The common exterior factor of the length density
and its small-length expansion. -/
def lengthPrefactor (L variance u v ℓ : ℝ) : ℝ :=
  (Real.pi * lengthBStar variance) ^ (u-v) / (2 * lengthI u v (lengthTau L variance)) *
    ℓ ^ (v-u-1) * Real.exp (-lengthExponentConstant / (variance*ℓ))

/-- eq:length-density, L5470–5478. Exact normalized density, extended by zero
off (0,∞). -/
def lengthDensity (L variance u v ℓ : ℝ) : ℝ :=
  if 0 < ℓ then lengthPrefactor L variance u v ℓ *
    lengthF v (lengthDStar variance * ℓ / Real.pi) (lengthTau L variance)
  else 0

/-- eq:intro-length-asymptotic, L1049–1057 and cor:length-all-orders, L5517–5518.
Explicit leading coefficient. -/
def lengthAsymptoticConstant (L variance u v : ℝ) : ℝ :=
  (Real.pi * lengthBStar variance) ^ (u-v) * hwMellin v (lengthTau L variance) /
    (2 * lengthI u v (lengthTau L variance))

/-- eq:length-all-orders, L5508–5516. Polynomial in the bracket through order J. -/
def lengthExpansionPolynomial (L variance v : ℝ) (J : ℕ) (ℓ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (J+1),
    (-lengthDStar variance * ℓ / Real.pi)^j / j.factorial *
      hwMellin (v+j) (lengthTau L variance)

/-- eq:variational-problem, L5565–5572. Absolutely continuous anchored paths
with square-integrable derivative and exactly the prescribed area. -/
def FiniteAreaCompetitor (L a : ℝ) (f : ℝ → ℝ) : Prop :=
  f 0 = 0 ∧ AbsolutelyContinuousOnInterval f 0 L ∧
    IntegrableOn (fun t => (deriv f t)^2) (Icc 0 L) ∧
    (∫ t in (0 : ℝ)..L, Real.exp (f t)) = a

/-- eq:variational-problem, L5565–5572. The anchored suppressive energy at fixed area a. -/
def suppressiveEnergy (L a : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..L, (deriv f t)^2) / 2 +
    (2 * Real.pi^2 / a^2) * ∫ t in (0 : ℝ)..L, Real.exp (2 * f t)

/-- eq:variational-problem, L5565–5572. Infimum over fixed-area competitors. -/
def JSup (L a : ℝ) : ℝ :=
  sInf {e | ∃ f, FiniteAreaCompetitor L a f ∧ e = suppressiveEnergy L a f}

/-- eq:variational-profile, L5577–5582 and Supplement S-subsec:supp-calibration,
L10826–10845. The admissible finite-energy half-line profiles. They are functions
on the half-line itself so uniqueness leaves extensions to negative times free. -/
def HalfLineAreaCompetitor (f : Ici (0 : ℝ) → ℝ) : Prop :=
  let F : ℝ → ℝ := fun t => f ⟨max 0 t, le_max_left 0 t⟩
  F 0 = 0 ∧ (∀ T ≥ 0, AbsolutelyContinuousOnInterval F 0 T) ∧
    IntegrableOn (fun t => (deriv F t)^2) (Ici 0) ∧
    IntegrableOn (fun t => Real.exp (F t)) (Ici 0) ∧
    IntegrableOn (fun t => Real.exp (2*F t)) (Ici 0) ∧
    (∫ t in Ici (0 : ℝ), Real.exp (F t)) = 1

/-- eq:variational-profile, L5577–5582 and S-sl:eq:LL-scaled-var, L10739–10743.
Energy at unit area on the half-line. -/
def halfLineEnergy (f : Ici (0 : ℝ) → ℝ) : ℝ :=
  let F : ℝ → ℝ := fun t => f ⟨max 0 t, le_max_left 0 t⟩
  (∫ t in Ici (0 : ℝ), (deriv F t)^2 / 2 + 2*Real.pi^2 * Real.exp (2*F t))

/-- eq:variational-profile, L5577–5582. The unique minimizing log profile. -/
def halfLineMinimizer (t : Ici (0 : ℝ)) : ℝ :=
  Real.log ((1 + lengthVariationalConstant * (t : ℝ) +
    (Real.pi / Real.sinh Real.pi)^2 * (t : ℝ)^2)⁻¹)

/-- eq:variational-limit, L5573–5576. The directed small-area limit along a>0. -/
def VariationalLimit (L : ℝ) : Prop :=
  Tendsto (fun a => a * JSup L a) (𝓝[>] 0) (𝓝 lengthVariationalConstant)

/-- thm:variational, L5565–5583, and S-subsec:supp-calibration, L10826–10845.
The half-line characterization, unit area, exact energy and uniqueness. -/
def HalfLineMinimum : Prop :=
  HalfLineAreaCompetitor halfLineMinimizer ∧
    halfLineEnergy halfLineMinimizer = lengthVariationalConstant ∧
    ∀ f, HalfLineAreaCompetitor f →
      lengthVariationalConstant ≤ halfLineEnergy f ∧
        (halfLineEnergy f = lengthVariationalConstant ↔ f = halfLineMinimizer)

end KPZJT.Geometry
