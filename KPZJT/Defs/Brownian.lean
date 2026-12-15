module

public import KPZJT.Defs.Basic
public import PaperLib.Probability.FunctionalLimit.Donsker
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! The Brownian reference, change of measure and transforms of §§1, 3. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
noncomputable section
namespace KPZJT

/-- `def:twolayer`, L2527–2539. At unit time the accumulated variance is `variance * L`. -/
def wienerLaw (L variance : ℝ) : Measure Profile :=
  (ProbabilityTheory.wienerMeasure (variance * L).toNNReal : Measure Profile)

/-- `lem:bridge-conditioning`, L5716–5740. Affine 0-to-z bridge in the unit interval chart. -/
def bridgeChart (z : ℝ) (f : Profile) : Profile :=
  ⟨fun t => f t - (t : ℝ) * f 1 + (t : ℝ) * z, by fun_prop⟩

/-- `lem:bridge-conditioning`, L5716–5740. Everywhere-defined bridge law with physical variance. -/
def bridgeLaw (L variance z : ℝ) : Measure Profile :=
  (wienerLaw L variance).map (bridgeChart z)

/-- `eq:intro-clock`, L625–637. Physical path area with the factor from `x=L*t`. -/
def pathArea (L : ℝ) (η : Profile) : ℝ := L * ∫ t : unitInterval, Real.exp (η t)

/-- `eq:intro-gap`, L408–422. The value at physical position L. -/
def pathEnd (f : Profile) : ℝ := f 1

/-- `def:twolayer`, L2527–2539. Independent standard Brownian layers on the physical interval. -/
def layerLaw (L : ℝ) : Measure (Profile × Profile) := (wienerLaw L 1).prod (wienerLaw L 1)

/-- `def:twolayer`, L2527–2539. Interacting coordinate X. -/
def gap (b : Profile × Profile) : Profile := b.1 - b.2

/-- `def:twolayer`, L2527–2539. Real unnormalized probability density. -/
def layerWeight (L u v : ℝ) (b : Profile × Profile) : ℝ :=
  pathArea L (-gap b) ^ (-(u+v)) * Real.exp (-v * pathEnd (gap b))

/-- `eq:intro-gap`, L410–422. The (positive, finite) normalization in the probability law. -/
def brownianZ (L u v : ℝ) : ℝ := ∫ b, layerWeight L u v b ∂layerLaw L

/-- `def:twolayer`, L2527–2539. Law of both layers after tilting. -/
def tiltedLayerLaw (L u v : ℝ) : Measure (Profile × Profile) :=
  (layerLaw L).withDensity fun b => ENNReal.ofReal (layerWeight L u v b / brownianZ L u v)

/-- `def:twolayer`, L2527–2539. First marginal, on the ambient uniform path space. -/
def profileLaw (L u v : ℝ) : Measure Profile := (tiltedLayerLaw L u v).map Prod.fst

/-- `thm:known-stationarity`, L2292–2301. The same law expressed on the anchored state space. -/
def anchoredLaw (L u v : ℝ) : Measure AnchoredProfile := (profileLaw L u v).map anchor

/-- `eq:intro-N`, L431–444. The multipoint exponential observable, with complex tilts. -/
def incrementObservable {L d} (p : Partition L d) (lam : Fin d → ℂ) (f : Profile) : ℂ :=
  Complex.exp (∑ i, lam i * (p.increment f i : ℂ))

/-- `eq:intro-N`, L431–444, `prop:entire`, L2560–2575. Complex powers use the real log of the area. -/
def brownianIntegrand {L d} (p : Partition L d) (u v : ℂ) (lam : Fin d → ℂ)
    (b : Profile × Profile) : ℂ :=
  Complex.exp (-(u+v) * Real.log (pathArea L (-gap b)) - v * pathEnd (gap b)) *
    incrementObservable p lam b.1

/-- `eq:intro-N`, L431–444. Unnormalized Brownian numerator on all complex parameters. -/
def brownianNumerator {L d} (p : Partition L d) (u v : ℂ) (lam : Fin d → ℂ) : ℂ :=
  ∫ b, brownianIntegrand p u v lam b ∂layerLaw L

/-- `eq:intro-mgf`, L688–695. Observable integrated against the actual first marginal. -/
def stationaryTransform {L d} (p : Partition L d) (u v : ℝ) (lam : Fin d → ℂ) : ℂ :=
  ∫ f, incrementObservable p lam f ∂profileLaw L u v

/-- `eq:intro-gap`, L407–427. The first Brownian layer still starts at zero
under the normalized two-layer tilt. -/
theorem ae_profileLaw_startsAtZero (L u v : ℝ) : ∀ᵐ f ∂profileLaw L u v, f 0 = 0 := by
  have hset : MeasurableSet {f : Profile | f 0 = 0} :=
    (continuous_eval_const (0 : unitInterval)).measurable (measurableSet_singleton 0)
  rw [profileLaw, ae_map_iff measurable_fst.aemeasurable hset]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  let W := wienerLaw L 1
  have : IsProbabilityMeasure W := (wienerMeasure (1*L).toNNReal).property
  have hf : MeasurePreserving Prod.fst (W.prod W) W := measurePreserving_fst
  exact hf.quasiMeasurePreserving.tendsto_ae (ae_eval_zero_wienerMeasure (1*L).toNNReal)

/-- `thm:known-stationarity`, L2292–2312. Forgetting the anchor returns the exact
two-layer marginal used by the stationary transform and the finite-size limits. -/
theorem anchoredLaw_val (L u v : ℝ) :
    (anchoredLaw L u v).map Subtype.val = profileLaw L u v := by
  have h : Continuous anchor := by
    apply Continuous.subtype_mk
    exact continuous_id.sub (ContinuousMap.continuous_const'.comp (continuous_eval_const (0 : unitInterval)))
  rw [anchoredLaw, Measure.map_map measurable_subtype_coe h.measurable]
  calc
    _ = (profileLaw L u v).map id := Measure.map_congr (by
      filter_upwards [ae_profileLaw_startsAtZero L u v] with f hf
      ext t
      simp [anchor, hf])
    _ = _ := Measure.map_id

end KPZJT
