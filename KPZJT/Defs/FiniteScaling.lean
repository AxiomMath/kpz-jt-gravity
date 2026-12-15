module

public import KPZJT.Defs.Basic
public import KPZJT.Defs.Finite
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

open scoped BigOperators BoundedContinuousFunction Topology
open Filter MeasureTheory Set
namespace KPZJT

/-- Manuscript eq:root-scaling, L2871–2877, and eq:intro-scaling, L475–488. -/
noncomputable def epsilonN (L : ℝ) (N : ℕ) : ℝ := 2 * Real.sqrt (L / N)

/-- Manuscript eq:root-scaling, L2871–2877. -/
noncomputable def qN (L : ℝ) (N : ℕ) : ℝ := Real.exp (-epsilonN L N)

/-- Manuscript eq:root-scaling, L2871–2877. The real powers are taken using the real logarithm. -/
noncomputable def scaledRoots (L : ℝ) (N : ℕ) (u v r s : ℝ) : BoundaryRoots :=
  let q := qN L N
  ⟨q ^ v, -(q ^ s), q ^ u, -(q ^ r)⟩

/-- Manuscript eq:root-scaling, L2871–2877. -/
noncomputable def scaledRates (L : ℝ) (N : ℕ) (u v r s : ℝ) : BoundaryRates ℝ :=
  rootRates (qN L N) (scaledRoots L N u v r s)

/-- Manuscript eq:intro-scaling and eq:asep-limit-transform, L477–488 and L2943–2952. -/
noncomputable def meshIndex {L d} (p : Partition L d) (N : ℕ) (i : Fin (d + 1)) : ℕ :=
  ⌊(N : ℝ) * p.x i / L⌋₊

/-- Manuscript eq:intro-scaling, L477–488. Interpolating each unit rise by a ramp
gives the linearly interpolated height in the fixed unit-interval chart. -/
noncomputable def interpolatedHeight (L : ℝ) {N : ℕ} (τ : Configuration N) : Profile where
  toFun x := (epsilonN L N / 2) *
    ∑ i : Fin N, (if τ i then (1 : ℝ) else -1) *
      min 1 (max 0 ((N : ℝ) * (x : ℝ) - i.val))
  continuous_toFun := by fun_prop

/-- Manuscript eq:intro-scaling, L485–488. Left-constant step height on the physical interval. -/
noncomputable def stepHeight (L : ℝ) {N : ℕ} (τ : Configuration N) (x : ℝ) : ℝ :=
  (epsilonN L N / 2) * (discreteHeight τ ⌊(N : ℝ) * x / L⌋₊ : ℝ)

/-- Manuscript thm:asep-limit, L2935–2953. The static law of the interpolated stationary height. -/
noncomputable def asepProfileLaw (L : ℝ) (N : ℕ) (u v r s : ℝ) : Measure Profile :=
  ∑ τ : Configuration N,
    ENNReal.ofReal (asepMass (qN L N) (scaledRates L N u v r s) τ) •
      Measure.dirac (interpolatedHeight L τ)

/-- Manuscript thm:asep-limit, L2935–2942, and thm:asep-limit-all, L3113–3119.
The sup norm on `Profile` gives the test-function topology. -/
def WeakProfileLimit (μ : ℕ → Measure Profile) (ν : Measure Profile) : Prop :=
  IsProbabilityMeasure ν ∧ (∀ N : ℕ, 0 < N → IsProbabilityMeasure (μ N)) ∧
  ∀ f : Profile →ᵇ ℝ, Tendsto (fun N => ∫ x, f x ∂μ (N + 1)) atTop
    (𝓝 (∫ x, f x ∂ν))

/-- Manuscript thm:asep-limit, L2935–2942. -/
def ASEPLimitRegime (L u v r s : ℝ) : Prop :=
  (0 < L ∧ r = 1 ∧ s = 1) ∨ (L = 1 ∧ 0 < u + v ∧ 0 < r ∧ 0 < s)

/-- Manuscript eq:walk-identity, L3099–3105. -/
noncomputable def scaledStepTransform {L d} (p : Partition L d) (N : ℕ)
    (u v : ℝ) (lam : Fin d → ℂ) : ℂ :=
  ∑ τ : Configuration N, (asepMass (qN L N) (scaledRates L N u v 1 1) τ : ℂ) *
    Complex.exp (∑ i, lam i * ((stepHeight L τ (p.x i.succ) -
      stepHeight L τ (p.x i.castSucc) : ℝ) : ℂ))

/-- Manuscript eq:walk-limit, L3113–3119. Uses the interpolated increments. -/
noncomputable def scaledProfileTransform {L d} (p : Partition L d) (N : ℕ)
    (u v : ℝ) (lam : Fin d → ℂ) : ℂ :=
  ∑ τ : Configuration N, (asepMass (qN L N) (scaledRates L N u v 1 1) τ : ℂ) *
    Complex.exp (∑ i, lam i * (p.increment (interpolatedHeight L τ) i : ℂ))

/-- Manuscript eq:asep-limit-transform, L2943–2952, using thm:finite-transfer,
L2820–2823 for the continued ratio. -/
noncomputable def scaledTransferRatio {L d} (p : Partition L d) (N : ℕ)
    (u v r s : ℝ) (lam : Fin d → ℂ) : ℂ :=
  continuedTransferRatio (N := N) (qN L N) (complexRates (scaledRates L N u v r s))
    (meshIndex p N) (fun i => -(epsilonN L N / 2 : ℝ) * lam i)

/-- Manuscript S-sec:supp-cycles, L10885–10894. Positive-base complex power, using the real logarithm. -/
noncomputable def positiveComplexPow (q : ℝ) (s : ℂ) : ℂ :=
  Complex.exp ((Real.log q : ℂ) * s)

/-- Manuscript S-sec:supp-cycles, L10885–10894, and S-w-lem:qgamma, L11005–11020.
Jackson's meromorphic function for `0 < q < 1`, represented by its expression off the poles. -/
noncomputable def qGamma (q : ℝ) (s : ℂ) : ℂ :=
  qPochhammer q q * positiveComplexPow (1 - q) (1 - s) /
    qPochhammer q (positiveComplexPow q s)

/-- Manuscript subsec:asep-walk, L3054–3065. Walk step words enumerate all choices of the
four equally likely coordinate steps. -/
abbrev ASEPWalk (N : ℕ) := Fin N → Fin 4

/-- Manuscript subsec:asep-walk, L3054–3065. The oscillator coordinate of the walk. -/
def walkS {N : ℕ} (ω : ASEPWalk N) (k : ℕ) : ℤ :=
  ∑ i : Fin N, if i.val < k then (![1, -1, 0, 0] : Fin 4 → ℤ) (ω i) else 0

/-- Manuscript subsec:asep-walk, L3054–3065. The second coordinate of the two-dimensional walk. -/
def walkS' {N : ℕ} (ω : ASEPWalk N) (k : ℕ) : ℤ :=
  ∑ i : Fin N, if i.val < k then (![0, 0, 1, -1] : Fin 4 → ℤ) (ω i) else 0

/-- Manuscript subsec:asep-walk, L3057–3061. -/
noncomputable def walkMinimum {N : ℕ} (ω : ASEPWalk N) : ℤ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (N + 1) => walkS ω i.val)

/-- Manuscript subsec:asep-walk, L3057–3061. -/
noncomputable def walkPole {N : ℕ} (q : ℝ) (ω : ASEPWalk N) (i : Fin (N + 1)) : ℂ :=
  (q : ℂ) ^ (walkS ω i.val - walkMinimum ω).toNat

/-- Manuscript subsec:asep-walk, L3073–3075. -/
noncomputable def walkMeshHeight (L : ℝ) {N : ℕ} (ω : ASEPWalk N) (k : ℕ) : ℝ :=
  (epsilonN L N / 2) * (↑(walkS ω k) + ↑(walkS' ω k))

/-- Manuscript S-w-lem:qparts, L11423–11432.
Coefficient of `τ^j` in `P(τ) = ∏_i (1 - p_i*τ)`. -/
noncomputable def walkPolynomialCoeff {m : ℕ} (p : Fin m → ℂ) (j : ℕ) : ℂ :=
  ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard j, ∏ i ∈ S, -p i

/-- Manuscript eq:walk-H L3085–3093, S-w-lem:qgamma L11005–11020 and
S-w-lem:qparts L11423–11432. In each coefficient term of `J_P(s)/Γ_q(s)`,
omit the factor `1-q^(s+j)` from the infinite product. The cancellation applies
at every zero of this factor, including its imaginary translates. -/
noncomputable def regularizedQMellin {m : ℕ} (q : ℝ) (p : Fin m → ℂ) (s : ℂ) : ℂ :=
  (∑ j ∈ Finset.range (m + 1),
    walkPolynomialCoeff p j *
      (∏ l ∈ Finset.range j, (1 - positiveComplexPow q (s + l))) *
        qPochhammer q (positiveComplexPow q (s + j + 1))) /
    (qPochhammer q q * positiveComplexPow (1 - q) (1 - s))

/-- Manuscript eq:walk-H, L3085–3093, and S-w-eq:Hnd, L11459–11464. The uniform
walk average uses `4^N` words, `n = N/L`, and logarithmic spacing `h_q = epsilonN`. -/
noncomputable def asepFiniteNumerator {L d} (p : Partition L d) (N : ℕ)
    (u v : ℂ) (lam : Fin d → ℂ) : ℂ :=
  let q := qN L N
  let s := u + v
  (epsilonN L N : ℂ) * positiveComplexPow ((N : ℝ) / L) s *
    (∑ ω : ASEPWalk N,
      positiveComplexPow q (-s * (walkMinimum ω : ℂ) + v * (walkS ω N : ℂ)) *
        regularizedQMellin q (walkPole q ω) s *
        Complex.exp (∑ i, lam i * ((walkMeshHeight L ω (meshIndex p N i.succ) -
          walkMeshHeight L ω (meshIndex p N i.castSucc) : ℝ) : ℂ))) / (4 : ℂ) ^ N

end KPZJT
