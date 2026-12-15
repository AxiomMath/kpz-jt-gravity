module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Connected.Basic

/-! The Barnes integrand, its parameter domain, and its nested contour data. -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped BigOperators Topology

namespace KPZJT

/-- `eq:contour-domain`, L4659–4667. The coordinates are `(u,v,λ)`. -/
abbrev BarnesParams (d : ℕ) := ℂ × ℂ × (Fin d → ℂ)

/-- `S-ct:def2`, L9240–9258. The nonpositive integer lattice in the complex plane. -/
def nonpositiveIntegers : Set ℂ := Set.range (fun n : ℕ => -(n : ℂ))

/-- `S-ct:def2`, L9240–9258. The nonnegative integer lattice in the complex plane. -/
def nonnegativeIntegers : Set ℂ := Set.range (fun n : ℕ => (n : ℂ))

/-- `eq:contour-Xi`, L4640–4655. Consecutive increments of the tilt, with the stated sign. -/
def barnesDelta {d : ℕ} (p : BarnesParams (d + 1)) (i : Fin d) : ℂ :=
  p.2.2 i.castSucc - p.2.2 i.succ

/-- `eq:contour-domain`, L4659–4667 and `S-ct:def2`, L9240–9258. -/
def barnesDomain (d : ℕ) : Set (BarnesParams (d + 1)) :=
  {p | (2 * p.1 + p.2.2 0) ∉ nonpositiveIntegers ∧
    (∀ i, (2 * p.2.1 - p.2.2 i) ∉ nonpositiveIntegers) ∧
    (∀ i, barnesDelta p i ∉ nonnegativeIntegers) ∧
    p.1 + p.2.1 ∉ nonpositiveIntegers}

/-- `eq:vertical-chamber`, L4675–4679. The chamber in complex parameters. -/
def verticalChamber {d : ℕ} (p : BarnesParams (d + 1)) : Prop :=
  0 < (2 * p.1 + p.2.2 0).re ∧ 0 < (2 * p.2.1 - p.2.2 (Fin.last d)).re ∧
    ∀ i, (barnesDelta p i).re < 0

/-- `prop:chamber-evaluation`, L4703–4706. The real strict chamber. -/
def realBarnesChamber {d : ℕ} (u v : ℝ) (lam : Fin (d + 1) → ℝ) : Prop :=
  -2 * u < lam 0 ∧ StrictMono lam ∧ lam (Fin.last d) < 2 * v

/-- `eq:contour-Xi`, L4640–4657. Lean's inverse of the total Gamma function is the entire
reciprocal Gamma function, including its zeros at the nonpositive integers. -/
def reciprocalGamma (z : ℂ) : ℂ := (Complex.Gamma z)⁻¹

/-- `eq:contour-Xi`, L4640–4657. The two independent sign choices used at the vertices. -/
def barnesSign (b : Bool) : ℂ := if b then 1 else -1

/-- `eq:contour-Xi`, L4640–4657. The Gamma arguments at a transition. -/
def barnesTransitionArg {d : ℕ} (p : BarnesParams (d + 1)) (w : Fin (d + 1) → ℂ)
    (i : Fin d) (a b : Bool) : ℂ :=
  (-barnesDelta p i + barnesSign a * w i.castSucc + barnesSign b * w i.succ) / 2

/-- `eq:contour-Xi`, L4640–4657, and `S-ct:open-kpz-entire-Xi-definition`, L8830–8848. -/
def barnesIntegrand {d : ℕ} (tau : Fin (d + 1) → ℝ) (p : BarnesParams (d + 1))
    (w : Fin (d + 1) → ℂ) : ℂ :=
  Complex.exp ((∑ i, (tau i : ℂ) * ((p.2.2 i)^2 + (w i)^2)) / 4) *
    (∏ i, reciprocalGamma (w i) * reciprocalGamma (-w i)) *
    (∏ a : Bool, Complex.Gamma (p.1 + (p.2.2 0 + barnesSign a * w 0) / 2) *
      Complex.Gamma (p.2.1 - (p.2.2 (Fin.last d) + barnesSign a * w (Fin.last d)) / 2)) *
    (∏ i : Fin d, ∏ a : Bool, ∏ b : Bool, Complex.Gamma (barnesTransitionArg p w i a b))

/-- `S-ct:open-kpz-side-and-collision-conditions`, L9157–9181. All denominator-free Gamma
arguments avoid their poles. -/
def avoidsBarnesGammaPoles {d : ℕ} (p : BarnesParams (d + 1)) (w : Fin (d + 1) → ℂ) : Prop :=
  (∀ a : Bool, p.1 + (p.2.2 0 + barnesSign a * w 0) / 2 ∉ nonpositiveIntegers) ∧
  (∀ a : Bool, p.2.1 - (p.2.2 (Fin.last d) + barnesSign a * w (Fin.last d)) / 2 ∉
    nonpositiveIntegers) ∧
  ∀ (i : Fin d) (a b : Bool), barnesTransitionArg p w i a b ∉ nonpositiveIntegers

/-- `S-ct:def:open-kpz-pole-data`, L8866–8875. Left pole string. -/
def leftBarnesString (a : ℂ) : Set ℂ := Set.range (fun n : ℕ => a - 2 * (n : ℂ))

/-- `S-ct:def:open-kpz-pole-data`, L8866–8875. Right pole string. -/
def rightBarnesString (a : ℂ) : Set ℂ := Set.range (fun n : ℕ => a + 2 * (n : ℂ))

/-- `S-ct:open-kpz-left-right-pole-strings`, L8877–8920. Candidate left poles. -/
def barnesLeftPoles {d : ℕ} (p : BarnesParams (d + 1)) (i : Fin (d + 1)) (z : ℂ) : Set ℂ :=
  (if hi : 0 < i.val then
    let a := barnesDelta p ⟨i.val - 1, by omega⟩
    leftBarnesString (a + z) ∪ leftBarnesString (a - z)
  else leftBarnesString (-2 * p.1 - p.2.2 0)) ∪
  (if i = Fin.last d then leftBarnesString (p.2.2 (Fin.last d) - 2 * p.2.1) else ∅)

/-- `S-ct:open-kpz-left-right-pole-strings`, L8877–8920. Candidate right poles. -/
def barnesRightPoles {d : ℕ} (p : BarnesParams (d + 1)) (i : Fin (d + 1)) (z : ℂ) : Set ℂ :=
  (if hi : 0 < i.val then
    let a := barnesDelta p ⟨i.val - 1, by omega⟩
    rightBarnesString (-a + z) ∪ rightBarnesString (-a - z)
  else rightBarnesString (2 * p.1 + p.2.2 0)) ∪
  (if i = Fin.last d then rightBarnesString (2 * p.2.1 - p.2.2 (Fin.last d)) else ∅)

/-- `S-ct:open-kpz-future-collision-set`, L8923–8935. Points pinching the next separator. -/
def barnesCollision {d : ℕ} (p : BarnesParams (d + 1)) (i : Fin (d + 1)) : Set ℂ :=
  if hi : i.val < d then
    {z | (barnesLeftPoles p (Fin.succ ⟨i.val, hi⟩) z ∩
      barnesRightPoles p (Fin.succ ⟨i.val, hi⟩) z).Nonempty}
  else ∅

/-- `S-ct:open-kpz-propagated-boundary-pole-strings`, L8938–8950. Propagated left poles. -/
def barnesPropagatedLeft {d : ℕ} (p : BarnesParams (d + 1)) (i : Fin (d + 1)) : Set ℂ :=
  leftBarnesString (p.2.2 i - 2 * p.2.1)

/-- `S-ct:open-kpz-propagated-boundary-pole-strings`, L8938–8950. Propagated right poles. -/
def barnesPropagatedRight {d : ℕ} (p : BarnesParams (d + 1)) (i : Fin (d + 1)) : Set ℂ :=
  rightBarnesString (2 * p.2.1 - p.2.2 i)

/-- `S-ct:open-kpz-effective-side-strings`, L8952–8975. Effective left poles. -/
def barnesEffectiveLeft {d : ℕ} (p : BarnesParams (d + 1)) (i : Fin (d + 1)) (z : ℂ) : Set ℂ :=
  barnesLeftPoles p i z ∪ (barnesPropagatedLeft p i \ barnesRightPoles p i z)

/-- `S-ct:open-kpz-effective-side-strings`, L8952–8975. Effective right poles. -/
def barnesEffectiveRight {d : ℕ} (p : BarnesParams (d + 1)) (i : Fin (d + 1)) (z : ℂ) : Set ℂ :=
  barnesRightPoles p i z ∪ (barnesPropagatedRight p i \ (barnesLeftPoles p i z ∪
    barnesPropagatedLeft p i))

/-- `S-ct:def:open-kpz-pole-data`, L8977–8981. Collision and propagated boundary sets. -/
def barnesAvoidance {d : ℕ} (p : BarnesParams (d + 1)) (i : Fin (d + 1)) : Set ℂ :=
  barnesCollision p i ∪ barnesPropagatedLeft p i ∪ barnesPropagatedRight p i

/-- `S-ct:def:parametrized-bromwich-separator`, L9018–9037. A finite subdivision makes the
curve `C¹` on each closed piece, using the one-sided derivatives at its endpoints. -/
def locallyPiecewiseC1 (gamma : ℝ → ℂ) : Prop :=
  ∀ a b : ℝ, a < b → ∃ cut : Finset ℝ, ∀ x y : ℝ,
    x ∈ insert a (insert b (↑cut : Set ℝ)) → y ∈ insert a (insert b (↑cut : Set ℝ)) →
    a ≤ x → x < y → y ≤ b → Disjoint (Ioo x y) (↑cut : Set ℝ) →
    ContDiffOn ℝ 1 gamma (Icc x y)

/-- `S-ct:def:parametrized-bromwich-separator`, L9018–9037. The components are labelled by
which real tail they contain, and the parameter increases along the contour. -/
structure IsBromwichSeparator (gamma : ℝ → ℂ) (left right : Set ℂ) : Prop where
  continuous : Continuous gamma
  injective : Function.Injective gamma
  piecewiseC1 : locallyPiecewiseC1 gamma
  verticalTails : ∃ T : ℝ, 0 < T ∧ ∃ xNeg xPos : ℝ,
    (∀ s : ℝ, s ≤ -T → gamma s = (xNeg : ℂ) + Complex.I * (s : ℂ)) ∧
    (∀ s : ℝ, T ≤ s → gamma s = (xPos : ℂ) + Complex.I * (s : ℂ))
  components : left ∪ right = (Set.range gamma)ᶜ ∧ Disjoint left right ∧
    (∃ z ∈ left, left = connectedComponentIn (Set.range gamma)ᶜ z) ∧
    (∃ z ∈ right, right = connectedComponentIn (Set.range gamma)ᶜ z)
  realTails : (∃ x : ℝ, ∀ y : ℝ, y < x → (y : ℂ) ∈ left) ∧
    ∃ x : ℝ, ∀ y : ℝ, x < y → (y : ℂ) ∈ right

/-- `S-ct:def:open-kpz-barnes-admissible-family`, L9044–9079. Functions of exactly the earlier
complex coordinates, bundled with their Borel derivatives. -/
structure BarnesContourFamily (d : ℕ) where
  gamma : (i : Fin d) → ({j : Fin d // j < i} → ℂ) × ℝ → ℂ
  derivative : (i : Fin d) → ({j : Fin d // j < i} → ℂ) × ℝ → ℂ
  measurable_gamma : ∀ i, Measurable (gamma i)
  measurable_derivative : ∀ i, Measurable (derivative i)

/-- `S-ct:open-kpz-recursive-contour-points`, L9065–9083. The generated variables, in order. -/
def BarnesContourFamily.point {d : ℕ} (C : BarnesContourFamily d) (s : Fin d → ℝ)
    (i : Fin d) : ℂ :=
  C.gamma i (fun j => C.point s j.val, s i)
termination_by i.val

/-- `S-ct:open-kpz-contour-slices`, L9084–9101. The contour parametrization at a fixed prefix. -/
def BarnesContourFamily.slice {d : ℕ} (C : BarnesContourFamily d) (s : Fin d → ℝ)
    (i : Fin d) (r : ℝ) : ℂ := C.gamma i (fun j => C.point s j.val, r)

/-- `S-ct:open-kpz-side-and-collision-conditions`, L9113–9135. The immediately previous point. -/
def BarnesContourFamily.previous {d : ℕ} (C : BarnesContourFamily d) (s : Fin d → ℝ)
    (i : Fin d) : ℂ :=
  if hi : 0 < i.val then C.point s ⟨i.val - 1, by omega⟩ else 0

/-- `S-ct:open-kpz-pulled-back-integrand`, L9176–9185. The ordinary integrand on `ℝ^d`,
using the product of slice derivatives in the recursive parametrization. -/
def barnesPullback {d : ℕ} (tau : Fin (d + 1) → ℝ) (p : BarnesParams (d + 1))
    (C : BarnesContourFamily (d + 1)) (s : Fin (d + 1) → ℝ) : ℂ :=
  barnesIntegrand tau p (C.point s) * ∏ i, C.derivative i (fun j => C.point s j.val, s i)

/-- `S-ct:def:open-kpz-barnes-admissible-family`, L9044–9204. Separation and differentiability
are required on each generated slice. The uniform bound is over compact prefix cubes. -/
structure BarnesAdmissible {d : ℕ} (tau : Fin (d + 1) → ℝ) (p : BarnesParams (d + 1))
    (C : BarnesContourFamily (d + 1)) : Prop where
  separation : ∀ (s : Fin (d + 1) → ℝ) i, ∃ left right : Set ℂ,
    IsBromwichSeparator (C.slice s i) left right ∧
    barnesEffectiveLeft p i (C.previous s i) ⊆ left ∧
    barnesEffectiveRight p i (C.previous s i) ⊆ right ∧
    Disjoint (Set.range (C.slice s i)) (barnesCollision p i)
  derivative_agrees : ∀ s i r, DifferentiableAt ℝ (C.slice s i) r →
    HasDerivAt (C.slice s i) (C.derivative i (fun j => C.point s j.val, r)) r
  uniformClearance : ∀ T : ℝ, 0 < T → ∀ i, ∃ eta : ℝ, 0 < eta ∧
    ∀ (s : Fin (d + 1) → ℝ), (∀ j < i, s j ∈ Icc (-T) T) →
    ∀ z ∈ barnesEffectiveLeft p i (C.previous s i) ∪ barnesEffectiveRight p i (C.previous s i) ∪
      barnesCollision p i, ∀ r : ℝ, eta ≤ dist z (C.slice s i r)
  noGammaPoles : ∀ s, avoidsBarnesGammaPoles p (C.point s)
  integrable : Integrable (barnesPullback tau p C) volume

/-- `S-ct:open-kpz-iterated-contour-integral`, L9186–9204, and `eq:intro-J`, L829–833. The
value on a specified family. Independence is a conclusion of the Barnes theorem. -/
def barnesContourValue {d : ℕ} (tau : Fin (d + 1) → ℝ) (p : BarnesParams (d + 1))
    (C : BarnesContourFamily (d + 1)) : ℂ :=
  (8 * (Real.pi : ℂ) * Complex.I)⁻¹ ^ (d + 1) *
    (∏ i : Fin d, reciprocalGamma (-barnesDelta p i)) *
    ∫ s : Fin (d + 1) → ℝ, barnesPullback tau p C s

end KPZJT
