module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

@[expose] public section

open scoped BigOperators
namespace KPZJT

/-- Manuscript eq:intro-roots, L449–465. Right roots are `A,B`, left roots are `C,D`. -/
structure BoundaryRoots where
  A : ℝ
  B : ℝ
  C : ℝ
  D : ℝ

/-- Manuscript eq:intro-roots, L449–465 and thm:finite-transfer, L2842–2848.
The rate field may be complex for the finite tree continuation. -/
structure BoundaryRates (𝕜 : Type*) where
  α : 𝕜
  β : 𝕜
  γ : 𝕜
  δ : 𝕜

/-- Manuscript eq:intro-roots, L449–465. -/
def physicalRoots (q : ℝ) (R : BoundaryRoots) : Prop :=
  0 ≤ q ∧ q < 1 ∧ 0 ≤ R.A ∧ 0 ≤ R.C ∧ -1 < R.B ∧ R.B ≤ 0 ∧
    -1 < R.D ∧ R.D ≤ 0

/-- Manuscript eq:intro-roots, L449–465. -/
def physicalRates (q : ℝ) (R : BoundaryRates ℝ) : Prop :=
  0 ≤ q ∧ q < 1 ∧ 0 < R.α ∧ 0 < R.β ∧ 0 ≤ R.γ ∧ 0 ≤ R.δ

/-- Manuscript eq:intro-roots and eq:asep-root-rates, L456–459 and L2728–2731. -/
noncomputable def rootRates (q : ℝ) (R : BoundaryRoots) : BoundaryRates ℝ :=
  let α := (1 - q) / ((1 + R.C) * (1 + R.D))
  let β := (1 - q) / ((1 + R.A) * (1 + R.B))
  ⟨α, β, -R.C * R.D * α, -R.A * R.B * β⟩

/-- Manuscript S-w-eq:ABCD, L10898–10903. The Boolean selects the positive sign. -/
noncomputable def rateRoot (q x y : ℝ) (plus : Bool) : ℝ :=
  let b := 1 - q - x + y
  (b + (if plus then 1 else -1) * Real.sqrt (b ^ 2 + 4 * x * y)) / (2 * x)

/-- Manuscript S-w-eq:ABCD, L10898–10903. -/
noncomputable def ratesRoots (q : ℝ) (R : BoundaryRates ℝ) : BoundaryRoots :=
  ⟨rateRoot q R.β R.δ true, rateRoot q R.β R.δ false,
    rateRoot q R.α R.γ true, rateRoot q R.α R.γ false⟩

/-- Manuscript eq:asep-convergent-domain, L2723–2739. -/
def oscillatorConvergenceDomain (R : BoundaryRoots) : Prop :=
  0 ≤ R.A ∧ R.A < 1 ∧ 0 ≤ R.C ∧ R.C < 1 ∧
    -1 < R.B ∧ R.B ≤ 0 ∧ -1 < R.D ∧ R.D ≤ 0

/-- Manuscript eq:asep-generator, L2690–2704. Boolean `true` denotes occupancy. -/
abbrev Configuration (N : ℕ) := Fin N → Bool

/-- Manuscript eq:intro-heights, L466–472. Site numbering in Lean starts at 0. -/
def occupation {N : ℕ} (τ : Configuration N) (k : ℕ) : ℕ :=
  ∑ i : Fin N, if i.val < k ∧ τ i = true then 1 else 0

/-- Manuscript eq:intro-heights, L466–472. -/
def discreteHeight {N : ℕ} (τ : Configuration N) (k : ℕ) : ℤ :=
  2 * (occupation τ k : ℤ) - k

/-- Manuscript eq:asep-generator, L2694–2701. The two endpoints contribute separately,
so both boundary mechanisms act at the same site when `N = 1`. -/
noncomputable def asepGenerator {N : ℕ} (q : ℂ) (R : BoundaryRates ℂ) :
    Configuration N → Configuration N → ℂ := fun τ η =>
  let Δ := fun σ : Configuration N => (if η = σ then (1 : ℂ) else 0) -
    (if η = τ then (1 : ℂ) else 0)
  (∑ i : Fin N, ∑ j : Fin N,
    if j.val = i.val + 1 then
      (if τ i && !(τ j) then 1 else if τ j && !(τ i) then q else 0) *
        Δ (Function.update (Function.update τ i (τ j)) j (τ i))
    else 0) +
  ∑ i : Fin N,
    ((if i.val = 0 then (if τ i then R.γ else R.α) else 0) +
      (if i.val + 1 = N then (if τ i then R.β else R.δ) else 0)) *
      Δ (Function.update τ i (!(τ i)))

/-- Manuscript eq:asep-generator, L2694–2701 and thm:finite-transfer, L2842–2848.
The four real boundary rates viewed as complex parameters. -/
def complexRates (R : BoundaryRates ℝ) : BoundaryRates ℂ := ⟨R.α, R.β, R.γ, R.δ⟩

/-- Manuscript thm:finite-transfer, L2812–2824 and L2842–2850. Complex polynomials in
the four boundary rates at fixed bulk bias and block tilts. -/
abbrev RatePoly := MvPolynomial (Fin 4) ℂ

/-- Manuscript eq:intro-roots, L449–465 and thm:finite-transfer, L2842–2850.
The four variables are evaluated in the order α, β, γ, δ. -/
noncomputable def atRates (R : BoundaryRates ℂ) : RatePoly →+* ℂ :=
  MvPolynomial.eval ![R.α, R.β, R.γ, R.δ]

/-- Manuscript thm:finite-transfer, L2842–2848 and S-sec:supp-cycles-proof, L11157–11162.
A parent map encodes a directed spanning tree when every vertex reaches the fixed root. -/
def asRootedTree {N : ℕ} (root : Configuration N) (parent : Configuration N → Configuration N) :
    Prop :=
  parent root = root ∧ ∀ τ, (parent^[Fintype.card (Configuration N)]) τ = root

/-- Manuscript thm:finite-transfer, L2842–2848 and S-sec:supp-cycles-proof, L11157–11162.
Edges of weight zero contribute zero, so enumeration may use the complete directed graph. -/
noncomputable def treeWeight {N : ℕ} (q : ℂ) (R : BoundaryRates ℂ)
    (root : Configuration N) : ℂ := by
  classical
  exact ∑ parent : Configuration N → Configuration N,
    if asRootedTree root parent then
      ∏ τ ∈ Finset.univ.erase root, asepGenerator q R τ (parent τ)
    else 0

/-- Manuscript thm:finite-transfer, L2842–2848 and S-sec:supp-cycles-proof, L11157–11162. -/
noncomputable def treeNormalizer (N : ℕ) (q : ℂ) (R : BoundaryRates ℂ) : ℂ :=
  ∑ τ : Configuration N, treeWeight q R τ

/-- Manuscript eq:asep-generator, L2694–2704, and eq:MPA, L2712–2721.
An invariant probability vector has nonnegative entries, total mass one, and zero
product with the row generator. -/
def ASEPStationaryLaw {N : ℕ} (q : ℝ) (R : BoundaryRates ℝ) (μ : Configuration N → ℝ) :
    Prop :=
  (∀ τ, 0 ≤ μ τ) ∧ (∑ τ, μ τ) = 1 ∧
  ∀ η, (∑ τ, (μ τ : ℂ) * asepGenerator q (complexRates R) τ η) = 0

/-- Manuscript eq:MPA, L2712–2717 and S-sec:supp-cycles-proof, L11157–11162.
On physical rates the tree normalizer is strictly positive and the quotient gives the
stationary probability mass function. -/
noncomputable def asepMass {N : ℕ} (q : ℝ) (R : BoundaryRates ℝ)
    (τ : Configuration N) : ℝ :=
  (treeWeight (q : ℂ) (complexRates R) τ / treeNormalizer N (q : ℂ) (complexRates R)).re

/-- Manuscript eq:finite-transfer, L2812–2818. Endpoints are indexed by `Fin (d+1)`. -/
structure FinitePartition (N d : ℕ) where
  k : Fin (d + 1) → ℕ
  first : k 0 = 0
  last : k (Fin.last d) = N
  strict : StrictMono k

/-- Manuscript eq:finite-transfer, L2812–2818. Mesh partitions may initially have empty blocks. -/
def blockSize {d : ℕ} (k : Fin (d + 1) → ℕ) (i : Fin d) : ℕ :=
  k i.succ - k i.castSucc

/-- Manuscript eq:qcontour-identity, L767–770. -/
def blockOccupations {N d : ℕ} (τ : Configuration N) (k : Fin (d + 1) → ℕ)
    (i : Fin d) : ℕ := occupation τ (k i.succ) - occupation τ (k i.castSucc)

/-- Manuscript eq:finite-transfer, L2812–2818. -/
noncomputable def heightObservable {N d : ℕ} (τ : Configuration N) (k : Fin (d + 1) → ℕ)
    (s : Fin d → ℂ) : ℂ :=
  Complex.exp (-∑ i, s i * ((discreteHeight τ (k i.succ) : ℂ) -
    (discreteHeight τ (k i.castSucc) : ℂ)))

/-- Manuscript eq:finite-transfer, L2812–2818. -/
noncomputable def stationaryHeightTransform {N d : ℕ} (q : ℝ) (R : BoundaryRates ℝ)
    (k : Fin (d + 1) → ℕ) (s : Fin d → ℂ) : ℂ :=
  ∑ τ : Configuration N, (asepMass q R τ : ℂ) * heightObservable τ k s

/-- Manuscript eq:qcontour-identity, L767–770 and S9 L11157–11162. -/
noncomputable def stationaryOccupationTransform {N d : ℕ} (q : ℝ) (R : BoundaryRates ℝ)
    (k : Fin (d + 1) → ℕ) (t : Fin d → ℂ) : ℂ :=
  ∑ τ : Configuration N, (asepMass q R τ : ℂ) *
    ∏ i, t i ^ (2 * blockOccupations τ k i)

/-- Manuscript thm:main-qcontour discussion, L789–792, and thm:assembly, L5861–5867.
The height generating function has integer exponents at nonzero tilts. -/
noncomputable def stationaryHeightGenerating {N d : ℕ} (q : ℝ) (R : BoundaryRates ℝ)
    (k : Fin (d + 1) → ℕ) (t : Fin d → ℂ) : ℂ :=
  ∑ τ : Configuration N, (asepMass q R τ : ℂ) *
    ∏ i, t i ^ (discreteHeight τ (k i.succ) - discreteHeight τ (k i.castSucc))

/-- Manuscript thm:finite-transfer, L2842–2850.
A representative of the meromorphic normalized ratio, via finite tree polynomials in the
complexified rates. Pointwise values are taken where the tree denominator is nonzero. -/
noncomputable def continuedTransferRatio {N d : ℕ} (q : ℂ) (R : BoundaryRates ℂ)
    (k : Fin (d + 1) → ℕ) (s : Fin d → ℂ) : ℂ :=
  (∑ τ : Configuration N, treeWeight q R τ * heightObservable τ k s) / treeNormalizer N q R

/-- Manuscript eq:intro-aw-pieces and sec:qcontour, L715–717 and L3242–3247. -/
noncomputable def qPochhammer (q : ℝ) (a : ℂ) : ℂ :=
  ∏' j : ℕ, (1 - a * (q : ℂ) ^ j)

/-- Manuscript lem:boundary-exact, L4241–4253. -/
def qFactorial (q : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (1 - q ^ (j + 1))

/-- Manuscript lem:boundary-exact, L4241–4246. -/
noncomputable def qBinomial (q : ℝ) (n j : ℕ) : ℝ :=
  qFactorial q n / (qFactorial q j * qFactorial q (n - j))

/-- Manuscript lem:boundary-exact, L4241–4246. -/
noncomputable def rogersSzego (q x y : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), qBinomial q n j * x ^ j * y ^ (n - j)

/-- Manuscript lem:boundary-exact, L4241–4246 and eq:lifted-boundaries L2774–2778. -/
noncomputable def oscillatorW (q : ℝ) (R : BoundaryRoots) (n : ℕ) : ℂ :=
  ((rogersSzego q R.C R.D n / Real.sqrt (qFactorial q n) : ℝ) : ℂ)

/-- Manuscript lem:boundary-exact, L4241–4246 and eq:lifted-boundaries L2774–2778. -/
noncomputable def oscillatorV (q : ℝ) (R : BoundaryRoots) (n : ℕ) : ℂ :=
  ((rogersSzego q R.A R.B n / Real.sqrt (qFactorial q n) : ℝ) : ℂ)

/-- Manuscript eq:lifted-transfer, L2747–2769. -/
noncomputable def oscillatorScale (q : ℝ) : ℝ := (Real.sqrt (1 - q))⁻¹

/-- Manuscript eq:lifted-transfer, L2747–2752. Matrix entries use the row-column convention. -/
noncomputable def qAnnihilation (q : ℝ) (x y : ℕ) : ℂ :=
  if x + 1 = y then ((oscillatorScale q * Real.sqrt (1 - q ^ y) : ℝ) : ℂ) else 0

/-- Manuscript eq:lifted-transfer, L2747–2752. -/
noncomputable def qCreation (q : ℝ) (x y : ℕ) : ℂ := qAnnihilation q y x

/-- Manuscript eq:lifted-transfer, L2763–2769.
Left-to-right steps increase the height coordinate by one. -/
noncomputable def liftedTPlus (q : ℝ) (x y : ℕ × ℤ) : ℂ :=
  (if x.2 = y.2 then qAnnihilation q x.1 y.1 else 0) +
  (if x.1 = y.1 ∧ x.2 + 1 = y.2 then (oscillatorScale q : ℂ) else 0)

/-- Manuscript eq:lifted-transfer, L2763–2769.
Left-to-right steps decrease the height coordinate by one. -/
noncomputable def liftedTMinus (q : ℝ) (x y : ℕ × ℤ) : ℂ := liftedTPlus q y x

/-- Manuscript eq:lifted-transfer, L2765–2773. -/
noncomputable def liftedT (q : ℝ) (x y : ℕ × ℤ) : ℂ :=
  liftedTPlus q x y + liftedTMinus q x y

/-- Manuscript eq:tilt-kernel, L2792–2797. -/
noncomputable def liftedTilt (q : ℝ) (s : ℂ) (x y : ℕ × ℤ) : ℂ :=
  Complex.exp (-s) * liftedTPlus q x y + Complex.exp s * liftedTMinus q x y

/-- Manuscript eq:lifted-transfer, L2765–2773. Support of all outgoing transitions. -/
def liftedNeighbors (x : ℕ × ℤ) : Finset (ℕ × ℤ) :=
  {(x.1 + 1, x.2), (x.1 - 1, x.2), (x.1, x.2 + 1), (x.1, x.2 - 1)}

/-- Manuscript eq:finite-transfer, L2812–2818. Product order follows the block order. -/
def blockTiltWord {d : ℕ} (m : Fin d → ℕ) (s : Fin d → ℂ) : List ℂ :=
  (List.ofFn fun i => List.replicate (m i) (s i)).flatten

/-- Manuscript eq:lifted-boundaries and eq:finite-transfer, L2774–2781 and L2812–2818.
Finite right-boundary contraction, starting at lattice state `x`. -/
noncomputable def liftedRightContraction (q : ℝ) (R : BoundaryRoots) :
    List ℂ → (ℕ × ℤ) → ℂ
  | [], x => if x.2 = 0 then oscillatorV q R x.1 else 0
  | s :: tail, x => ∑ y ∈ liftedNeighbors x, liftedTilt q s x y *
      liftedRightContraction q R tail y

/-- Manuscript eq:lifted-boundaries and eq:finite-transfer, L2774–2781 and L2812–2818.
Sum over starting free coordinates for a fixed starting oscillator index. -/
noncomputable def liftedStartSlice (q : ℝ) (R : BoundaryRoots) (word : List ℂ) (n : ℕ) : ℂ :=
  ∑ χ ∈ Finset.Icc (-(word.length : ℤ)) (word.length : ℤ),
    oscillatorW q R n * liftedRightContraction q R word (n, χ)

/-- Manuscript eq:finite-transfer, L2812–2823. Absolute convergence concerns the
individual weighted paths, so take norms before adding any of the transitions. -/
noncomputable def liftedRightAbsolute (q : ℝ) (R : BoundaryRoots) :
    List ℂ → (ℕ × ℤ) → ℝ
  | [], x => if x.2 = 0 then ‖oscillatorV q R x.1‖ else 0
  | s :: tail, x => ∑ y ∈ liftedNeighbors x, ‖liftedTilt q s x y‖ *
      liftedRightAbsolute q R tail y

/-- Manuscript eq:finite-transfer, L2812–2823. -/
noncomputable def liftedAbsoluteSlice (q : ℝ) (R : BoundaryRoots) (word : List ℂ)
    (n : ℕ) : ℝ :=
  ∑ χ ∈ Finset.Icc (-(word.length : ℤ)) (word.length : ℤ),
    ‖oscillatorW q R n‖ * liftedRightAbsolute q R word (n, χ)

/-- Manuscript eq:finite-transfer, L2812–2823. -/
noncomputable def liftedMatrixElement (q : ℝ) (R : BoundaryRoots) (word : List ℂ) : ℂ :=
  ∑' n : ℕ, liftedStartSlice q R word n

/-- Manuscript thm:finite-transfer, L2812–2824 and L2842–2850. The tree polynomials
give a regular quotient at every physical rate. Agreement with the absolutely convergent
lifted quotient in the oscillator chamber determines the rational function globally. -/
def RationalTransfer {N d : ℕ} (p : FinitePartition N d) (q : ℝ) (s : Fin d → ℂ) : Prop :=
  let word := blockTiltWord (blockSize p.k) s
  let unweighted := List.replicate N (0 : ℂ)
  let lift := fun R => liftedMatrixElement q R word / liftedMatrixElement q R unweighted
  ∃ P Q : RatePoly,
    (∀ R, atRates R P = ∑ τ : Configuration N, treeWeight q R τ * heightObservable τ p.k s) ∧
    (∀ R, atRates R Q = treeNormalizer N q R) ∧
    (∀ R, physicalRates q R → atRates (complexRates R) Q ≠ 0) ∧
    (∀ R, physicalRoots q R → oscillatorConvergenceDomain R →
      Summable (liftedAbsoluteSlice q R word) ∧
      Summable (liftedAbsoluteSlice q R unweighted) ∧
      liftedMatrixElement q R unweighted ≠ 0 ∧
      continuedTransferRatio (N := N) q (complexRates (rootRates q R)) p.k s = lift R) ∧
    ∀ P' Q' : RatePoly, Q' ≠ 0 →
      (∀ R, physicalRoots q R → oscillatorConvergenceDomain R →
        let r := complexRates (rootRates q R)
        atRates r Q' ≠ 0 → atRates r P' / atRates r Q' = lift R) →
      P * Q' = P' * Q

end KPZJT
