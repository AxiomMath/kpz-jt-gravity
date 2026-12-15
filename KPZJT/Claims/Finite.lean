module

public import KPZJT.Defs.FiniteContour

@[expose] public section

open scoped BigOperators Topology
open Filter MeasureTheory Set
namespace KPZJT

/-- Manuscript thm:finite-transfer, L2812–2824 and L2842–2850. The unique stationary
transform is the rational continuation of the convergent lifted quotient, including at q = 0. -/
def FiniteTransferClaim : Prop :=
  ∀ {N d : ℕ} (_ : 0 < N) (p : FinitePartition N d) (q : ℝ) (R : BoundaryRoots),
  physicalRoots q R → ∀ s : Fin d → ℂ,
  let rates := rootRates q R
  ASEPStationaryLaw q rates (asepMass (N := N) q rates) ∧
  (∀ μ : Configuration N → ℝ, ASEPStationaryLaw q rates μ → μ = asepMass q rates) ∧
  0 < (treeNormalizer N q (complexRates rates)).re ∧
  RationalTransfer p q s ∧
  stationaryHeightTransform (N := N) q rates p.k s =
    continuedTransferRatio (N := N) q (complexRates rates) p.k s

/-- Manuscript prop:aw-well-defined, L3747–3774. A contour value is well defined
when the family exists and all admissible families have the stated absolute integral. -/
def AWCommonValue {d : ℕ} (q : ℝ) (R : BoundaryRoots)
    (m : Fin (d + 1) → ℕ) (t : Fin (d + 1) → ℂ) (J : ℂ) : Prop :=
  (∃ C, AWAdmissible q R t C) ∧
  ∀ C, AWAdmissible q R t C →
    IntegrableOn (awPulledBack q R m t C) {θ | inUnitCube θ} ∧
      awIntegral q R m t C = J

/-- Manuscript thm:main-qcontour, L753–776. The same nonzero one-block
normalization is used for all admissible contours. -/
def MainQContourClaim : Prop :=
  ∀ {N d : ℕ} (_ : 0 < N) (p : FinitePartition N (d + 1)) (q : ℝ)
    (R : BoundaryRoots) (t : Fin (d + 1) → ℂ),
  physicalRoots q R → awRegularRoots q R → awRegularTilts q R t →
  ∃ J J₁ : ℂ,
    AWCommonValue q R (blockSize p.k) t J ∧
    AWCommonValue (d := 0) q R (fun _ => N) (fun _ => 1) J₁ ∧
    J₁ ≠ 0 ∧
    stationaryOccupationTransform (N := N) q (rootRates q R) p.k t = J / J₁ ∧
    J = (1 - (q : ℂ)) ^ N * uswMatrixElement N q R (blockSize p.k) t

/-- Manuscript cor:usw-resonant, L3364–3385. The rationally gauged
matrix quotient survives when only `ABCD` avoids the collision set. -/
def USWResonantClaim : Prop :=
  ∀ {N d : ℕ} (_ : 0 < N) (p : FinitePartition N d) (q : ℝ)
    (R : BoundaryRoots) (t : Fin d → ℂ),
  physicalRoots q R → (R.A : ℂ) * R.B * R.C * R.D ∉ qCollision q →
  let denom := uswMatrixElement (d := 1) N q R (fun _ => N) (fun _ => 1)
  denom ≠ 0 ∧ stationaryOccupationTransform (N := N) q (rootRates q R) p.k t =
    uswMatrixElement N q R (blockSize p.k) t / denom

/-- Manuscript thm:main-qcontour, L789–792, and thm:assembly, L5861–5867. -/
def AWHeightGradingClaim : Prop :=
  ∀ {N d : ℕ} (_ : 0 < N) (p : FinitePartition N d) (q : ℝ)
    (R : BoundaryRoots) (t : Fin d → ℂ),
  physicalRoots q R → (∀ i, t i ≠ 0) →
    stationaryHeightGenerating (N := N) q (rootRates q R) p.k t =
      (∏ i, t i ^ (-(blockSize p.k i : ℤ))) *
        stationaryOccupationTransform (N := N) q (rootRates q R) p.k t

/-- Manuscript thm:main-qcontour discussion, L792–803.
Regular parameters, with their integrals at the specified blocks, approximate every
physical root tuple and every fugacity tuple. -/
def AWApproximates {N d : ℕ} (p : FinitePartition N (d + 1)) (q : ℝ)
    (R : BoundaryRoots) (t : Fin (d + 1) → ℂ)
    (Rseq : ℕ → BoundaryRoots) (tseq : ℕ → Fin (d + 1) → ℂ) (J K : ℕ → ℂ) : Prop :=
  (∀ j, physicalRoots q (Rseq j) ∧ awRegularRoots q (Rseq j) ∧
    awRegularTilts q (Rseq j) (tseq j) ∧
    AWCommonValue q (Rseq j) (blockSize p.k) (tseq j) (J j) ∧
    AWCommonValue (d := 0) q (Rseq j) (fun _ => N) (fun _ => 1) (K j)) ∧
  Tendsto (fun n => (Rseq n).A) atTop (𝓝 R.A) ∧
  Tendsto (fun n => (Rseq n).B) atTop (𝓝 R.B) ∧
  Tendsto (fun n => (Rseq n).C) atTop (𝓝 R.C) ∧
  Tendsto (fun n => (Rseq n).D) atTop (𝓝 R.D) ∧
  Tendsto tseq atTop (𝓝 t)

/-- Manuscript thm:main-qcontour discussion, L792–803. Regular parameters are dense
and the contour quotient tends to the same stationary polynomial along every approximation. -/
def AWRemovableRatioClaim : Prop :=
  ∀ {N d : ℕ} (_ : 0 < N) (p : FinitePartition N (d + 1)) (q : ℝ)
    (R : BoundaryRoots) (t : Fin (d + 1) → ℂ), physicalRoots q R →
  (∃ Rseq tseq J K, AWApproximates p q R t Rseq tseq J K) ∧
  ∀ Rseq tseq J K, AWApproximates p q R t Rseq tseq J K →
    Tendsto (fun n => J n / K n) atTop
      (𝓝 (stationaryOccupationTransform (N := N) q (rootRates q R) p.k t))

end KPZJT
