module

public import KPZJT.Defs.SpectralOperator
public import KPZJT.Defs.SpectralTransfer
public import KPZJT.Defs.SpectralBarnes
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear

/-! Generalized strong resolvent and power convergence, and the two boundary edges. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal LinearPMap NNReal

namespace KPZJT

/-- eq:bulk-resolvent, L3988–4009 and thm:main-transfer, L986–997.
Solutions to the lattice resolvent equation are compared in Lebesgue L². -/
def LiftedResolventClaim (kappa a : ℝ) (R : SpectralL2 (ℝ × ℝ) → SpectralL2 (ℝ × ℝ)) : Prop :=
  ∀ f : SpectralL2 (ℝ × ℝ), ∃ g : ℝ → ℕ × ℤ → ℂ,
    (∀ᶠ eps in 𝓝[>] (0 : ℝ), latticeResolventAction eps kappa a f (g eps) ∧
      (∀ h, latticeResolventAction eps kappa a f h → h = g eps) ∧
      MemLp (cellEmbedding eps (g eps)) 2 volume) ∧
    Tendsto (fun eps => eLpNorm (fun z => cellEmbedding eps (g eps) z - (R f) z) 2 volume)
      (𝓝[>] 0) (𝓝 0)

/-- eq:bulk-tilted-convergence, L4140–4151 and thm:main-transfer, L986–997.
Strong convergence of embedded powers uniformly on compact time intervals. -/
def LiftedPowerClaim (kappa : ℝ) (S : ℝ → SpectralL2 (ℝ × ℝ) → (ℝ × ℝ → ℂ)) : Prop :=
  ∀ (f : SpectralL2 (ℝ × ℝ)) (T : ℝ), 0 ≤ T →
    (∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 T, MemLp (embeddedPower eps kappa t f) 2 volume) ∧
    ∀ delta : ℝ, 0 < delta → ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 T,
      eLpNorm (fun z => embeddedPower eps kappa t f z - S t f z) 2 volume < ENNReal.ofReal delta

/-- eq:boundary-uniform, L4359–4367. Uniform boundary estimates over finitely supported
vectors, with a sufficiently large exponential spatial weight. -/
def UniformBoundaryBound (x y : ℝ) (M : ℕ) : Prop :=
  ∃ rhoStar : ℝ, ∀ rho > rhoStar, ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ F : (ℕ × ℤ) →₀ ℂ,
      ‖homogeneousBoundary eps x y F‖ ≤ C * discreteBoundaryNorm eps rho M F

/-- eq:intro-aw-pieces, L719–727 and prop:boundary-spectral, L4438–4451 and L4469–4474.
The generalized eigenfunction recurrence and convergent pairing in the open bidisk.
The entire factors and their zero set specify the meromorphic product beyond it. -/
def SpectralPairing : Prop :=
  ∀ q : ℝ, 0 < q → q < 1 →
    AnalyticOnNhd ℂ (qPochhammer q) univ ∧
    (∀ a : ℂ, Multipliable (fun j : ℕ => 1 - a * (q : ℂ)^j) ∧
      (qPochhammer q a = 0 ↔ a ∈ qCollision q)) ∧
    ∀ z : ℂ, ‖z‖ = 1 →
      (∀ n : ℕ,
        (Real.sqrt (1 - q^(n+1)) : ℂ) * hQ q z (n+1) +
        (Real.sqrt (1 - q^n) : ℂ) * hQ q z (n-1) = (z + z⁻¹) * hQ q z n) ∧
      ∀ a b : ℂ, ‖a‖ < 1 → ‖b‖ < 1 →
        HasSum (fun n => rsC q a b n / (Real.sqrt (qFactorial q n) : ℂ) * hQ q z n)
          (awPsi q a b z)

/-- thm:main-transfer, L981–983 and L1011–1015, eq:lifted-transfer, L2763–2773 and
prop:boundary-spectral, L4438–4467. Constant extension in the free coordinate contributes
two steps. The normalized pairing is per unit free-coordinate volume at real momentum. -/
def PairingAtEdge : Prop :=
  ∀ eps x y : ℝ, 0 < eps → 0 < x → 0 < y → ∀ p : ℝ,
    let q := Real.exp (-eps)
    let z := Complex.exp ((eps : ℂ) * Complex.I * p)
    (∀ a, (∑ b ∈ liftedNeighbors a, liftedT q a b * hQ q z b.1) =
      (oscillatorScale q : ℂ) * (2 + z + z⁻¹) * hQ q z a.1) ∧
    HasSum (fun n => spectralBoundaryNormalizer eps x y * boundaryCoefficient eps x y n *
        hQ q z n) (spectralBoundaryWave eps x y p)

/-- prop:boundary-spectral, L4443–4467. Specialization of the unit-circle pairing
to the lifted eigenfunction and the normalized positive-edge boundary series. -/
theorem SpectralPairing.pairingAtEdge (pairing : SpectralPairing) : PairingAtEdge := by
  intro eps x y he hx hy p
  let q := Real.exp (-eps)
  let z := Complex.exp ((eps : ℂ) * Complex.I * p)
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos he)
  have hz : ‖z‖ = 1 := by simp [z, Complex.norm_exp]
  obtain ⟨recurrence, series⟩ := (pairing q hq hq1).2.2 z hz
  constructor
  · rintro ⟨n, χ⟩
    rw [liftedT_hQ q z n χ, recurrence n]
    ring
  · have hC : ‖((q ^ x : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hq.le _)]
      exact Real.rpow_lt_one hq.le hq1 hx
    have hD : ‖-((q ^ y : ℝ) : ℂ)‖ < 1 := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hq.le _)]
      exact Real.rpow_lt_one hq.le hq1 hy
    simpa only [spectralBoundaryWave, boundaryCoefficient_eq_rsC, mul_assoc, q, z]
      using (series _ _ hC hD).mul_left (spectralBoundaryNormalizer eps x y)

/-- eq:boundary-Mellin, L4485–4493. Twice the absolutely convergent transform of the
positive-exponent boundary equals the Gamma pair at real momentum. -/
def BoundaryMellin : Prop :=
  (∀ p r : ℝ, 0 < r → IntegrableOn (fun t =>
    Real.exp (-r * Real.cosh t) * Real.cos (2*p*t)) (Ioi 0)) ∧
  ∀ x p : ℝ, 0 < x →
    let f := fun phi => Real.exp (-x*phi) * besselImag p (2 * Real.exp (-phi/2))
    Integrable f ∧
    2 * ((∫ phi, f phi : ℝ) : ℂ) =
      Complex.Gamma ((x : ℂ) + Complex.I*p) * Complex.Gamma ((x : ℂ) - Complex.I*p)

/-- thm:main-transfer and thm:boundary-distributions, L998–1014 and L4350–4368.
The same assertion applies to either pair of boundary exponents. -/
def TransferBoundaryClaim (x y : ℝ) : Prop :=
  (∀ f ∈ smoothExpSpace, Tendsto (fun eps => homogeneousBoundary eps x y (fun a =>
    (eps : ℂ)⁻¹ * ∫ z in softEdgeCell eps a, f z)) (𝓝[>] 0) (𝓝 (continuumBoundary x f))) ∧
  (∀ f ∈ smoothExpSpace, Tendsto (fun eps => pinnedBoundary eps x y (fun a =>
    (eps : ℂ)⁻¹ * ∫ z in softEdgeCell eps a, f z)) (𝓝[>] 0) (𝓝 (continuumPinnedBoundary x f))) ∧
  (∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ n,
    boundaryCoefficient eps x y n / boundaryOmega eps x y =
      boundaryEdge eps x y n + (-1 : ℂ)^n * boundaryZeta eps x y * boundaryEdge eps y x n) ∧
  (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ eps in 𝓝[>] (0 : ℝ),
    ‖boundaryZeta eps x y / (((2 : ℝ) ^ (2 * (x-y)) * eps ^ (2 * (y-x)) : ℝ) : ℂ) - 1‖ ≤ C * eps) ∧
  (∀ M : ℕ, 2 * max (x-y) 0 < (M : ℝ) → UniformBoundaryBound x y M) ∧
  (UniformBoundaryBound x y 0 ↔ x ≤ y) ∧
  (∀ K : Set ℂ, IsCompact K →
    (∀ p ∈ K, (x : ℂ) + Complex.I * p ∉ nonpositiveIntegers ∧
      (x : ℂ) - Complex.I * p ∉ nonpositiveIntegers) →
    TendstoUniformlyOn (fun eps => spectralBoundaryWave eps x y)
      (fun p => Complex.Gamma ((x : ℂ) + Complex.I * p) *
        Complex.Gamma ((x : ℂ) - Complex.I * p)) (𝓝[>] 0) K)

/-- eq:bulk-tilted-H and thm:bulk-tilted, L4087–4103 and L4140–4151.
The Brownian kernel action represents the strongly continuous semigroup generated
by the negative of the tilted form operator. -/
def TiltedSemigroupClaim (kappa : ℝ) : Prop :=
  ∃ (S : TauCeti.Semigroups.StronglyContinuousSemigroup (SpectralL2 (ℝ × ℝ)))
    (hS : S.IsComplexLinear),
    S.complexGenerator hS = -jtTiltedHamiltonian kappa ∧
    ∀ (t : ℝ≥0) (f : SpectralL2 (ℝ × ℝ)),
      (fun z => (S t f) z) =ᵐ[volume] jtTiltedHeatAction kappa (t : ℝ) f

/-- thm:main-transfer, L985–1015. Untilted and tilted convergence, boundary distributions,
the spectral pairing and its Mellin interpretation, and both EOW half-shifts. -/
def TransferClaim : Prop :=
  (∀ (a : ℝ) (ha : 0 < a), LiftedResolventClaim 0 a (jtResolvent a ha)) ∧
  LiftedPowerClaim 0 (fun t f z => (jtSemigroup t.toNNReal f) z) ∧
  (∀ kappa : ℝ, TiltedSemigroupClaim kappa ∧ LiftedPowerClaim kappa (jtTiltedHeatAction kappa) ∧
    ∀ a : ℝ, 2 * kappa^2 < a →
      ∃ R : SpectralL2 (ℝ × ℝ) →L[ℂ] SpectralL2 (ℝ × ℝ),
      (∀ f, ∃ g : (jtTiltedHamiltonian kappa).domain, (g : SpectralL2 (ℝ × ℝ)) = R f ∧
        ∀ h : (jtTiltedHamiltonian kappa).domain,
          jtTiltedHamiltonian kappa h + (a : ℂ) • (h : SpectralL2 (ℝ × ℝ)) = f ↔ h = g) ∧
      LiftedResolventClaim kappa a R) ∧
  SpectralPairing ∧ PairingAtEdge ∧ BoundaryMellin ∧
  (∀ x y : ℝ, 0 < y → TransferBoundaryClaim x y) ∧
  (∀ x phi : ℝ, Real.exp (-(eowTension x + 1/2) * phi) = Real.exp (-x * phi)) ∧
  (∀ x : ℝ, eowTension x = x - 1/2)

end KPZJT
