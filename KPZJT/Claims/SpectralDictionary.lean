module

public import KPZJT.Defs.Brownian
public import KPZJT.Defs.SpectralDictionary
public import KPZJT.Claims.Finite

/-! The exact four-part finite-to-continuum contour dictionary. -/

@[expose] public section

noncomputable section

open Set Filter
open scoped BigOperators Topology

namespace KPZJT

/-- thm:main-dictionary (ii), L889–902 and L4936–4978. The lifted pole data, including
reciprocal strings and the periodized transition lattice at every real tilt. -/
def DictionaryPoleClaim {d : ℕ} (eps u v r s : ℝ) (lam : Fin (d + 1) → ℝ) : Prop :=
  let q := dictionaryQ eps
  let R := dictionaryRoots eps u v r s
  let t := fun i => dictionaryExp eps (lam i)
  let p : BarnesParams (d + 1) := (u, v, fun i => (lam i : ℂ))
  dictionaryLiftedSides eps R t ∧
  ((R.C : ℂ) / t 0 = dictionaryExp eps (-2 * p.1 - p.2.2 0) ∧
    dictionaryStringCorrespondence eps (-2 * p.1 - p.2.2 0)) ∧
  (∀ i, (R.A : ℂ) * t i = dictionaryExp eps (p.2.2 i - 2 * p.2.1) ∧
    dictionaryStringCorrespondence eps (p.2.2 i - 2 * p.2.1)) ∧
  (∀ (i : Fin d) (w : ℂ),
    t i.castSucc * dictionaryExp eps w / t i.succ = dictionaryExp eps (barnesDelta p i + w) ∧
    t i.castSucc / (t i.succ * dictionaryExp eps w) = dictionaryExp eps (barnesDelta p i - w) ∧
    dictionaryStringCorrespondence eps (barnesDelta p i + w) ∧
    dictionaryStringCorrespondence eps (barnesDelta p i - w)) ∧
  (∀ i : Fin d, dictionaryExp eps ⁻¹' awAvoidance q t i.castSucc =
    imaginaryPeriodize (2 * Real.pi / eps) (transitionLattice p i)) ∧
  ((R.D : ℂ) / t 0 = -dictionaryExp eps ((-2 * r - lam 0 : ℝ) : ℂ) ∧
    dictionaryNegativeStringCorrespondence eps (-2 * r - lam 0)) ∧
  (∀ i, (R.B : ℂ) * t i = -dictionaryExp eps ((lam i - 2 * s : ℝ) : ℂ) ∧
    dictionaryNegativeStringCorrespondence eps (lam i - 2 * s))

/-- eq:intro-integrand-limit, L903–919 and L10480–10506. Local uniformity includes
removable singularities. Analytic representatives on a neighborhood of the compact set
encode filling such singularities by continuation from the regular points. -/
def DictionaryIntegrandClaim {L : ℝ} {d : ℕ} (x : Partition L (d + 1)) (u v r s : ℝ) : Prop :=
  ∀ (lam : Fin (d + 1) → ℂ) (m : ℝ → Fin (d + 1) → ℕ),
  ((u : ℂ) + v + r + s) ∉ nonpositiveIntegers →
  (∀ i, Tendsto (fun eps : ℝ => eps ^ 2 * (m eps i : ℝ)) (𝓝[>] 0) (𝓝 (4 * x.width i))) →
  let p : BarnesParams (d + 1) := (u, v, lam)
  ∀ (K U : Set (Fin (d + 1) → ℂ)) (Xi : (Fin (d + 1) → ℂ) → ℂ),
    IsCompact K → IsOpen U → K ⊆ U → AnalyticOnNhd ℂ Xi U →
    EqOn Xi (barnesIntegrand x.width p) (U ∩ {w | avoidsBarnesGammaPoles p w}) →
    ∃ V : Set (Fin (d + 1) → ℂ), IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
    ∃ F : ℝ → (Fin (d + 1) → ℂ) → ℂ,
      (∀ᶠ eps in 𝓝[>] (0 : ℝ), AnalyticOnNhd ℂ (F eps) V ∧
        EqOn (F eps) (dictionaryCenteredIntegrand eps u v r s (m eps) lam)
          (V ∩ {w | dictionaryFiniteSafe eps u v r s lam w})) ∧
      TendstoUniformlyOn F (dictionaryContinuumDensity p Xi) (𝓝[>] 0) K

/-- eq:intro-dictionary-limit, L920–932. The continuum denominator is nonzero and
every sufficiently large mesh has exact contour values with a nonzero denominator. -/
def DictionaryRatioClaim {L : ℝ} {d : ℕ} (hL : 0 < L) (x : Partition L (d + 1))
    (u v r s : ℝ) : Prop :=
  ASEPLimitRegime L u v r s → ∀ (lam : Fin (d + 1) → ℝ), dictionaryRegular u v r s lam →
  barnesRegularized (oneBlock L hL) u v 0 ≠ 0 ∧
  ∃ J Jden : ℕ → ℂ,
    (∀ᶠ N in atTop,
      AWCommonValue (qN L N) (scaledRoots L N u v r s) (blockSize (meshIndex x N))
        (fun i => dictionaryExp (epsilonN L N) (lam i)) (J N) ∧
      AWCommonValue (d := 0) (qN L N) (scaledRoots L N u v r s) (fun _ => N) (fun _ => 1) (Jden N) ∧
      Jden N ≠ 0) ∧
    Tendsto (fun N => dictionaryCenteredRatio (epsilonN L N) (blockSize (meshIndex x N))
      lam (J N) (Jden N)) atTop
      (𝓝 (barnesRegularized x u v (fun i => (lam i : ℂ)) / barnesRegularized (oneBlock L hL) u v 0)) ∧
    barnesRegularized x u v (fun i => (lam i : ℂ)) / barnesRegularized (oneBlock L hL) u v 0 =
      stationaryTransform x u v (fun i => (lam i : ℂ))

/-- thm:main-dictionary, L875–934. General Jordan lifts and Barnes collisions precede
the parameter-specific exclusions, strings, integrands and resolved ratio. -/
def DictionaryClaim : Prop :=
  (∀ eps : ℝ, 0 < eps → JordanSides eps) ∧ BarnesPinchData ∧
  ∀ (L : ℝ) (hL : 0 < L) (d : ℕ) (x : Partition L (d + 1)),
  ResolvedBarnes hL x ∧ ResolvedBarnes hL (oneBlock L hL) ∧
  ∀ u v r s : ℝ, 0 < r → 0 < s →
  (∀ (lam : Fin (d + 1) → ℝ),
    ((∃ eps : ℝ, 0 < eps ∧ dictionaryFiniteRegular eps u v r s lam) ↔
      dictionaryRegular u v r s lam) ∧
    ((∀ eps : ℝ, 0 < eps → dictionaryFiniteRegular eps u v r s lam) ↔
      dictionaryRegular u v r s lam)) ∧
  (∀ (lam : Fin (d + 1) → ℝ) (eps : ℝ), 0 < eps → DictionaryPoleClaim eps u v r s lam) ∧
  (∀ K : Set ℂ, IsCompact K → ∀ᶠ eps in 𝓝[>] (0 : ℝ), Disjoint K (dictionaryNegativeLines eps)) ∧
  DictionaryIntegrandClaim x u v r s ∧ DictionaryRatioClaim hL x u v r s

end KPZJT
