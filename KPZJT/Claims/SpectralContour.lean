module

public import KPZJT.Defs.Brownian
public import KPZJT.Defs.SpectralContinuation

/-! The continuum Barnes formula and removal of its parameter singularities. -/

@[expose] public section

noncomputable section

namespace KPZJT

/-- `thm:main-contour`, L840–854. Existence and agreement are stated for the actual
pullback integrals. The entire continuation is unique as a function of all parameters. -/
def BarnesContourClaim : Prop :=
  ∀ (L : ℝ) (hL : 0 < L) (d : ℕ) (p : Partition L (d + 1)),
  (∀ q ∈ barnesDomain d, ∃ C, BarnesAdmissible p.width q C) ∧
  (∃ J : BarnesParams (d + 1) → ℂ, DifferentiableOn ℂ J (barnesDomain d) ∧
    ∀ q ∈ barnesDomain d,
      J q = Complex.Gamma (q.1 + q.2.1) * brownianNumerator p q.1 q.2.1 q.2.2 ∧
      ∀ C, BarnesAdmissible p.width q C → barnesContourValue p.width q C = J q) ∧
  (∃! F, IsBarnesContinuation p F) ∧
  IsBarnesContinuation p (fun q => barnesRegularized p q.1 q.2.1 q.2.2) ∧
  (∀ u v lam, barnesRegularized p u v lam = brownianNumerator p u v lam) ∧
  (∀ (u v : ℝ) (lam : Fin (d + 1) → ℂ),
    barnesRegularized (oneBlock L hL) u v 0 ≠ 0 ∧
    barnesRegularized p u v lam / barnesRegularized (oneBlock L hL) u v 0 =
    stationaryTransform p u v lam)

/-- `thm:main-contour`, L840–854. Extract the continuation and denominator guarantees
for any partition, including the single block. -/
theorem BarnesContourClaim.resolve (contours : BarnesContourClaim) {L d}
    (hL : 0 < L) (p : Partition L (d + 1)) : ResolvedBarnes hL p := by
  obtain ⟨existsC, _, uniqueB, realizedB, _, ratio⟩ := contours L hL d p
  exact ⟨existsC, uniqueB, realizedB, fun u v => (ratio u v 0).1⟩

end KPZJT
