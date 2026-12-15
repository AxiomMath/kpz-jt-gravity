module

public import KPZJT.Defs.SpectralBarnes
public import KPZJT.Defs.Basic

/-! The canonical entire representative of the regularized Barnes integral. -/

@[expose] public section

noncomputable section

namespace KPZJT

/-- `thm:main-contour`, L840–854; `thm:contour-complete`, L4782–4800. Entire
continuations must agree with every normalized integral on an admissible Barnes family. -/
def IsBarnesContinuation {L : ℝ} {d : ℕ} (p : Partition L (d + 1))
    (F : BarnesParams (d + 1) → ℂ) : Prop :=
  Differentiable ℂ F ∧ ∀ q ∈ barnesDomain d, ∀ C, BarnesAdmissible p.width q C →
    F q = barnesContourValue p.width q C / Complex.Gamma (q.1 + q.2.1)

/-- `thm:contour-complete`, L4782–4800. Choose the continuation from the actual
contour integrals. The Barnes theorem asserts admissible families exist, the extension is
unique, and its value agrees with the Brownian formula on all complex parameters. -/
def barnesRegularized {L : ℝ} {d : ℕ} (p : Partition L (d + 1)) (u v : ℂ)
    (lam : Fin (d + 1) → ℂ) : ℂ :=
  Classical.epsilon (IsBarnesContinuation p) (u,v,lam)

/-- `thm:main-contour`, L840–854 and `eq:intro-dictionary-limit`, L925–932.
Admissible contours exist throughout the Barnes domain. The selected function realizes
the unique entire continuation, and the one-block real normalization is nonzero. -/
def ResolvedBarnes {L d} (hL : 0 < L) (p : Partition L (d + 1)) : Prop :=
  (∀ q ∈ barnesDomain d, ∃ C, BarnesAdmissible p.width q C) ∧
  (∃! F, IsBarnesContinuation p F) ∧
  IsBarnesContinuation p (fun z => barnesRegularized p z.1 z.2.1 z.2.2) ∧
  (∀ u v : ℝ, barnesRegularized (oneBlock L hL) u v 0 ≠ 0)

end KPZJT
