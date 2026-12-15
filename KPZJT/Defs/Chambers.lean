module

public import KPZJT.Defs.SpectralBarnes

@[expose] public section

namespace KPZJT

/-- `S-w-prop:chamber`, L11274–11304. S10's real unit-circle chamber includes the two
negative-root restrictions and strict positivity of the unshifted boundary exponents. -/
def s10Chamber {d : ℕ} (u v : ℝ) (lam : Fin (d+1) → ℝ) : Prop :=
  0 < u ∧ 0 < v ∧ -2 < lam 0 ∧ lam (Fin.last d) < 2 ∧ realBarnesChamber u v lam

/-- `S-w-eq:maincontour`, L11229–11244. S10's complex fixed-axis Barnes chamber. -/
def s10ComplexChamber (d : ℕ) : Set (BarnesParams (d+1)) := {p | verticalChamber p}

end KPZJT
