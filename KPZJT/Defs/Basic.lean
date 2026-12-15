module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-! Common conventions for the partition and the anchored height, §1, L392–444. -/

@[expose] public section

noncomputable section
namespace KPZJT

/-- `eq:intro-gap`, L408–430. Physical position is `x=L*t` on this fixed unit interval. -/
abbrev Profile := C(unitInterval, ℝ)

/-- `thm:known-stationarity`, L2292–2324. The closed subspace of profiles anchored at zero. -/
abbrev AnchoredProfile := {f : Profile // f 0 = 0}

/-- `eq:intro-kpz`, L387–406. Remove the additive height at the left boundary. -/
def anchor (f : Profile) : AnchoredProfile :=
  ⟨f - ContinuousMap.const _ (f 0), by simp⟩

/-- `eq:intro-N`, L431–444. Endpoints in physical units. Strictness enforces nonempty blocks. -/
structure Partition (L : ℝ) (d : ℕ) where
  x : Fin (d+1) → ℝ
  strictMono : StrictMono x
  left : x 0 = 0
  right : x (Fin.last d) = L

/-- `eq:intro-N`, L431–444. The duration of the block with zero-based index `i`. -/
def Partition.width {L d} (p : Partition L d) (i : Fin d) : ℝ := p.x i.succ - p.x i.castSucc

/-- `eq:intro-N`, L431–444. Unit-interval chart for a physical position (constant extension outside). -/
def unitPosition (L x : ℝ) : unitInterval :=
  ⟨max 0 (min 1 (x/L)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- `eq:intro-N`, L431–444. Endpoint in the chart of `Profile`. -/
def Partition.unitPoint {L d} (p : Partition L d) (j : Fin (d+1)) : unitInterval :=
  unitPosition L (p.x j)

/-- `eq:intro-N`, L431–444. Successive spatial height increment. -/
def Partition.increment {L d} (p : Partition L d) (f : Profile) (i : Fin d) : ℝ :=
  f (p.unitPoint i.succ) - f (p.unitPoint i.castSucc)

/-- `eq:intro-mgf`, L688–695. The one-block partition used in every denominator. -/
def oneBlock (L : ℝ) (hL : 0 < L) : Partition L 1 where
  x := ![0,L]
  strictMono := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  left := rfl
  right := rfl

end KPZJT
