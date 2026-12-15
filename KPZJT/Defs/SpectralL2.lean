module

public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

open MeasureTheory

namespace KPZJT

/-- `eq:intro-HH` and `eq:continuum-form`, L524–531 and L3962–3967. Lebesgue complex `L²`. -/
abbrev SpectralL2 (E : Type*) [MeasureSpace E] : Type _ := Lp ℂ 2 (volume : Measure E)

end KPZJT
