module

public import KPZJT.Defs.Brownian

/-! Brownian-bridge Feynman–Kac kernels for the Liouville and JT Hamiltonians. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace KPZJT

/-- `eq:intro-H`, L527–535. The auxiliary height coordinate. -/
def jtHeight (z : ℝ × ℝ) : ℝ := (z.1 + z.2) / 2

/-- `eq:intro-HH`, L524–535, and `eq:FK-KL-kernel`, L4724–4728. The free variance-two
heat density at positive time. -/
def varianceTwoHeatDensity (t a b : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(b - a)^2 / (4 * t))

/-- `eq:intro-HH`, L524–535, and `eq:FK-KL-kernel`, L4724–4728. Conditional Brownian
expectation at endpoint `b`, times the free heat density. The bridge law is expressed
on the unit interval and has variance parameter `2t` in that chart. -/
def liouvilleKernel (t a b : ℝ) : ℝ :=
  varianceTwoHeatDensity t a b *
    ∫ bridge, Real.exp (-t * ∫ x in Set.Icc (0 : ℝ) 1,
      Real.exp (-(a + bridge (unitPosition 1 x)))) ∂(bridgeLaw t 2 (b - a))

/-- `eq:intro-H`, L527–535, and `eq:amplitude-Brownian`, L4546–4565. The auxiliary kernel
is the independent product of the killed Liouville kernel and the free heat kernel. -/
def jtKernel (t : ℝ) (start finish : ℝ × ℝ) : ℝ :=
  liouvilleKernel t start.1 finish.1 * varianceTwoHeatDensity t start.2 finish.2

/-- `eq:intro-tilt` and `eq:intro-amp-def`, L598–621. Exponential insertion with the
initial-to-terminal sign prescribed by the height increment. -/
def tiltedJtKernel (lam : ℂ) (t : ℝ) (start finish : ℝ × ℝ) : ℂ :=
  Complex.exp (lam * (jtHeight finish - jtHeight start : ℝ)) * jtKernel t start finish

end KPZJT
