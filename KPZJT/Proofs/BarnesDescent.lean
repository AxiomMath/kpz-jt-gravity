import KPZJT.Defs.SpectralBarnes
import Mathlib.MeasureTheory.Integral.Bochner.Basic
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace KPZJT

variable {d : ℕ}

def barnesGaussianFactor (tau : Fin (d+1) → ℝ) (q : BarnesParams (d+1))
    (i : Fin (d+1)) (z : ℂ) : ℂ :=
  Complex.exp (((tau i / 4 : ℝ) : ℂ) * ((q.2.2 i)^2 + z^2)) *
    reciprocalGamma z * reciprocalGamma (-z)

def barnesTransitionKernel (q : BarnesParams (d+1)) (i : Fin d) (w z : ℂ) : ℂ :=
  ∏ a : Bool, ∏ b : Bool, Complex.Gamma ((-barnesDelta q i + barnesSign a*w + barnesSign b*z)/2)

def barnesLeftBoundary (q : BarnesParams (d+1)) (w : ℂ) : ℂ :=
  ∏ a : Bool, Complex.Gamma (q.1 + (q.2.2 0 + barnesSign a*w)/2)

def barnesRightBoundary (q : BarnesParams (d+1)) (w : ℂ) : ℂ :=
  ∏ a : Bool, Complex.Gamma (q.2.1 - (q.2.2 (Fin.last d) + barnesSign a*w)/2)

structure BarnesDescent (tau : Fin (d+1) → ℝ) (q : BarnesParams (d+1))
    (G : Fin (d+1) → ℂ → ℂ) (value : ℂ) : Prop where
  last : ∀ z, G (Fin.last d) z =
    barnesGaussianFactor tau q (Fin.last d) z * barnesRightBoundary q z
  step : ∀ (i : Fin d) (w : ℂ), w ∉ barnesAvoidance q i.castSucc →
    ∀ (γ : ℝ → ℂ) (l r : Set ℂ), IsBromwichSeparator γ l r →
    barnesEffectiveLeft q i.succ w ⊆ l → barnesEffectiveRight q i.succ w ⊆ r →
    Disjoint (Set.range γ) (barnesCollision q i.succ) →
    G i.castSucc w = barnesGaussianFactor tau q i.castSucc w *
      ∫ t : ℝ, deriv γ t • (barnesTransitionKernel q i w (γ t) * G i.succ (γ t))
  first : ∀ (γ : ℝ → ℂ) (l r : Set ℂ), IsBromwichSeparator γ l r →
    barnesEffectiveLeft q 0 0 ⊆ l → barnesEffectiveRight q 0 0 ⊆ r →
    Disjoint (Set.range γ) (barnesCollision q 0) →
    (∫ t : ℝ, deriv γ t • (barnesLeftBoundary q (γ t) * G 0 (γ t))) = value

end KPZJT
