import KPZJT.Proofs.SpectralBarnesGrowth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

noncomputable section

open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace KPZJT

set_option maxHeartbeats 1000000

/-- On the domain of Gamma, Euler reflection replaces a sine-weighted Gamma factor
by an entire reciprocal Gamma factor. -/
theorem gamma_mul_sin_eq_reciprocalGamma {z : ℂ} (hz : z ∉ nonpositiveIntegers) :
    Complex.Gamma z * Complex.sin ((Real.pi : ℂ)*z) =
      (Real.pi : ℂ) * reciprocalGamma (1-z) := by
  have hΓ := Complex.Gamma_ne_zero (fun n hn => hz ⟨n,hn.symm⟩)
  have h := congrArg (fun w : ℂ => w⁻¹) (Complex.Gamma_mul_Gamma_one_sub z)
  simp only [mul_inv,inv_div] at h
  unfold reciprocalGamma
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hS := (eq_div_iff hp).mp h
  calc
    Complex.Gamma z * Complex.sin ((Real.pi : ℂ)*z) =
        Complex.Gamma z * ((Complex.Gamma z)⁻¹ * (Complex.Gamma (1-z))⁻¹ * (Real.pi : ℂ)) :=
      congrArg (Complex.Gamma z * ·) hS.symm
    _ = (Real.pi : ℂ) * (Complex.Gamma (1-z))⁻¹ := by
      rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ hΓ,one_mul,mul_comm]

/-- The sine products attached to the two signs differ by the reciprocal-Gamma
zero factor, up to the scalar sine of the transition parameter. -/
theorem barnes_transition_sine_difference (δ w z : ℂ) :
    Complex.sin ((Real.pi : ℂ)*((-δ+w-z)/2)) *
      Complex.sin ((Real.pi : ℂ)*((-δ-w-z)/2)) -
    Complex.sin ((Real.pi : ℂ)*((-δ+w+z)/2)) *
      Complex.sin ((Real.pi : ℂ)*((-δ-w+z)/2)) =
    Complex.sin ((Real.pi : ℂ)*δ) * Complex.sin ((Real.pi : ℂ)*z) := by
  let P : ℂ := Real.pi
  have hProd (x : ℂ) :
      Complex.sin (P*((-δ+w+x)/2))*Complex.sin (P*((-δ-w+x)/2)) =
        (Complex.cos (P*w)-Complex.cos (P*(-δ+x)))/2 := by
    have h := Complex.cos_sub_cos (x := P*w) (y := P*(-δ+x))
    rw [show (P*w+P*(-δ+x))/2 = P*((-δ+w+x)/2) by ring,
      show (P*w-P*(-δ+x))/2 = -(P*((-δ-w+x)/2)) by ring,Complex.sin_neg] at h
    linear_combination -h/2
  change Complex.sin (P*((-δ+w-z)/2))*Complex.sin (P*((-δ-w-z)/2)) -
    Complex.sin (P*((-δ+w+z)/2))*Complex.sin (P*((-δ-w+z)/2)) =
    Complex.sin (P*δ)*Complex.sin (P*z)
  simp only [sub_eq_add_neg _ z, hProd]
  have h := Complex.cos_sub_cos (x := P*(-δ+z)) (y := P*(-δ + -z))
  rw [show (P*(-δ+z)+P*(-δ + -z))/2 = -(P*δ) by ring,
    show (P*(-δ+z)-P*(-δ + -z))/2 = P*z by ring,Complex.sin_neg] at h
  linear_combination h/2

def barnesSignedTransition (δ w z : ℂ) (a b : Bool) : ℂ :=
  (-δ+barnesSign a*w+barnesSign b*z)/2

def barnesHalfTransition (δ w z : ℂ) (b : Bool) : ℂ :=
  ∏ a : Bool, Complex.Gamma (barnesSignedTransition δ w z a b)

def barnesReflectedTransition (δ w z : ℂ) (b : Bool) : ℂ :=
  (Real.pi : ℂ)^2 * (∏ a : Bool, reciprocalGamma (1-barnesSignedTransition δ w z a b)) *
    barnesHalfTransition δ w z (!b)

theorem barnes_transition_reflection_cross (δ w z : ℂ)
    (hG : ∀ a b : Bool, barnesSignedTransition δ w z a b ∉ nonpositiveIntegers) :
    Complex.sin ((Real.pi : ℂ)*δ) * (reciprocalGamma z * reciprocalGamma (-z) *
      (∏ a : Bool, ∏ b : Bool, Complex.Gamma (barnesSignedTransition δ w z a b))) =
    (-z) / (Real.pi : ℂ) *
      (barnesReflectedTransition δ w z false - barnesReflectedTransition δ w z true) := by
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let T := ∏ a : Bool, ∏ b : Bool, Complex.Gamma (barnesSignedTransition δ w z a b)
  have hFact (b : Bool) : barnesHalfTransition δ w z b * barnesHalfTransition δ w z (!b) = T := by
    cases b <;> simp only [barnesHalfTransition,T,Fintype.prod_bool, Bool.not_false,Bool.not_true] <;> ac_rfl
  have hr (b : Bool) :
      barnesReflectedTransition δ w z b =
      T * ∏ a : Bool, Complex.sin ((Real.pi : ℂ)*barnesSignedTransition δ w z a b) := by
    unfold barnesReflectedTransition
    rw [← hFact b]
    have hP := fun a => gamma_mul_sin_eq_reciprocalGamma (hG a b)
    simp only [barnesHalfTransition, Fintype.prod_bool]
    rw [show (Real.pi : ℂ)^2 * (reciprocalGamma (1-barnesSignedTransition δ w z true b) *
          reciprocalGamma (1-barnesSignedTransition δ w z false b)) =
        ((Real.pi : ℂ)*reciprocalGamma (1-barnesSignedTransition δ w z false b)) *
          ((Real.pi : ℂ)*reciprocalGamma (1-barnesSignedTransition δ w z true b)) by ring,
      ← hP false,← hP true]
    ring
  change Complex.sin ((Real.pi : ℂ)*δ) * (reciprocalGamma z * reciprocalGamma (-z) * T) = _
  rw [reciprocalGamma_pair_formula,hr false,hr true,← mul_sub]
  have hS :
      (∏ a : Bool, Complex.sin ((Real.pi : ℂ)*barnesSignedTransition δ w z a false)) -
        (∏ a : Bool, Complex.sin ((Real.pi : ℂ)*barnesSignedTransition δ w z a true)) =
      Complex.sin ((Real.pi : ℂ)*δ)*Complex.sin ((Real.pi : ℂ)*z) := by
    simpa only [Fintype.prod_bool,barnesSignedTransition,barnesSign, Bool.false_eq_true, ite_false, ite_true,
      neg_one_mul,one_mul,← sub_eq_add_neg] using
      barnes_transition_sine_difference δ w z
  rw [hS]
  field_simp [hp]
  <;> ring

theorem barnes_transition_reflection_split (δ w z : ℂ)
    (hδ : Complex.sin ((Real.pi : ℂ)*δ) ≠ 0)
    (hG : ∀ a b : Bool, barnesSignedTransition δ w z a b ∉ nonpositiveIntegers) :
    reciprocalGamma z * reciprocalGamma (-z) *
      (∏ a : Bool, ∏ b : Bool, Complex.Gamma (barnesSignedTransition δ w z a b)) =
    (-z) / ((Real.pi : ℂ) * Complex.sin ((Real.pi : ℂ)*δ)) *
      (barnesReflectedTransition δ w z false - barnesReflectedTransition δ w z true) := by
  have he := barnes_transition_reflection_cross δ w z hG
  apply mul_left_cancel₀ hδ
  rw [he,div_mul_eq_div_div]
  field_simp
  

end KPZJT

