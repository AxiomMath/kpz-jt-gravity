import KPZJT.Claims.GeometryCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace KPZJT.Geometry

private theorem contDiff_three_derivatives {φ : ℝ → ℝ} (hφ : ContDiff ℝ 3 φ) :
    ContDiff ℝ 2 (deriv φ) ∧ ContDiff ℝ 1 (deriv (deriv φ)) := by
  have hφ' := hφ
  change ContDiff ℝ (2+1) φ at hφ'
  have hd := (contDiff_succ_iff_deriv.mp hφ').2.2
  have hd' := hd
  change ContDiff ℝ (1+1) (deriv φ) at hd'
  exact ⟨hd, (contDiff_succ_iff_deriv.mp hd').2.2⟩

set_option maxHeartbeats 1000000 in
theorem schwarzian_tan_chain {φ : ℝ → ℝ} (hφ : ContDiff ℝ 3 φ)
    (hPos : ∀ t, 0 < deriv φ t) (x : ℝ) (hCos : Real.cos (Real.pi * φ x) ≠ 0) :
    schwarzianDerivative (fun y => Real.tan (Real.pi * φ y)) x =
      schwarzianDerivative φ x + 2*Real.pi^2*(deriv φ x)^2 := by
  let T := fun y => Real.tan (Real.pi * φ y)
  let A := deriv φ
  let B := deriv A
  let C := deriv B
  let D := fun y => 1 + T y^2
  let P := fun y => Real.pi * A y * D y
  let Q := fun y => Real.pi * B y * D y + 2*Real.pi^2*(A y)^2 * T y * D y
  let R := fun y => Real.pi * C y * D y + 6*Real.pi^2*(A y)*(B y)*T y*D y +
    2*Real.pi^3*(A y)^3*D y*(1 + 3*T y^2)
  have hA : Differentiable ℝ A := (contDiff_three_derivatives hφ).1.differentiable (by norm_num)
  have hB : Differentiable ℝ B := (contDiff_three_derivatives hφ).2.differentiable (by norm_num)
  have hNear (y : ℝ) (hy : Real.cos (Real.pi * φ y) ≠ 0) :
      ∀ᶠ z in 𝓝 y, Real.cos (Real.pi * φ z) ≠ 0 := by
    have hCont : Continuous (fun t => Real.cos (Real.pi*φ t)) :=
      Real.continuous_cos.comp (hφ.continuous.const_mul Real.pi)
    exact hCont.continuousAt.eventually_ne hy
  have hT (y : ℝ) (hy : Real.cos (Real.pi * φ y) ≠ 0) : HasDerivAt T (P y) y := by
    have hCore := (Real.hasDerivAt_tan hy).comp y
      (((hφ.differentiable (by norm_num)) y).hasDerivAt.const_mul Real.pi)
    convert hCore using 1
    · rfl
    · change Real.pi * A y * (1 + T y^2) =
        (1 / Real.cos (Real.pi * φ y)^2) * (Real.pi * A y)
      rw [one_div, ← Real.inv_one_add_tan_sq hy, inv_inv]
      exact mul_comm _ _
  have hD (y : ℝ) (hy : Real.cos (Real.pi * φ y) ≠ 0) :
      HasDerivAt D (2*T y*P y) y := by
    convert ((hT y hy).pow 2).const_add 1 using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have hP (y : ℝ) (hy : Real.cos (Real.pi * φ y) ≠ 0) : HasDerivAt P (Q y) y := by
    convert ((hA y).hasDerivAt.const_mul Real.pi).mul (hD y hy) using 1
    dsimp only [P, Q, B, A]
    ring
  have hT₂ (y : ℝ) (hy : Real.cos (Real.pi * φ y) ≠ 0) : HasDerivAt (deriv T) (Q y) y := by
    apply (hP y hy).congr_of_eventuallyEq
    exact (hNear y hy).mono (fun z hz => (hT z hz).deriv)
  have hQ (y : ℝ) (hy : Real.cos (Real.pi * φ y) ≠ 0) : HasDerivAt Q (R y) y := by
    have h₁ := ((hB y).hasDerivAt.const_mul Real.pi).mul (hD y hy)
    have h₂ := (((((hA y).hasDerivAt.pow 2).const_mul (2*Real.pi^2)).mul
      (hT y hy)).mul (hD y hy))
    convert h₁.add h₂ using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply, Pi.mul_apply, P, R, C, B, A, D]
    ring
  have hT₃ : HasDerivAt (deriv (deriv T)) (R x) x := by
    apply (hQ x hCos).congr_of_eventuallyEq
    exact (hNear x hCos).mono (fun z hz => (hT₂ z hz).deriv)
  have hd : D x ≠ 0 := by dsimp only [D]; positivity
  have ha : A x ≠ 0 := (hPos x).ne'
  change schwarzianDerivative T x = _
  rw [schwarzianDerivative, hT₃.deriv, (hT₂ x hCos).deriv, (hT x hCos).deriv]
  change R x / P x - (3/2)*(Q x / P x)^2 =
    C x / A x - (3/2)*(B x / A x)^2 + 2*Real.pi^2*(A x)^2
  dsimp only [P, Q, R]
  field_simp [Real.pi_ne_zero, ha, hd]
  ring

theorem smoothSchwarzianSign (L variance : ℝ) : SmoothSchwarzianSign L variance := by
  intro φ hφ hPeriod hPos
  refine ⟨schwarzian_tan_chain hφ hPos, ?_⟩
  let A := deriv φ
  let B := deriv A
  let C := deriv B
  let G := fun x => B x / A x
  let F := fun x => Real.log (A x)
  have hA := (contDiff_three_derivatives hφ).1
  have hB := (contDiff_three_derivatives hφ).2
  have hAd : Differentiable ℝ A := hA.differentiable (by norm_num)
  have hBd : Differentiable ℝ B := hB.differentiable (by norm_num)
  have hAc : Continuous A := hA.continuous
  have hBc : Continuous B := hB.continuous
  have hCc : Continuous C := (contDiff_one_iff_deriv.mp hB).2
  have hGc : Continuous G := hBc.div hAc (fun x => (hPos x).ne')
  have hFd (x : ℝ) : deriv F x = G x := ((hAd x).hasDerivAt.log (hPos x).ne').deriv
  have hGd (x : ℝ) :
      HasDerivAt G (C x / A x - (G x)^2) x := by
    convert (hBd x).hasDerivAt.div (hAd x).hasDerivAt (hPos x).ne' using 1
    change C x / A x - (B x / A x)^2 =
      (C x * A x - (B x) * B x) / (A x)^2
    field_simp [(hPos x).ne']
  have hAp (x : ℝ) : A (x+L) = A x := by
    rw [show A (x+L) = deriv (fun x => φ (x+L)) x from
      (deriv_comp_add_const φ L x).symm, funext hPeriod, deriv_add_const]
  have hBp (x : ℝ) : B (x+L) = B x := by
    rw [show B (x+L) = deriv (fun x => A (x+L)) x from
      (deriv_comp_add_const A L x).symm, funext hAp]
  have hGPeriod : G L = G 0 := by
    have ha : A L = A 0 := by simpa only [zero_add] using hAp 0
    have hb : B L = B 0 := by simpa only [zero_add] using hBp 0
    simp [G, ha, hb]
  have hGderivc : Continuous (deriv G) := by
    rw [show deriv G = (fun x => C x / A x - (G x)^2) from
      funext fun x => (hGd x).deriv]
    exact (hCc.div hAc (fun x => (hPos x).ne')).sub (hGc.pow 2)
  have hGInt : (∫ x in (0 : ℝ)..L, deriv G x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (hGd x).deriv ▸ hGd x) (hGderivc.intervalIntegrable _ _), hGPeriod, sub_self]
  have hSch (x : ℝ) :
      schwarzianDerivative φ x = deriv G x - (G x)^2/2 := by
    rw [(hGd x).deriv]
    change C x / A x - (3/2) * (G x)^2 = _
    ring
  have hTherm : IntervalIntegrable (fun x => 2*Real.pi^2*(A x)^2) volume 0 L :=
    ((hAc.pow 2).intervalIntegrable _ _).const_mul _
  have hSquare : IntervalIntegrable (fun x => (G x)^2) volume 0 L :=
    (hGc.pow 2).intervalIntegrable _ _
  have he : (∫ x in (0 : ℝ)..L, schwarzianDerivative φ x + 2*Real.pi^2*(A x)^2) =
      -(∫ x in (0 : ℝ)..L, (G x)^2)/2 +
        2*Real.pi^2*(∫ x in (0 : ℝ)..L, (A x)^2) := by
    simp_rw [hSch]
    rw [intervalIntegral.integral_add ((hGderivc.intervalIntegrable _ _).sub (hSquare.div_const _)) hTherm,
      intervalIntegral.integral_sub (hGderivc.intervalIntegrable _ _) (hSquare.div_const _),
      intervalIntegral.integral_div, intervalIntegral.integral_const_mul, hGInt]
    ring
  change (1/variance) * (∫ x in (0 : ℝ)..L, schwarzianDerivative φ x + 2*Real.pi^2*(A x)^2) =
    -(1/(2*variance)) * (∫ x in (0 : ℝ)..L, (deriv F x)^2) +
      thermalCoefficient variance * (∫ x in (0 : ℝ)..L, (A x)^2)
  simp_rw [he, hFd, thermalCoefficient, div_eq_mul_inv, mul_inv_rev]
  ring

end KPZJT.Geometry
