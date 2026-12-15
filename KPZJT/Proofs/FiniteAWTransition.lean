import KPZJT.Proofs.FiniteAWCircleValue

open Set
open scoped BigOperators

namespace KPZJT

noncomputable def awTransitionDensity (q : ℝ) (A B s t x y : ℂ) : ℂ :=
  awMomentNormalization q (A*t) (B*t) (s*x/t) (s/(t*x)) *
    awMomentWeight (qPochhammer q) ![A*t,B*t,s*x/t,s/(t*x)] (fun _ => 1) y

theorem awTransitionDensity_mul_rightPsi (q : ℝ) (A B s t x y : ℂ)
    (ht : t ≠ 0) (hx : x ≠ 0)
    (hpair : qPochhammer q (A*s*(B*s)) ≠ 0)
    (hAx : qPochhammer q (A*s*x) ≠ 0) (hAx' : qPochhammer q (A*s/x) ≠ 0)
    (hBx : qPochhammer q (B*s*x) ≠ 0) (hBx' : qPochhammer q (B*s/x) ≠ 0) :
    awTransitionDensity q A B s t x y * awPsi q (A*s) (B*s) x =
      awVertex q (s/t) x y * awPsi q (A*t) (B*t) y * awRho q y := by
  let p := qPochhammer q
  let a := A*t
  let b := B*t
  let c := s*x/t
  let d := s/(t*x)
  let κ := s/t
  let pair := p (A*s*(B*s))
  let cross := p (A*s*x) * p (A*s/x) * p (B*s*x) * p (B*s/x)
  have hcross : cross ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hAx hAx') hBx) hBx'
  have hc : c = κ*x := by dsimp [c,κ]; ring
  have hd : d = κ/x := by dsimp [d,κ]; rw [div_div]
  have hCD : c*d = κ^2 := by dsimp [c,d,κ]; field_simp
  have hAC : a*c = A*s*x := by dsimp [a,c]; field_simp
  have hAD : a*d = A*s/x := by dsimp [a,d]; field_simp
  have hBC : b*c = B*s*x := by dsimp [b,c]; field_simp
  have hBD : b*d = B*s/x := by dsimp [b,d]; field_simp
  have hX : a*b*c*d = A*s*(B*s) := by dsimp [a,b,c,d]; field_simp
  let πI := 4 * (Real.pi : ℂ) * Complex.I
  let leftDen := p (a*y) * p (a/y) * p (b*y) * p (b/y)
  let rightDen := p (κ*x*y) * p (κ*x/y) * p (κ/x*y) * p (κ/x/y)
  let num := p (y^2) * p ((y^2)⁻¹)
  change awMomentNormalization q a b c d * awMomentWeight p ![a,b,c,d] (fun _ => 1) y *
    awPsi q (A*s) (B*s) x = _
  rw [awMomentNormalization, awMomentWeight, Fin.prod_univ_four, hAC, hAD, hBC, hBD, hCD, hX]
  have h₀ : (![a,b,c,d] : Fin 4 → ℂ) 0 = a := rfl
  have h₁ : (![a,b,c,d] : Fin 4 → ℂ) 1 = b := rfl
  have h₂ : (![a,b,c,d] : Fin 4 → ℂ) 2 = c := rfl
  have h₃ : (![a,b,c,d] : Fin 4 → ℂ) 3 = d := rfl
  rw [h₀,h₁,h₂,h₃]
  simp only [hc,hd,one_mul]
  calc
    _ = (p q * p (a*b) / πI * (num / (y * (leftDen * rightDen)))) *
        ((cross * p (κ^2)) / pair * (pair / cross)) := by
      unfold awPsi
      dsimp only [p, πI, leftDen, rightDen, num, pair, cross]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = (p q * p (a*b) / πI * (num / (y * (leftDen * rightDen)))) *
        p (κ^2) := by
      have hcancel : (cross * p (κ^2)) / pair * (pair / cross) = p (κ^2) := by
        have hp : pair ≠ 0 := hpair
        field_simp
      rw [hcancel]
    _ = _ := by
      change _ = awVertex q κ x y * awPsi q a b y * awRho q y
      unfold awVertex awPsi awRho
      dsimp only [p, πI, leftDen, rightDen, num]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

end KPZJT
