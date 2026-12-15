import KPZJT.Proofs.FiniteWords
import KPZJT.Defs.FiniteContour
import KPZJT.Defs.FiniteSanity
import Mathlib.Data.Matrix.Basic

open scoped BigOperators Matrix

namespace KPZJT

private def boundaryProduct (R : BoundaryRoots) : ℝ := (R.A * R.B) * (R.C * R.D)

private theorem usw_regular_denominator {q : ℝ} {R : BoundaryRoots}
    (hR : (R.A : ℂ) * R.B * R.C * R.D ∉ qCollision q) (n : ℕ) :
    1 - boundaryProduct R * q ^ n ≠ 0 := by
  intro hz
  have heq : (R.A : ℂ) * R.B * R.C * R.D * (q : ℂ)^n = 1 := by
    have h : (boundaryProduct R : ℂ) * (q : ℂ)^n = 1 := by exact_mod_cast (sub_eq_zero.mp hz).symm
    unfold boundaryProduct at h
    push_cast at h
    simpa only [mul_assoc] using h
  apply hR
  by_cases hq : q = 0
  · subst q
    cases n with
    | zero => simpa [qCollision] using heq
    | succ n => simp at heq
  · rw [qCollision, ite_eq_right hq]
    refine ⟨n, ?_⟩
    have hn : (q : ℂ)^n ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hq)
    change ((q : ℂ)^n)⁻¹ = _
    calc
      _ = ((R.A : ℂ) * R.B * R.C * R.D * (q : ℂ)^n) * ((q : ℂ)^n)⁻¹ := by rw [heq, one_mul]
      _ = _ := by rw [mul_assoc, mul_inv_cancel₀ hn, mul_one]

private noncomputable def uswDiagonalAt (q ab cd abSum cdSum r : ℝ) : ℝ :=
  let X := ab * cd
  r / ((1 - X*r^2) * (1 - X*q^2*r^2)) *
    ((1 + X*q*r^2) * (q*abSum + ab*cdSum) - r*(1+q)*(X*abSum + q*ab*cdSum))

private theorem uswDiagonal_succ_eq (q A B C D : ℝ) (n : ℕ) :
    uswDiagonal q A B C D (n+1) = uswDiagonalAt q (A*B) (C*D) (A+B) (C+D) (q^n) := by
  simp only [uswDiagonal, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, uswDiagonalAt]
  rw [show 2*(n+1)-2 = n*2 by omega, show 2*(n+1)-1 = n*2+1 by omega,
    show 2*(n+1) = n*2+2 by omega]
  simp only [pow_add, pow_mul, pow_one]
  simp only [mul_assoc, mul_comm, mul_left_comm]

private theorem uswDiagonal_upper_at (q ab cd abSum cdSum r : ℝ)
    (h0 : 1 - ab*cd*r^2 ≠ 0) (h1 : 1 - ab*cd*q^2*r^2 ≠ 0) (h2 : 1 - ab*cd*q^4*r^2 ≠ 0) :
    uswDiagonalAt q cd ab cdSum abSum (q*r) - q * uswDiagonalAt q cd ab cdSum abSum r -
      cd*(q*r) * (uswDiagonalAt q ab cd abSum cdSum r -
        q * uswDiagonalAt q ab cd abSum cdSum (q*r)) = 0 := by
  have hX : cd * ab = ab * cd := mul_comm _ _
  let A := 1 - ab*cd*r^2
  let B := 1 - ab*cd*q^2*r^2
  let C := 1 - ab*cd*q^4*r^2
  have hA : A ≠ 0 := h0
  have hB : B ≠ 0 := h1
  have hC : C ≠ 0 := h2
  have h1' : 1 - ab*cd*(q*r)^2 = B := by dsimp [B]; ring
  have h2' : 1 - ab*cd*q^2*(q*r)^2 = C := by dsimp [C]; ring
  simp only [uswDiagonalAt, hX]
  rw [show 1 - ab*cd*r^2 = A from rfl, show 1 - ab*cd*q^2*r^2 = B from rfl, h1', h2']
  field_simp [hA, hB, hC]
  dsimp [A, B, C]
  ring

private theorem uswDiagonal_upper_at_wall (q ab cd abSum cdSum : ℝ)
    (h0 : 1 - ab*cd ≠ 0) (h1 : 1 - ab*cd*q^2 ≠ 0) :
    uswDiagonalAt q cd ab cdSum abSum 1 - q * ((cdSum - cd*abSum)/(1-ab*cd)) -
      cd * (((abSum - ab*cdSum)/(1-ab*cd)) - q * uswDiagonalAt q ab cd abSum cdSum 1) = 0 := by
  have hX : cd * ab = ab * cd := mul_comm _ _
  simp only [uswDiagonalAt, hX, one_pow, mul_one, one_mul]
  field_simp [h0, h1]
  ring

theorem uswDiagonal_upper {q : ℝ} {R : BoundaryRoots}
    (hR : (R.A : ℂ) * R.B * R.C * R.D ∉ qCollision q) (n : ℕ) :
    uswDiagonal q R.C R.D R.A R.B (n+1) - q * uswDiagonal q R.C R.D R.A R.B n -
      (R.C*R.D)*q^n * (uswDiagonal q R.A R.B R.C R.D n -
        q * uswDiagonal q R.A R.B R.C R.D (n+1)) = 0 := by
  cases n with
  | zero =>
    have h0 := usw_regular_denominator hR 0
    have h2 := usw_regular_denominator hR 2
    have h := uswDiagonal_upper_at_wall q (R.A*R.B) (R.C*R.D) (R.A+R.B) (R.C+R.D)
      (by simpa only [pow_zero, mul_one, boundaryProduct] using h0) (by exact h2)
    have hX : R.C * R.D * R.A * R.B = R.A * R.B * (R.C * R.D) := by ring
    have hd0 : uswDiagonal q R.A R.B R.C R.D 0 =
        (R.A+R.B-R.A*R.B*(R.C+R.D))/(1-R.A*R.B*(R.C*R.D)) := by simp [uswDiagonal, mul_assoc]
    have he0 : uswDiagonal q R.C R.D R.A R.B 0 =
        (R.C+R.D-R.C*R.D*(R.A+R.B))/(1-R.A*R.B*(R.C*R.D)) := by simp [uswDiagonal, hX]
    rw [uswDiagonal_succ_eq, uswDiagonal_succ_eq, hd0, he0, pow_zero, mul_one]
    exact h
  | succ n =>
    simp only [uswDiagonal_succ_eq]
    have h0 := usw_regular_denominator hR (n*2)
    have h1 := usw_regular_denominator hR (2+n*2)
    have h2 := usw_regular_denominator hR (4+n*2)
    have h := uswDiagonal_upper_at q (R.A*R.B) (R.C*R.D) (R.A+R.B) (R.C+R.D) (q^n)
      (by simpa only [pow_mul, boundaryProduct] using h0)
      (by simpa only [pow_add, pow_mul, boundaryProduct, mul_assoc] using h1)
      (by simpa only [pow_add, pow_mul, boundaryProduct, mul_assoc] using h2)
    simpa only [pow_succ', mul_assoc] using h

private noncomputable def uswCrossProduct (ab cd abSum cdSum r : ℝ) : ℝ :=
  1 - abSum*cdSum*r + (ab*cdSum^2+cd*abSum^2-2*ab*cd)*r^2 -
    ab*cd*abSum*cdSum*r^3 + (ab*cd)^2*r^4

private theorem uswCrossProduct_eq (A B C D r : ℝ) :
    uswCrossProduct (A*B) (C*D) (A+B) (C+D) r =
      (1-A*C*r)*(1-A*D*r)*(1-B*C*r)*(1-B*D*r) := by
  unfold uswCrossProduct
  ring

private noncomputable def uswAAt (q X r : ℝ) : ℝ :=
  (1 - X*r) / ((1 - X*q*r^2) * (1 - X*q^2*r^2))

private noncomputable def uswBAt (q ab cd abSum cdSum r : ℝ) : ℝ :=
  let X := ab * cd
  (1-q*r)*uswCrossProduct ab cd abSum cdSum r / ((1-X*r^2)*(1-X*q*r^2))

private theorem uswA_succ_eq (q : ℝ) (R : BoundaryRoots) (n : ℕ) :
    uswA q R (n+1) = uswAAt q (boundaryProduct R) (q^n) := by
  simp only [uswA, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, uswAAt, boundaryProduct]
  rw [show 2*(n+1)-1 = n*2+1 by omega, show 2*(n+1) = n*2+2 by omega]
  simp only [pow_add, pow_mul, pow_one, mul_assoc, mul_comm, mul_left_comm]

private theorem uswB_eq (q : ℝ) (R : BoundaryRoots) (n : ℕ) :
    uswB q R n = uswBAt q (R.A*R.B) (R.C*R.D) (R.A+R.B) (R.C+R.D) (q^n) := by
  simp only [uswB, uswBAt, uswCrossProduct_eq, pow_succ', show 2*n = n*2 by omega, pow_mul,
    mul_comm, mul_assoc, mul_left_comm]

private noncomputable def uswUpperTermAt (q ab cd abSum cdSum r : ℝ) : ℝ :=
  let X := ab * cd
  (1-X*r) * ((1-q*(q*r))*uswCrossProduct ab cd abSum cdSum (q*r)) /
    ((1-X*q*r^2)*(1-X*q^2*r^2)^2)

private noncomputable def uswLowerTermAt (q ab cd abSum cdSum r : ℝ) : ℝ :=
  let X := ab * cd
  (-q) * (1-X*r) * ((1-q*(q*r))*uswCrossProduct ab cd abSum cdSum (q*r)) /
    ((1-X*q^2*r^2)^2*(1-X*q^3*r^2))

private theorem usw_upperTerm_at (q ab cd abSum cdSum r : ℝ)
    (h1 : 1 - ab*cd*q*r^2 ≠ 0) (h2 : 1 - ab*cd*q^2*r^2 ≠ 0)
    (h3 : 1 - ab*cd*q^3*r^2 ≠ 0) :
    (1 - ab*cd*q^3*r^2) * uswAAt q (ab*cd) r * uswBAt q ab cd abSum cdSum (q*r) =
      uswUpperTermAt q ab cd abSum cdSum r := by
  let A := 1 - ab*cd*q*r^2
  let B := 1 - ab*cd*q^2*r^2
  let C := 1 - ab*cd*q^3*r^2
  have hA : A ≠ 0 := h1
  have hB : B ≠ 0 := h2
  have hC : C ≠ 0 := h3
  have hB' : 1 - ab*cd*(q*r)^2 = B := by dsimp [B]; ring
  have hC' : 1 - ab*cd*q*(q*r)^2 = C := by dsimp [C]; ring
  simp only [uswAAt, uswBAt, uswUpperTermAt]
  rw [show 1-ab*cd*q*r^2 = A from rfl, show 1-ab*cd*q^2*r^2 = B from rfl,
    show 1-ab*cd*q^3*r^2 = C from rfl, hB', hC']
  field_simp [hA, hB, hC]

private theorem usw_lowerTerm_at (q ab cd abSum cdSum r : ℝ)
    (h1 : 1 - ab*cd*q*r^2 ≠ 0) (h2 : 1 - ab*cd*q^2*r^2 ≠ 0)
    (h3 : 1 - ab*cd*q^3*r^2 ≠ 0) :
    (ab*cd*q^2*r^2 - q) * uswAAt q (ab*cd) r * uswBAt q ab cd abSum cdSum (q*r) =
      uswLowerTermAt q ab cd abSum cdSum r := by
  let A := 1 - ab*cd*q*r^2
  let B := 1 - ab*cd*q^2*r^2
  let C := 1 - ab*cd*q^3*r^2
  have hA : A ≠ 0 := h1
  have hB : B ≠ 0 := h2
  have hC : C ≠ 0 := h3
  have hB' : 1 - ab*cd*(q*r)^2 = B := by dsimp [B]; ring
  have hC' : 1 - ab*cd*q*(q*r)^2 = C := by dsimp [C]; ring
  have hcoef : ab*cd*q^2*r^2 - q = -q * A := by dsimp [A]; ring
  simp only [uswAAt, uswBAt, uswLowerTermAt]
  rw [hcoef, show 1-ab*cd*q*r^2 = A from rfl, show 1-ab*cd*q^2*r^2 = B from rfl,
    show 1-ab*cd*q^3*r^2 = C from rfl, hB', hC']
  field_simp [hA, hB, hC]

private theorem uswDiagonalAt_interior (q ab cd abSum cdSum r : ℝ)
    (h2 : 1 - ab*cd*q^2*r^2 ≠ 0) (h3 : 1 - ab*cd*q^3*r^2 ≠ 0)
    (h4 : 1 - ab*cd*q^4*r^2 ≠ 0) :
    (1-q) * (uswDiagonalAt q ab cd abSum cdSum (q*r) * uswDiagonalAt q cd ab cdSum abSum (q*r) - 1) +
      uswUpperTermAt q ab cd abSum cdSum (q*r) + uswLowerTermAt q ab cd abSum cdSum r = 0 := by
  let A := 1 - ab*cd*q^2*r^2
  let B := 1 - ab*cd*q^3*r^2
  let C := 1 - ab*cd*q^4*r^2
  have hA : A ≠ 0 := h2
  have hB : B ≠ 0 := h3
  have hC : C ≠ 0 := h4
  have ha : 1 - ab*cd*(q*r)^2 = A := by dsimp [A]; ring
  have hb : 1 - ab*cd*q*(q*r)^2 = B := by dsimp [B]; ring
  have hc : 1 - ab*cd*q^2*(q*r)^2 = C := by dsimp [C]; ring
  simp only [uswDiagonalAt, uswUpperTermAt, uswLowerTermAt, show cd*ab = ab*cd by ring]
  rw [ha, hb, hc, show 1 - ab*cd*q^2*r^2 = A from rfl, show 1 - ab*cd*q^3*r^2 = B from rfl]
  field_simp [hA, hB, hC]
  dsimp [A, B, C, uswCrossProduct]
  ring

private noncomputable def uswDiagonalWall (ab cd abSum cdSum : ℝ) : ℝ :=
  (abSum-ab*cdSum)/(1-ab*cd)

private theorem uswDiagonal_zero_eq (q A B C D : ℝ) :
    uswDiagonal q A B C D 0 = uswDiagonalWall (A*B) (C*D) (A+B) (C+D) := by
  simp [uswDiagonal, uswDiagonalWall, mul_assoc]

private theorem uswA_zero_eq (q : ℝ) (R : BoundaryRoots) : uswA q R 0 = (1-boundaryProduct R)⁻¹ := by
  simp [uswA, boundaryProduct, mul_assoc]

private theorem uswDiagonalAt_wall (q ab cd abSum cdSum : ℝ)
    (h0 : 1 - ab*cd ≠ 0) (h1 : 1 - ab*cd*q ≠ 0) :
    (1-q) * (uswDiagonalWall ab cd abSum cdSum * uswDiagonalWall cd ab cdSum abSum - 1) +
      (1-ab*cd*q) * (1-ab*cd)⁻¹ * uswBAt q ab cd abSum cdSum 1 = 0 := by
  let A := 1-ab*cd
  let B := 1-ab*cd*q
  have hA : A ≠ 0 := h0
  have hB : B ≠ 0 := h1
  simp only [uswDiagonalWall, uswBAt, uswCrossProduct, show cd*ab = ab*cd by ring,
    mul_one, one_pow]
  rw [show 1-ab*cd = A from rfl, show 1-ab*cd*q = B from rfl]
  field_simp [hA, hB]
  dsimp [A, B]
  ring

private theorem uswDiagonalAt_first (q ab cd abSum cdSum : ℝ)
    (h0 : 1 - ab*cd ≠ 0) (h1 : 1 - ab*cd*q ≠ 0) (h2 : 1 - ab*cd*q^2 ≠ 0) :
    (1-q) * (uswDiagonalAt q ab cd abSum cdSum 1 * uswDiagonalAt q cd ab cdSum abSum 1 - 1) +
      uswUpperTermAt q ab cd abSum cdSum 1 + (ab*cd-q) * (1-ab*cd)⁻¹ * uswBAt q ab cd abSum cdSum 1 = 0 := by
  let A := 1-ab*cd
  let B := 1-ab*cd*q
  let C := 1-ab*cd*q^2
  have hA : A ≠ 0 := h0
  have hB : B ≠ 0 := h1
  have hC : C ≠ 0 := h2
  simp only [uswDiagonalAt, uswUpperTermAt, uswBAt, uswCrossProduct, show cd*ab = ab*cd by ring,
    mul_one, one_pow, one_mul]
  rw [show 1-ab*cd = A from rfl, show 1-ab*cd*q = B from rfl, show 1-ab*cd*q^2 = C from rfl]
  field_simp [hA, hB, hC]
  dsimp [A, B, C]
  ring

private theorem usw_regular_denominator_shift {q : ℝ} {R : BoundaryRoots}
    (hR : (R.A : ℂ) * R.B * R.C * R.D ∉ qCollision q) (j n : ℕ) :
    1 - boundaryProduct R * q^j * (q^n)^2 ≠ 0 := by
  simpa only [pow_add, pow_mul, mul_assoc] using usw_regular_denominator hR (j + n*2)

private theorem usw_upperTerm_succ {q : ℝ} {R : BoundaryRoots}
    (hR : (R.A : ℂ)*R.B*R.C*R.D ∉ qCollision q) (n : ℕ) :
    (1-boundaryProduct R * q^(2*(n+1)+1)) * uswA q R (n+1) * uswB q R (n+1) =
      uswUpperTermAt q (R.A*R.B) (R.C*R.D) (R.A+R.B) (R.C+R.D) (q^n) := by
  rw [uswA_succ_eq, uswB_eq, show 2*(n+1)+1 = 3+n*2 by omega, pow_add q 3 (n*2), pow_mul,
    pow_succ' q n]
  simpa only [mul_assoc, boundaryProduct] using
    usw_upperTerm_at q (R.A*R.B) (R.C*R.D) (R.A+R.B) (R.C+R.D) (q^n)
      (by simpa only [pow_one, boundaryProduct] using usw_regular_denominator_shift hR 1 n)
      (usw_regular_denominator_shift hR 2 n) (usw_regular_denominator_shift hR 3 n)

private theorem usw_lowerTerm_succ {q : ℝ} {R : BoundaryRoots}
    (hR : (R.A : ℂ)*R.B*R.C*R.D ∉ qCollision q) (n : ℕ) :
    (boundaryProduct R * q^(2*(n+1))-q) * uswA q R (n+1) * uswB q R (n+1) =
      uswLowerTermAt q (R.A*R.B) (R.C*R.D) (R.A+R.B) (R.C+R.D) (q^n) := by
  rw [uswA_succ_eq, uswB_eq, show 2*(n+1) = 2+n*2 by omega, pow_add q 2 (n*2), pow_mul,
    pow_succ' q n]
  simpa only [mul_assoc, boundaryProduct] using
    usw_lowerTerm_at q (R.A*R.B) (R.C*R.D) (R.A+R.B) (R.C+R.D) (q^n)
      (by simpa only [pow_one, boundaryProduct] using usw_regular_denominator_shift hR 1 n)
      (usw_regular_denominator_shift hR 2 n) (usw_regular_denominator_shift hR 3 n)

theorem uswDiagonal_relation {q : ℝ} {R : BoundaryRoots}
    (hR : (R.A : ℂ)*R.B*R.C*R.D ∉ qCollision q) (n : ℕ) :
    (1-q) * (uswDiagonal q R.A R.B R.C R.D n * uswDiagonal q R.C R.D R.A R.B n - 1) +
      (1-boundaryProduct R * q^(2*n+1)) * uswA q R n * uswB q R n +
      (if n = 0 then 0 else
        (boundaryProduct R * q^(2*(n-1))-q) * uswA q R (n-1) * uswB q R (n-1)) = 0 := by
  obtain n | n := n
  · have h0 := usw_regular_denominator hR 0
    have h1 := usw_regular_denominator hR 1
    rw [uswDiagonal_zero_eq, uswDiagonal_zero_eq, uswA_zero_eq, uswB_eq]
    simp only [pow_zero, ite_true, add_zero, Nat.mul_zero, Nat.zero_add, pow_one, boundaryProduct]
    exact uswDiagonalAt_wall q (R.A*R.B) (R.C*R.D) (R.A+R.B) (R.C+R.D)
      (by simpa only [boundaryProduct, pow_zero, mul_one] using h0)
      (by simpa only [boundaryProduct, pow_one] using h1)
  obtain n | n := n
  · rw [uswDiagonal_succ_eq, uswDiagonal_succ_eq, usw_upperTerm_succ hR 0]
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, Nat.mul_zero, pow_zero,
      mul_one, uswA_zero_eq, uswB_eq, boundaryProduct]
    exact uswDiagonalAt_first q (R.A*R.B) (R.C*R.D) (R.A+R.B) (R.C+R.D)
      (by simpa only [boundaryProduct, pow_zero, mul_one] using usw_regular_denominator hR 0)
      (by simpa only [boundaryProduct, pow_one] using usw_regular_denominator hR 1)
      (usw_regular_denominator hR 2)
  · rw [uswDiagonal_succ_eq, uswDiagonal_succ_eq, usw_upperTerm_succ hR (n+1)]
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [usw_lowerTerm_succ hR n, pow_succ' q n]
    exact uswDiagonalAt_interior q (R.A*R.B) (R.C*R.D) (R.A+R.B) (R.C+R.D) (q^n)
      (usw_regular_denominator_shift hR 2 n) (usw_regular_denominator_shift hR 3 n)
      (usw_regular_denominator_shift hR 4 n)

private structure Tridiagonal where
  diagonal : ℕ → ℝ
  upper : ℕ → ℝ
  lower : ℕ → ℝ

private noncomputable def Tridiagonal.apply (A : Tridiagonal) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  (A.diagonal n : ℂ) * f n + (A.upper n : ℂ) * f (n+1) + (A.lower n : ℂ) * f (n-1)

private structure TridiagonalDEHP (q c : ℝ) (D E : Tridiagonal) : Prop where
  lowerOccupied_zero : D.lower 0 = 0
  lowerEmpty_zero : E.lower 0 = 0
  upperTwo : ∀ n, D.upper n * E.upper (n+1) - q * E.upper n * D.upper (n+1) = 0
  lowerTwo : ∀ n, D.lower (n+1) * E.lower n - q * E.lower (n+1) * D.lower n = 0
  upperOne : ∀ n, D.diagonal n * E.upper n + D.upper n * E.diagonal (n+1) -
    q * (E.diagonal n * D.upper n + E.upper n * D.diagonal (n+1)) = c * (D.upper n + E.upper n)
  lowerOne : ∀ n, D.lower (n+1) * E.diagonal n + D.diagonal (n+1) * E.lower (n+1) -
    q * (E.lower (n+1) * D.diagonal n + E.diagonal (n+1) * D.lower (n+1)) =
      c * (D.lower (n+1) + E.lower (n+1))
  diagonal : ∀ n, D.diagonal n * E.diagonal n + D.upper n * E.lower (n+1) + D.lower n * E.upper (n-1) -
    q * (E.diagonal n * D.diagonal n + E.upper n * D.lower (n+1) + E.lower n * D.upper (n-1)) =
      c * (D.diagonal n + E.diagonal n)

private theorem TridiagonalDEHP.apply {q c : ℝ} {D E : Tridiagonal} (h : TridiagonalDEHP q c D E)
    (f : ℕ → ℂ) (n : ℕ) :
    D.apply (E.apply f) n - (q : ℂ) * E.apply (D.apply f) n = (c : ℂ) * (D.apply f n + E.apply f n) := by
  have hdiag := congrArg Complex.ofReal (h.diagonal n)
  have hup := congrArg Complex.ofReal (h.upperOne n)
  have huu := congrArg Complex.ofReal (h.upperTwo n)
  push_cast at hdiag hup huu
  cases n with
  | zero =>
    simp only [Tridiagonal.apply, h.lowerOccupied_zero, h.lowerEmpty_zero, Nat.zero_add,
      Nat.reduceSub, Complex.ofReal_zero, zero_mul, add_zero] at hdiag hup huu ⊢
    linear_combination f 0 * hdiag + f 1 * hup + f 2 * huu
  | succ n =>
    have hdown := congrArg Complex.ofReal (h.lowerOne n)
    have hdd := congrArg Complex.ofReal (h.lowerTwo n)
    push_cast at hdown hdd
    simp only [Tridiagonal.apply, Nat.succ_sub_one] at hdiag hup huu ⊢
    linear_combination f (n+1) * hdiag + f (n+2) * hup + f (n+3) * huu +
      f n * hdown + f (n-1) * hdd

private noncomputable def uswOccupiedStencil (q : ℝ) (R : BoundaryRoots) : Tridiagonal where
  diagonal n := 1 + uswDiagonal q R.A R.B R.C R.D n
  upper n := uswB q R n
  lower n := if n = 0 then 0 else -(R.A*R.B)*q^(n-1)*uswA q R (n-1)

private noncomputable def uswEmptyStencil (q : ℝ) (R : BoundaryRoots) : Tridiagonal where
  diagonal n := 1 + uswDiagonal q R.C R.D R.A R.B n
  upper n := -(R.C*R.D)*q^n*uswB q R n
  lower n := if n = 0 then 0 else uswA q R (n-1)

private theorem uswDiagonal_lower {q : ℝ} {R : BoundaryRoots}
    (hR : (R.A : ℂ)*R.B*R.C*R.D ∉ qCollision q) (n : ℕ) :
    uswDiagonal q R.A R.B R.C R.D (n+1) - q * uswDiagonal q R.A R.B R.C R.D n -
      (R.A*R.B)*q^n * (uswDiagonal q R.C R.D R.A R.B n -
        q * uswDiagonal q R.C R.D R.A R.B (n+1)) = 0 := by
  let S : BoundaryRoots := ⟨R.C, R.D, R.A, R.B⟩
  have hS : (S.A : ℂ)*S.B*S.C*S.D ∉ qCollision q := by
    change (R.C : ℂ)*R.D*R.A*R.B ∉ qCollision q
    rw [show (R.C : ℂ)*R.D*R.A*R.B = (R.A : ℂ)*R.B*R.C*R.D by ring]
    exact hR
  exact uswDiagonal_upper hS n

private theorem uswStencil_dehp {q : ℝ} {R : BoundaryRoots}
    (hR : (R.A : ℂ)*R.B*R.C*R.D ∉ qCollision q) :
    TridiagonalDEHP q (1-q) (uswOccupiedStencil q R) (uswEmptyStencil q R) := by
  constructor
  · rfl
  · rfl
  · intro n
    simp only [uswOccupiedStencil, uswEmptyStencil, pow_succ']
    ring
  · intro n
    cases n with
    | zero => simp [uswOccupiedStencil, uswEmptyStencil]
    | succ n =>
      simp only [uswOccupiedStencil, uswEmptyStencil, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
      rw [pow_succ' q n]
      ring
  · intro n
    simp only [uswOccupiedStencil, uswEmptyStencil]
    linear_combination uswB q R n * uswDiagonal_upper hR n
  · intro n
    simp only [uswOccupiedStencil, uswEmptyStencil, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    linear_combination uswA q R n * uswDiagonal_lower hR n
  · intro n
    have h := uswDiagonal_relation hR n
    by_cases h0 : n = 0
    · subst n
      simp only [uswOccupiedStencil, uswEmptyStencil, Nat.zero_add, Nat.reduceSub,
        Nat.succ_ne_zero, ite_true, ite_false, pow_zero, mul_one, zero_mul, add_zero,
        Nat.mul_zero, pow_one] at h ⊢
      unfold boundaryProduct at h
      linear_combination h
    · simp only [uswOccupiedStencil, uswEmptyStencil, h0, Nat.add_one_ne_zero, ite_false,
        Nat.add_sub_cancel] at h ⊢
      rw [two_mul n, pow_add, pow_succ] at h
      rw [two_mul (n-1), pow_add] at h
      unfold boundaryProduct at h
      linear_combination h

private noncomputable def Tridiagonal.linearMap (A : Tridiagonal) : Module.End ℂ (ℕ → ℂ) where
  toFun := A.apply
  map_add' f g := by
    funext n
    simp only [Tridiagonal.apply, Pi.add_apply]
    ring
  map_smul' c f := by
    funext n
    simp only [Tridiagonal.apply, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

private noncomputable def uswLetter (q : ℝ) (R : BoundaryRoots) (b : Bool) : Module.End ℂ (ℕ → ℂ) :=
  (1 - (q : ℂ))⁻¹ • (if b then uswOccupiedStencil q R else uswEmptyStencil q R).linearMap

private theorem uswLetter_dehp {q : ℝ} {R : BoundaryRoots} (hq1 : q < 1)
    (hR : (R.A : ℂ)*R.B*R.C*R.D ∉ qCollision q) :
    uswLetter q R true * uswLetter q R false - (q : ℂ) • (uswLetter q R false * uswLetter q R true) =
      uswLetter q R true + uswLetter q R false := by
  let D := (uswOccupiedStencil q R).linearMap
  let E := (uswEmptyStencil q R).linearMap
  let s := (1-(q : ℂ))⁻¹
  have hscale : s * (1-(q : ℂ)) = 1 := by
    have h : (1-(q : ℂ)) ≠ 0 := by exact_mod_cast (sub_pos.mpr hq1 : 0 < 1-q).ne'
    exact inv_mul_cancel₀ h
  have h : D*E - (q : ℂ) • (E*D) = (1-(q : ℂ)) • (D+E) := by
    ext f n
    change (uswOccupiedStencil q R).apply ((uswEmptyStencil q R).apply f) n -
      (q : ℂ) * (uswEmptyStencil q R).apply ((uswOccupiedStencil q R).apply f) n =
        (1-(q : ℂ)) * ((uswOccupiedStencil q R).apply f n + (uswEmptyStencil q R).apply f n)
    simpa only [Complex.ofReal_sub, Complex.ofReal_one] using (uswStencil_dehp hR).apply f n
  change (s • D) * (s • E) - (q : ℂ) • ((s • E) * (s • D)) = (s • D) + (s • E)
  simp only [smul_mul_smul_comm, smul_smul]
  calc
    _ = (s*s) • (D*E - (q : ℂ) • (E*D)) := by
      rw [smul_sub, smul_smul, mul_comm (s*s) (q : ℂ)]
    _ = _ := by rw [h, smul_smul, mul_assoc, hscale, mul_one, smul_add]

private theorem uswDiagonalWall_boundary (ab cd abSum cdSum : ℝ) (h0 : 1-ab*cd ≠ 0) :
    (1+uswDiagonalWall ab cd abSum cdSum) + ab*(1+uswDiagonalWall cd ab cdSum abSum) =
      1+ab+abSum := by
  let X := 1-ab*cd
  have hX : X ≠ 0 := h0
  simp only [uswDiagonalWall, show cd*ab = ab*cd by ring]
  rw [show 1-ab*cd = X from rfl]
  field_simp [hX]
  dsimp [X]
  ring

private theorem uswOccupied_diagonal_boundary {q : ℝ} {R : BoundaryRoots}
    (hR : (R.A : ℂ)*R.B*R.C*R.D ∉ qCollision q) :
    (uswOccupiedStencil q R).diagonal 0 + (R.A*R.B)*(uswEmptyStencil q R).diagonal 0 =
      (1+R.A)*(1+R.B) := by
  simp only [uswOccupiedStencil, uswEmptyStencil, uswDiagonal_zero_eq]
  rw [uswDiagonalWall_boundary]
  · ring
  · simpa only [boundaryProduct, pow_zero, mul_one] using usw_regular_denominator hR 0

private theorem uswEmpty_diagonal_boundary {q : ℝ} {R : BoundaryRoots}
    (hR : (R.A : ℂ)*R.B*R.C*R.D ∉ qCollision q) :
    (uswEmptyStencil q R).diagonal 0 + (R.C*R.D)*(uswOccupiedStencil q R).diagonal 0 =
      (1+R.C)*(1+R.D) := by
  simp only [uswOccupiedStencil, uswEmptyStencil, uswDiagonal_zero_eq]
  rw [uswDiagonalWall_boundary]
  · ring
  · rw [mul_comm (R.C*R.D)]
    simpa only [boundaryProduct, pow_zero, mul_one] using usw_regular_denominator hR 0

private noncomputable def uswVacuum : ℕ → ℂ := fun n => if n = 0 then 1 else 0

private theorem uswRightBoundary {q : ℝ} {R : BoundaryRoots} (hR : physicalRoots q R)
    (hres : (R.A : ℂ)*R.B*R.C*R.D ∉ qCollision q) :
    ((rootRates q R).β : ℂ) • uswLetter q R true uswVacuum -
      ((rootRates q R).δ : ℂ) • uswLetter q R false uswVacuum = uswVacuum := by
  let D := uswOccupiedStencil q R
  let E := uswEmptyStencil q R
  let β := (rootRates q R).β
  let δ := (rootRates q R).δ
  let s := (1-(q : ℂ))⁻¹
  have hδ : (δ : ℂ) = -(R.A : ℂ)*R.B*β := by simp [δ,β,rootRates]
  have hq : (1-(q : ℂ)) ≠ 0 := by exact_mod_cast (sub_pos.mpr hR.2.1 : 0 < 1-q).ne'
  have hβ : (β : ℂ)*((1+(R.A : ℂ))*(1+(R.B : ℂ))) = 1-(q : ℂ) := by
    have hA := hR.2.2.1
    have hB := hR.2.2.2.2.1
    have hpos : 0 < (1+R.A)*(1+R.B) := mul_pos (by linarith) (by linarith)
    exact_mod_cast div_mul_cancel₀ (1-q) hpos.ne'
  have hdiag : (D.diagonal 0 : ℂ) + (R.A : ℂ)*R.B*(E.diagonal 0 : ℂ) =
      (1+(R.A : ℂ))*(1+(R.B : ℂ)) := by exact_mod_cast uswOccupied_diagonal_boundary (q := q) hres
  funext n
  change (β : ℂ)*(s * D.apply uswVacuum n) - (δ : ℂ)*(s * E.apply uswVacuum n) = uswVacuum n
  rw [hδ]
  cases n with
  | zero =>
    have hD0 : D.lower 0 = 0 := rfl
    have hE0 : E.lower 0 = 0 := rfl
    simp only [Tridiagonal.apply, uswVacuum, Nat.zero_add, ite_true, Nat.one_ne_zero, ite_false,
      mul_one, mul_zero, add_zero, hD0, hE0, Complex.ofReal_zero]
    calc
      _ = s * (β * ((D.diagonal 0 : ℂ) + (R.A : ℂ)*R.B*(E.diagonal 0 : ℂ))) := by ring
      _ = 1 := by rw [hdiag, hβ, inv_mul_cancel₀ hq]
  | succ n =>
    cases n with
    | zero =>
      dsimp only [D, E]
      simp [Tridiagonal.apply, uswVacuum, uswOccupiedStencil, uswEmptyStencil]
      ring
    | succ n =>
      have hpos (k : ℕ) : k.succ ≠ 0 := Nat.succ_ne_zero _
      simp [Tridiagonal.apply, uswVacuum, hpos]

private theorem uswLeftBoundary {q : ℝ} {R : BoundaryRoots} (hR : physicalRoots q R)
    (hres : (R.A : ℂ)*R.B*R.C*R.D ∉ qCollision q) (f : ℕ → ℂ) :
    ((rootRates q R).α : ℂ) * uswLetter q R false f 0 -
      ((rootRates q R).γ : ℂ) * uswLetter q R true f 0 = f 0 := by
  let D := uswOccupiedStencil q R
  let E := uswEmptyStencil q R
  let α := (rootRates q R).α
  let γ := (rootRates q R).γ
  let s := (1-(q : ℂ))⁻¹
  have hγ : (γ : ℂ) = -(R.C : ℂ)*R.D*α := by simp [γ,α,rootRates]
  have hq : (1-(q : ℂ)) ≠ 0 := by exact_mod_cast (sub_pos.mpr hR.2.1 : 0 < 1-q).ne'
  have hα : (α : ℂ)*((1+(R.C : ℂ))*(1+(R.D : ℂ))) = 1-(q : ℂ) := by
    have hC := hR.2.2.2.1
    have hD := hR.2.2.2.2.2.2.1
    have hpos : 0 < (1+R.C)*(1+R.D) := mul_pos (by linarith) (by linarith)
    exact_mod_cast div_mul_cancel₀ (1-q) hpos.ne'
  have hdiag : (E.diagonal 0 : ℂ) + (R.C : ℂ)*R.D*(D.diagonal 0 : ℂ) =
      (1+(R.C : ℂ))*(1+(R.D : ℂ)) := by exact_mod_cast uswEmpty_diagonal_boundary (q := q) hres
  change (α : ℂ)*(s * E.apply f 0) - (γ : ℂ)*(s * D.apply f 0) = f 0
  rw [hγ]
  have hD0 : D.lower 0 = 0 := rfl
  have hE0 : E.lower 0 = 0 := rfl
  have hupper : (E.upper 0 : ℂ) = -(R.C : ℂ)*R.D*(D.upper 0 : ℂ) := by
    simp [D, E, uswOccupiedStencil, uswEmptyStencil]
  simp only [Tridiagonal.apply, Nat.zero_add, hD0, hE0, Complex.ofReal_zero, zero_mul, add_zero, hupper]
  calc
    _ = (s * (α * ((E.diagonal 0 : ℂ) + (R.C : ℂ)*R.D*(D.diagonal 0 : ℂ)))) * f 0 := by ring
    _ = f 0 := by rw [hdiag, hα, inv_mul_cancel₀ hq, one_mul]

private noncomputable def uswWordOperator (q : ℝ) (R : BoundaryRoots) (word : List Bool) :
    Module.End ℂ (ℕ → ℂ) := (word.map (uswLetter q R)).prod

private noncomputable def uswWordWeight (q : ℝ) (R : BoundaryRoots) (word : List Bool) : ℂ :=
  uswWordOperator q R word uswVacuum 0

private theorem uswWordWeight_bulk {q : ℝ} {R : BoundaryRoots} (hq1 : q < 1)
    (hres : (R.A : ℂ)*R.B*R.C*R.D ∉ qCollision q) (l r : List Bool) :
    uswWordWeight q R (l ++ [true, false] ++ r) - (q : ℂ) * uswWordWeight q R (l ++ [false, true] ++ r) =
      uswWordWeight q R (l ++ [true] ++ r) + uswWordWeight q R (l ++ [false] ++ r) := by
  have h := congrArg (fun op : Module.End ℂ (ℕ → ℂ) => uswWordOperator q R l * op * uswWordOperator q R r)
    (uswLetter_dehp hq1 hres)
  have h' := congrArg (fun op : Module.End ℂ (ℕ → ℂ) => op uswVacuum 0) h
  simpa only [uswWordWeight, uswWordOperator, List.map_append, List.prod_append, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_sub, sub_mul, mul_add, add_mul,
    mul_smul_comm, smul_mul_assoc, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc] using h'

private theorem uswWordWeight_right {q : ℝ} {R : BoundaryRoots} (hR : physicalRoots q R)
    (hres : (R.A : ℂ)*R.B*R.C*R.D ∉ qCollision q) (l : List Bool) :
    ((rootRates q R).β : ℂ) * uswWordWeight q R (l ++ [true]) -
        ((rootRates q R).δ : ℂ) * uswWordWeight q R (l ++ [false]) = uswWordWeight q R l := by
  have h := congrArg (fun f => uswWordOperator q R l f 0) (uswRightBoundary hR hres)
  simpa only [uswWordWeight, uswWordOperator, List.map_append, List.prod_append, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, Module.End.mul_eq_comp, LinearMap.comp_apply,
    map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using h

private theorem uswWordWeight_left {q : ℝ} {R : BoundaryRoots} (hR : physicalRoots q R)
    (hres : (R.A : ℂ)*R.B*R.C*R.D ∉ qCollision q) (r : List Bool) :
    ((rootRates q R).α : ℂ) * uswWordWeight q R (false :: r) -
        ((rootRates q R).γ : ℂ) * uswWordWeight q R (true :: r) = uswWordWeight q R r :=
  uswLeftBoundary hR hres ((uswWordOperator q R r) uswVacuum)

theorem exists_usw_word {q : ℝ} {R : BoundaryRoots} (hR : physicalRoots q R)
    (hres : (R.A : ℂ)*R.B*R.C*R.D ∉ qCollision q) :
    ∃ w : List Bool → ℂ, w [] = 1 ∧
      (∀ l r, w (l ++ [true,false] ++ r) - (q : ℂ) * w (l ++ [false,true] ++ r) =
        w (l ++ [true] ++ r) + w (l ++ [false] ++ r)) ∧
      (∀ r, ((rootRates q R).α : ℂ) * w (false :: r) -
        ((rootRates q R).γ : ℂ) * w (true :: r) = w r) ∧
      (∀ l, ((rootRates q R).β : ℂ) * w (l ++ [true]) -
        ((rootRates q R).δ : ℂ) * w (l ++ [false]) = w l) :=
  ⟨uswWordWeight q R, by simp [uswWordWeight, uswWordOperator, uswVacuum],
    uswWordWeight_bulk hR.2.1 hres, uswWordWeight_left hR hres, uswWordWeight_right hR hres⟩

private theorem uswWordWeight_eq_massMul {N : ℕ} (hN : 0 < N) {q : ℝ} {R : BoundaryRoots}
    (hR : physicalRoots q R) (hres : (R.A : ℂ)*R.B*R.C*R.D ∉ qCollision q)
    (τ : Configuration N) : uswWordWeight q R (List.ofFn τ) =
      dehpNormalizer N (uswWordWeight q R) * (asepMass q (rootRates q R) τ : ℂ) := by
  refine stationaryWeights_eq_mass_mul (rootRates_physical hR)
    (fun η => uswWordWeight q R (List.ofFn η)) ?_ τ
  refine sum_dehp_weight_generator hN (q : ℂ) (complexRates (rootRates q R)) 1 _ (fun l r => ?_)
    (fun r => ?_) (fun l => ?_)
  · simpa only [one_mul] using uswWordWeight_bulk hR.2.1 hres l r
  · simpa only [one_mul, complexRates] using uswWordWeight_left hR hres r
  · simpa only [one_mul, complexRates] using uswWordWeight_right hR hres l

private theorem uswWordWeight_normalizer_ne_zero {q : ℝ} {R : BoundaryRoots}
    (hR : physicalRoots q R) (hres : (R.A : ℂ)*R.B*R.C*R.D ∉ qCollision q) (N : ℕ) :
    dehpNormalizer N (uswWordWeight q R) ≠ 0 := by
  refine dehpNormalizer_ne_zero (rootRates_physical hR) (one_ne_zero : (1 : ℂ) ≠ 0) _ ?_
    (fun l r => ?_) (fun r => ?_) (fun l => ?_) N
  · simp [uswWordWeight, uswWordOperator, uswVacuum]
  · simpa only [one_mul] using uswWordWeight_bulk hR.2.1 hres l r
  · simpa only [one_mul] using uswWordWeight_left hR hres r
  · simpa only [one_mul] using uswWordWeight_right hR hres l

private noncomputable def uswMatrix (q : ℝ) (R : BoundaryRoots) (N : ℕ) (b : Bool) :
    Matrix (Fin (N+1)) (Fin (N+1)) ℂ :=
  Matrix.of fun i j => if b then uswD q R i.val j.val else uswE q R i.val j.val

private theorem uswMatrix_entry {q : ℝ} {R : BoundaryRoots} {N : ℕ} (b : Bool)
    (i j : Fin (N+1)) :
    let A := if b then uswOccupiedStencil q R else uswEmptyStencil q R
    uswMatrix q R N b i j = (1-(q : ℂ))⁻¹ *
      ((if i.val = j.val then (A.diagonal i.val : ℂ) else 0) +
        (if j.val = i.val + 1 then (A.upper i.val : ℂ) else 0) +
        (if i.val = j.val + 1 then (A.lower i.val : ℂ) else 0)) := by
  by_cases h₀ : i.val = j.val
  · cases b <;> simp [uswMatrix, uswD, uswE, uswOccupiedStencil, uswEmptyStencil, h₀,
      div_eq_mul_inv, mul_comm]
  · by_cases h₁ : j.val = i.val + 1
    · have hd : i.val ≠ i.val + 1 + 1 := by omega
      cases b <;> simp [uswMatrix, uswD, uswE, uswOccupiedStencil, uswEmptyStencil, h₁, hd,
        div_eq_mul_inv, mul_comm, mul_assoc]
    · by_cases h₂ : i.val = j.val + 1
      · have hu : j.val ≠ j.val + 1 + 1 := by omega
        cases b <;> simp [uswMatrix, uswD, uswE, uswOccupiedStencil, uswEmptyStencil, h₂, hu,
        div_eq_mul_inv, mul_comm, mul_assoc]
      · cases b <;> simp [uswMatrix, uswD, uswE, h₀,h₁,h₂]

private theorem uswMatrix_mulVec_of_neighbors {q : ℝ} {R : BoundaryRoots} {N : ℕ}
    (b : Bool) (v : Fin (N+1) → ℂ) (f : ℕ → ℂ) (i : Fin (N+1)) (hi : i.val < N)
    (hv : ∀ j : Fin (N+1), j.val ≤ i.val+1 → v j = f j.val) :
    (uswMatrix q R N b *ᵥ v) i = uswLetter q R b f i.val := by
  let A := if b then uswOccupiedStencil q R else uswEmptyStencil q R
  let s := (1-(q : ℂ))⁻¹
  let jNext : Fin (N+1) := ⟨i.val+1, by omega⟩
  have hdiag (j : Fin (N+1)) : i.val = j.val ↔ j = i := by rw [Fin.ext_iff, eq_comm]
  have hup (j : Fin (N+1)) : j.val = i.val+1 ↔ j = jNext := by simp only [jNext, Fin.ext_iff]
  change (∑ j : Fin (N+1), uswMatrix q R N b i j * v j) = s * A.apply f i.val
  calc
    _ = s * ∑ j : Fin (N+1),
        ((if i.val=j.val then (A.diagonal i.val : ℂ) else 0) +
          (if j.val=i.val+1 then (A.upper i.val : ℂ) else 0) +
          (if i.val=j.val+1 then (A.lower i.val : ℂ) else 0)) * v j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [uswMatrix_entry, mul_assoc]
    _ = _ := by
      congr 1
      simp only [Tridiagonal.apply, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
        hdiag, hup, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hv i (Nat.le_succ _), hv jNext le_rfl]
      by_cases h0 : i.val = 0
      · have hlow (j : Fin (N+1)) : i.val ≠ j.val+1 := by omega
        have hA : A.lower i.val = 0 := by cases b <;> simp [A, uswOccupiedStencil, uswEmptyStencil, h0]
        simp only [hlow, ite_false, Finset.sum_const_zero, hA, Complex.ofReal_zero, zero_mul, add_zero]
        rfl
      · let jPrev : Fin (N+1) := ⟨i.val-1, by have := i.isLt; omega⟩
        have hlow (j : Fin (N+1)) : i.val = j.val+1 ↔ j = jPrev := by
          rw [Fin.ext_iff]
          change i.val = j.val+1 ↔ j.val = i.val-1
          omega
        simp only [hlow, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          hv jPrev (by change i.val-1 ≤ i.val+1; omega)]
        rfl

private theorem uswWordOperator_restricted {q : ℝ} {R : BoundaryRoots} {N : ℕ} (word : List Bool)
    (i : Fin (N+1)) (hi : i.val+word.length ≤ N) :
    ((word.map (uswMatrix q R N)).prod *ᵥ (fun j => uswVacuum j.val)) i =
      uswWordOperator q R word uswVacuum i.val := by
  induction word generalizing i with
  | nil => simp [uswWordOperator]
  | cons b word ih =>
    simp only [List.length_cons] at hi
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
    change ((uswMatrix q R N b) *ᵥ ((word.map (uswMatrix q R N)).prod *ᵥ (fun j => uswVacuum j.val))) i =
      uswLetter q R b (uswWordOperator q R word uswVacuum) i.val
    apply uswMatrix_mulVec_of_neighbors _ _ _ i (by omega)
    intro j hj
    exact ih j (by omega)

private theorem uswWordWeight_eq_matrixProduct {q : ℝ} {R : BoundaryRoots} {N : ℕ} (word : List Bool)
    (h : word.length ≤ N) : (word.map (uswMatrix q R N)).prod 0 0 = uswWordWeight q R word := by
  have hrestrict := uswWordOperator_restricted (q := q) (R := R) word (0 : Fin (N+1)) (by simpa using h)
  have hz (i : Fin (N+1)) : i.val = 0 ↔ i = 0 := by simp only [Fin.ext_iff, Fin.val_zero]
  simp only [Matrix.mulVec, dotProduct, uswVacuum, hz, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fin.val_zero] at hrestrict
  exact hrestrict

private theorem occupationMatrixProduct_expand {V : Type*} [Fintype V] [DecidableEq V]
    (D E : Matrix V V ℂ) (word : List ℂ) :
    (word.map fun t => E + t^2 • D).prod =
      ∑ τ : Configuration word.length, occupationWordFactor word (List.ofFn τ) •
        ((List.ofFn τ).map fun b => if b then D else E).prod := by
  classical
  induction word with
  | nil => simp [occupationWordFactor]
  | cons t w ih =>
    rw [List.map_cons, List.prod_cons, ih]
    let e := Fin.consEquiv (fun _ : Fin (w.length+1) => Bool)
    let F (τ : Configuration (t::w).length) := occupationWordFactor (t::w) (List.ofFn τ) •
      ((List.ofFn τ).map fun b => if b then D else E).prod
    have hF : (∑ τ : Configuration (t::w).length, F τ) =
        ∑ p : Bool × Configuration w.length, F (e p) := (e.sum_comp F).symm
    change _ = ∑ τ : Configuration (t::w).length, F τ
    rw [hF, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [F, e, Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      occupationWordFactor, List.zipWith_cons_cons, List.prod_cons, Bool.false_eq_true, ite_false, ite_true,
      List.map_cons, add_mul, Finset.mul_sum, mul_smul_comm, smul_mul_assoc]
    simp only [smul_add, smul_smul, Finset.sum_add_distrib, mul_comm, add_comm, one_mul]

private theorem occupationMatrixProduct_expand_at_length {V : Type*} [Fintype V] [DecidableEq V]
    (D E : Matrix V V ℂ) (word : List ℂ) {N : ℕ} (hlen : word.length = N) :
    (word.map fun t => E + t^2 • D).prod =
      ∑ τ : Configuration N, occupationWordFactor word (List.ofFn τ) •
        ((List.ofFn τ).map fun b => if b then D else E).prod := by
  subst N
  exact occupationMatrixProduct_expand D E word

private theorem uswMatrixElement_eq_wordProduct {N d : ℕ} (q : ℝ) (R : BoundaryRoots)
    (m : Fin d → ℕ) (t : Fin d → ℂ) :
    uswMatrixElement N q R m t =
      ((blockTiltWord m t).map fun a => uswMatrix q R N false + a^2 • uswMatrix q R N true).prod 0 0 := by
  have h (a : ℂ) :
      (Matrix.of fun (j k : Fin (N+1)) => uswE q R j.val k.val + a^2 * uswD q R j.val k.val) =
        uswMatrix q R N false + a^2 • uswMatrix q R N true := by
    ext i j
    simp [uswMatrix]
  simp only [uswMatrixElement, blockTiltWord, List.map_flatten, List.prod_flatten, List.map_ofFn,
    Function.comp_def, List.map_replicate, List.prod_replicate, h]

private theorem uswMatrixElement_eq_occupationTransform_mul {N d : ℕ} (hN : 0 < N)
    (p : FinitePartition N d) {q : ℝ} {R : BoundaryRoots} (hR : physicalRoots q R)
    (hres : (R.A : ℂ)*R.B*R.C*R.D ∉ qCollision q) (t : Fin d → ℂ) :
    uswMatrixElement N q R (blockSize p.k) t = dehpNormalizer N (uswWordWeight q R) *
      stationaryOccupationTransform (N := N) q (rootRates q R) p.k t := by
  let word := blockTiltWord (blockSize p.k) t
  let D := uswMatrix q R N true
  let E := uswMatrix q R N false
  have hlen : word.length = N := blockTiltWord_length p t
  have hB (b : Bool) : (if b then D else E) = uswMatrix q R N b := by cases b <;> rfl
  rw [uswMatrixElement_eq_wordProduct]
  change (word.map fun t => E + t^2 • D).prod 0 0 = _
  rw [occupationMatrixProduct_expand_at_length D E word hlen]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hB]
  have hterm (τ : Configuration N) : ((List.ofFn τ).map (uswMatrix q R N)).prod 0 0 =
      uswWordWeight q R (List.ofFn τ) := uswWordWeight_eq_matrixProduct _ (by simp)
  simp only [hterm, uswWordWeight_eq_massMul hN hR hres]
  simp only [stationaryOccupationTransform, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  dsimp only [word]
  rw [occupationWordFactor_blockTiltWord]
  ring

theorem uswResonant : USWResonantClaim := by
  intro N d hN p q R t hR hres
  let k : Fin 2 → ℕ := ![0,N]
  have hstrict : StrictMono k := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    simpa [k] using hN
  let p₁ : FinitePartition N 1 := ⟨k, rfl, rfl, hstrict⟩
  have hm : blockSize p₁.k = fun _ => N := by
    funext i
    fin_cases i
    simp [blockSize, p₁, k]
  have hmass : stationaryOccupationTransform (N := N) q (rootRates q R) p₁.k (fun _ => 1) = 1 := by
    simp only [stationaryOccupationTransform, one_pow, Finset.prod_const_one, mul_one,
      ← Complex.ofReal_sum, sum_asepMass_eq_one (rootRates_physical hR), Complex.ofReal_one]
  have hden := uswMatrixElement_eq_occupationTransform_mul hN p₁ hR hres (fun _ => 1)
  rw [hm, hmass, mul_one] at hden
  have hne := uswWordWeight_normalizer_ne_zero hR hres N
  refine ⟨hden ▸ hne, ?_⟩
  rw [hden, uswMatrixElement_eq_occupationTransform_mul hN p hR hres t]
  exact (mul_div_cancel_left₀ _ hne).symm

theorem uswMatrixElement_eq_dehp_word_sum {N d : ℕ} (p : FinitePartition N d)
    {q : ℝ} {R : BoundaryRoots} (hR : physicalRoots q R)
    (hres : (R.A : ℂ)*R.B*R.C*R.D ∉ qCollision q) (t : Fin d → ℂ)
    (w : List Bool → ℂ) (h0 : w [] = 1)
    (hbulk : ∀ l r, w (l ++ [true,false] ++ r) - (q : ℂ) * w (l ++ [false,true] ++ r) =
      w (l ++ [true] ++ r) + w (l ++ [false] ++ r))
    (hleft : ∀ r, ((rootRates q R).α : ℂ) * w (false :: r) -
      ((rootRates q R).γ : ℂ) * w (true :: r) = w r)
    (hright : ∀ l, ((rootRates q R).β : ℂ) * w (l ++ [true]) -
      ((rootRates q R).δ : ℂ) * w (l ++ [false]) = w l) :
    uswMatrixElement N q R (blockSize p.k) t =
      ∑ τ : Configuration N, w (List.ofFn τ) * ∏ i, t i ^ (2 * blockOccupations τ p.k i) := by
  have hstat (f : List Bool → ℂ)
      (hb : ∀ l r, f (l ++ [true,false] ++ r) - (q : ℂ) * f (l ++ [false,true] ++ r) =
        f (l ++ [true] ++ r) + f (l ++ [false] ++ r))
      (hl : ∀ r, ((rootRates q R).α : ℂ) * f (false :: r) -
        ((rootRates q R).γ : ℂ) * f (true :: r) = f r)
      (hr : ∀ l, ((rootRates q R).β : ℂ) * f (l ++ [true]) -
        ((rootRates q R).δ : ℂ) * f (l ++ [false]) = f l)
      {n : ℕ} (hn : 0 < n) (η : Configuration n) :
      ∑ τ : Configuration n, f (List.ofFn τ) * asepGenerator q (complexRates (rootRates q R)) τ η = 0 := by
    apply sum_dehp_weight_generator hn _ _ 1 f _ _ _ η
    · simpa only [one_mul] using hb
    · simpa only [one_mul, complexRates] using hl
    · simpa only [one_mul, complexRates] using hr
  have hw : uswWordWeight q R = w :=
    wordWeights_eq_of_stationary_and_leftBoundary (rootRates_physical hR) one_ne_zero
      (by simp [uswWordWeight, uswWordOperator, uswVacuum, h0])
      (uswWordWeight_normalizer_ne_zero hR hres)
      (hstat _ (uswWordWeight_bulk hR.2.1 hres) (uswWordWeight_left hR hres)
        (uswWordWeight_right hR hres))
      (hstat w hbulk hleft hright) (by simpa using uswWordWeight_left hR hres)
      (by simpa using hleft)
  let W := blockTiltWord (blockSize p.k) t
  let D := uswMatrix q R N true
  let E := uswMatrix q R N false
  rw [uswMatrixElement_eq_wordProduct]
  change (W.map fun a => E + a ^ 2 • D).prod 0 0 = _
  rw [occupationMatrixProduct_expand_at_length D E W (blockTiltWord_length p t)]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hB (b : Bool) : (if b then D else E) = uswMatrix q R N b := by cases b <;> rfl
  have he : ((List.ofFn τ).map (uswMatrix q R N)).prod 0 0 =
      uswWordWeight q R (List.ofFn τ) := uswWordWeight_eq_matrixProduct _ (by simp)
  simp only [hB, he, hw]
  dsimp only [W]
  rw [occupationWordFactor_blockTiltWord]
  ring

end KPZJT
