module

public import KPZJT.Defs.Finite
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Data.Matrix.Mul

@[expose] public section

open scoped BigOperators
open MeasureTheory Set
namespace KPZJT

/-- Manuscript sec:qcontour, L3242–3247. At `q = 0` only 1 is excluded. -/
noncomputable def qCollision (q : ℝ) : Set ℂ :=
  if q = 0 then {1} else Set.range fun j : ℕ => ((q : ℂ) ^ j)⁻¹

/-- Manuscript thm:main-qcontour, L753–763 and def:aw-contours, L3562–3578. -/
def awRegularRoots (q : ℝ) (R : BoundaryRoots) : Prop :=
  (R.A : ℂ) ^ 2 ∉ qCollision q ∧ (R.C : ℂ) ^ 2 ∉ qCollision q ∧
    (R.A : ℂ) * R.C ∉ qCollision q ∧ (R.A : ℂ) * R.B * R.C * R.D ∉ qCollision q

/-- Manuscript eq:intro-t-condition and eq:aw-t-condition, L759–763 and L3571–3578. -/
def awRegularTilts {d : ℕ} (q : ℝ) (R : BoundaryRoots) (t : Fin (d + 1) → ℂ) : Prop :=
  (∀ i, t i ≠ 0) ∧
    (∀ i : Fin d, t i.castSucc ^ 2 / t i.succ ^ 2 ∉ qCollision q) ∧
    (R.C : ℂ) ^ 2 / t 0 ^ 2 ∉ qCollision q ∧
    (R.D : ℂ) ^ 2 / t 0 ^ 2 ∉ qCollision q ∧
    (R.C : ℂ) * R.D / t 0 ^ 2 ∉ qCollision q ∧
    ∀ i, (R.A : ℂ) ^ 2 * t i ^ 2 ∉ qCollision q ∧
      (R.B : ℂ) ^ 2 * t i ^ 2 ∉ qCollision q ∧
      (R.A : ℂ) * R.B * t i ^ 2 ∉ qCollision q

/-- Manuscript sec:qcontour, L3242–3247. -/
noncomputable def qPoleString (q : ℝ) (a : ℂ) : Set ℂ :=
  if q = 0 then {a} else Set.range fun j : ℕ => a * (q : ℂ) ^ j

/-- Manuscript sec:qcontour, L3242–3247 and def:aw-contours, L3616–3617. -/
noncomputable def qReciprocalString (q : ℝ) (a : ℂ) : Set ℂ :=
  Inv.inv '' (qPoleString q a \ {0})

/-- Manuscript def:aw-contours, L3580–3597. The terminal avoidance set is empty. -/
noncomputable def awAvoidance {d : ℕ} (q : ℝ) (t : Fin (d + 1) → ℂ)
    (i : Fin (d + 1)) : Set ℂ :=
  if h : i.val < d then
    let a := t i
    let b := t ⟨i.val + 1, by omega⟩
    if q = 0 then {b / a, -(b / a), a / b, -(a / b)}
    else
      let S := Set.range fun j : ℕ => b / a * ((Real.sqrt q : ℂ) ^ j)⁻¹
      let T := Set.range fun j : ℕ => a / b * (Real.sqrt q : ℂ) ^ j
      S ∪ Neg.neg '' S ∪ T ∪ Neg.neg '' T
  else ∅

/-- Manuscript def:aw-contours, L3599–3615. A contour at level `i` is a map of
the earlier parameters and the current parameter, with a shared subdivision. -/
structure AWFamily (r : ℕ) where
  γ : (i : Fin r) → (Fin i.val → ℝ) → ℝ → ℂ
  pieces : Fin r → ℕ
  knots : (i : Fin r) → Fin (pieces i + 1) → ℝ
  knot_first : ∀ i, knots i 0 = 0
  knot_last : ∀ i, knots i (Fin.last (pieces i)) = 1
  knot_order : ∀ i, StrictMono (knots i)

/-- Manuscript def:aw-contours, L3599–3615. The entire parameter domain of a slice. -/
def inUnitCube {r : ℕ} (p : Fin r → ℝ) : Prop := ∀ i, p i ∈ Icc (0 : ℝ) 1

/-- Manuscript def:aw-contours, L3605–3615. Restrict the derivative to the fixed
subdivision piece; values on subdivision endpoints are immaterial for integration. -/
noncomputable def awDerivative {r : ℕ} (C : AWFamily r) (i : Fin r) (p : Fin i.val → ℝ)
    (θ : ℝ) : ℂ :=
  ∑ j : Fin (C.pieces i),
    if θ ∈ Ioo (C.knots i j.castSucc) (C.knots i j.succ) then
      derivWithin (C.γ i p) (Icc (C.knots i j.castSucc) (C.knots i j.succ)) θ else 0

/-- Manuscript def:aw-contours, L3605–3615 and L3684–3686. -/
def awTrace {r : ℕ} (C : AWFamily r) (i : Fin r) (p : Fin i.val → ℝ) : Set ℂ :=
  C.γ i p '' Icc 0 1

/-- Manuscript def:aw-contours, L3605–3609 and S-w-def:separating L10932–10937.
The winding integral distinguishes bounded interior (index one) from exterior (index zero)
for positively oriented Jordan contours. -/
noncomputable def awWinding {r : ℕ} (C : AWFamily r) (i : Fin r)
    (p : Fin i.val → ℝ) (z : ℂ) : ℂ :=
  (∫ θ in Icc (0 : ℝ) 1, awDerivative C i p θ / (C.γ i p θ - z)) /
    (2 * (Real.pi : ℂ) * Complex.I)

/-- Manuscript def:aw-contours, L3621–3629 and L3634–3645. Input to the quartet at
each later level is the contour value at the last earlier coordinate. -/
noncomputable def awQuartet {d : ℕ} (R : BoundaryRoots) (t : Fin (d + 1) → ℂ)
    (C : AWFamily (d + 1)) (i : Fin (d + 1)) (p : Fin i.val → ℝ) : Fin 4 → ℂ :=
  if h : i.val = 0 then
    ![(R.A : ℂ) * t i, (R.B : ℂ) * t i, (R.C : ℂ) / t i, (R.D : ℂ) / t i]
  else
    let j : Fin (d + 1) := ⟨i.val - 1, by omega⟩
    let z := C.γ j (fun k => p ⟨k.val, by have hk := k.isLt; change k.val < i.val - 1 at hk; omega⟩)
      (p ⟨j.val, by change i.val - 1 < i.val; omega⟩)
    ![(R.A : ℂ) * t i, (R.B : ℂ) * t i, t j * z / t i, t j / (t i * z)]

/-- Manuscript def:aw-contours, L3651–3686. -/
noncomputable def awInteriorStrings (q : ℝ) (a : Fin 4 → ℂ) : Set ℂ :=
  ⋃ j : Fin 4, qPoleString q (a j)

/-- Manuscript def:aw-contours, L3651–3686. -/
noncomputable def awExteriorStrings (q : ℝ) (a : Fin 4 → ℂ) : Set ℂ :=
  ⋃ j : Fin 4, qReciprocalString q (a j)

/-- Manuscript def:aw-contours, L3599–3686. Regularity combines Jordan orientation,
joint Borel measurability, fixed piecewise smoothness, uniform lengths, compactness
away from zero and uniform separation from the two strings and the next-level exclusions. -/
def AWAdmissible {d : ℕ} (q : ℝ) (R : BoundaryRoots) (t : Fin (d + 1) → ℂ)
    (C : AWFamily (d + 1)) : Prop :=
  (∀ i, Measurable (fun v : {v : (Fin i.val → ℝ) × ℝ // inUnitCube v.1 ∧ v.2 ∈ Icc 0 1} =>
      C.γ i v.val.1 v.val.2)) ∧
  (∀ i, Measurable (fun v : {v : (Fin i.val → ℝ) × ℝ // inUnitCube v.1 ∧ v.2 ∈ Icc 0 1} =>
      awDerivative C i v.val.1 v.val.2)) ∧
  (∃ M : ℝ, ∀ i p, inUnitCube p →
    (∫ θ in Icc (0 : ℝ) 1, ‖awDerivative C i p θ‖) ≤ M) ∧
  (∃ K : Set ℂ, IsCompact K ∧ 0 ∉ K ∧
    ∀ i p, inUnitCube p → awTrace C i p ⊆ K) ∧
  (∀ i p, inUnitCube p →
    ContinuousOn (C.γ i p) (Icc 0 1) ∧ C.γ i p 0 = C.γ i p 1 ∧
    Set.InjOn (C.γ i p) (Ico 0 1) ∧
    (∀ j : Fin (C.pieces i), ContDiffOn ℝ 1 (C.γ i p)
      (Icc (C.knots i j.castSucc) (C.knots i j.succ))) ∧
    (∀ z ∉ awTrace C i p, awWinding C i p z = 0 ∨ awWinding C i p z = 1) ∧
    awWinding C i p 0 = 1 ∧
    (∀ z ∈ awInteriorStrings q (awQuartet R t C i p), awWinding C i p z = 1) ∧
    (∀ z ∈ awExteriorStrings q (awQuartet R t C i p), awWinding C i p z = 0)) ∧
  ∃ δ : ℝ, 0 < δ ∧ ∀ i p, inUnitCube p → ∀ z ∈ awTrace C i p, ∀ w ∈
    awInteriorStrings q (awQuartet R t C i p) ∪
      awExteriorStrings q (awQuartet R t C i p) ∪ awAvoidance q t i, δ ≤ dist z w

/-- Manuscript eq:intro-aw-pieces, L719–727. -/
noncomputable def awPsi (q : ℝ) (a b z : ℂ) : ℂ :=
  qPochhammer q (a * b) /
    (qPochhammer q (a * z) * qPochhammer q (a / z) *
      qPochhammer q (b * z) * qPochhammer q (b / z))

/-- Manuscript eq:intro-aw-pieces, L719–727. -/
noncomputable def awVertex (q : ℝ) (κ z w : ℂ) : ℂ :=
  qPochhammer q (κ ^ 2) /
    (qPochhammer q (κ * z * w) * qPochhammer q (κ * z / w) *
      qPochhammer q (κ / z * w) * qPochhammer q (κ / z / w))

/-- Manuscript eq:intro-aw-pieces, L719–727. -/
noncomputable def awEigenvalue (t z : ℂ) : ℂ := (1 + t * z) * (1 + t / z)

/-- Manuscript eq:intro-aw-pieces, L719–727. -/
noncomputable def awRho (q : ℝ) (z : ℂ) : ℂ :=
  (qPochhammer q q * qPochhammer q (z ^ 2) * qPochhammer q ((z ^ 2)⁻¹)) /
    (4 * (Real.pi : ℂ) * Complex.I * z)

/-- Manuscript eq:intro-aw-J and eq:aw-J-definition, L730–738 and L3717–3745.
Includes the four root-pair normalization factors. -/
noncomputable def awIntegrand {d : ℕ} (q : ℝ) (R : BoundaryRoots)
    (m : Fin (d + 1) → ℕ) (t z : Fin (d + 1) → ℂ) : ℂ :=
  (qPochhammer q ((R.A : ℂ) * R.C) * qPochhammer q ((R.A : ℂ) * R.D) *
    qPochhammer q ((R.B : ℂ) * R.C) * qPochhammer q ((R.B : ℂ) * R.D) /
    qPochhammer q ((R.A : ℂ) * R.B * R.C * R.D)) *
  awPsi q ((R.C : ℂ) / t 0) ((R.D : ℂ) / t 0) (z 0) *
  (∏ i : Fin d, awVertex q (t i.castSucc / t i.succ) (z i.castSucc) (z i.succ)) *
  awPsi q ((R.A : ℂ) * t (Fin.last d)) ((R.B : ℂ) * t (Fin.last d)) (z (Fin.last d)) *
  ∏ i, awEigenvalue (t i) (z i) ^ m i * awRho q (z i)

/-- Manuscript def:aw-contours, L3688–3714. The nested pullback includes all Jacobian factors. -/
noncomputable def awPulledBack {d : ℕ} (q : ℝ) (R : BoundaryRoots)
    (m : Fin (d + 1) → ℕ) (t : Fin (d + 1) → ℂ) (C : AWFamily (d + 1))
    (θ : Fin (d + 1) → ℝ) : ℂ :=
  let earlier := fun (i : Fin (d + 1)) (j : Fin i.val) => θ ⟨j.val, j.isLt.trans i.isLt⟩
  awIntegrand q R m t (fun i => C.γ i (earlier i) (θ i)) *
    ∏ i, awDerivative C i (earlier i) (θ i)

/-- Manuscript eq:aw-J-definition, L3688–3733. The Lebesgue integral on the parameter cube
implements the finite sum over products of subdivision intervals. -/
noncomputable def awIntegral {d : ℕ} (q : ℝ) (R : BoundaryRoots)
    (m : Fin (d + 1) → ℕ) (t : Fin (d + 1) → ℂ) (C : AWFamily (d + 1)) : ℂ :=
  ∫ θ in {θ | inUnitCube θ}, awPulledBack q R m t C θ

/-- Manuscript subsec:usw, L3257–3269. The gauge coefficient `a_j`. -/
noncomputable def uswA (q : ℝ) (R : BoundaryRoots) (j : ℕ) : ℝ :=
  let X := R.A * R.B * R.C * R.D
  if j = 0 then (1 - X)⁻¹ else
    (1 - X * q ^ (j - 1)) / ((1 - X * q ^ (2 * j - 1)) * (1 - X * q ^ (2 * j)))

/-- Manuscript subsec:usw, L3257–3269. The gauge coefficient `b_j`. -/
noncomputable def uswB (q : ℝ) (R : BoundaryRoots) (j : ℕ) : ℝ :=
  let X := R.A * R.B * R.C * R.D
  ((1 - q ^ (j + 1)) * (1 - R.A * R.C * q ^ j) * (1 - R.A * R.D * q ^ j) *
    (1 - R.B * R.C * q ^ j) * (1 - R.B * R.D * q ^ j)) /
    ((1 - X * q ^ (2 * j)) * (1 - X * q ^ (2 * j + 1)))

/-- Manuscript subsec:usw, L3270–3286. Diagonal coefficients for either boundary by swapping pairs. -/
noncomputable def uswDiagonal (q A B C D : ℝ) (j : ℕ) : ℝ :=
  let X := A * B * C * D
  if j = 0 then (A + B - A * B * (C + D)) / (1 - X) else
    q ^ (j - 1) / ((1 - X * q ^ (2 * j - 2)) * (1 - X * q ^ (2 * j))) *
    ((1 + X * q ^ (2 * j - 1)) * (q * (A + B) + A * B * (C + D)) -
      q ^ (j - 1) * (1 + q) * (X * (A + B) + q * A * B * (C + D)))

/-- Manuscript subsec:usw, L3288–3306. The occupied USW kernel, including the factor `(1-q)⁻¹`. -/
noncomputable def uswD (q : ℝ) (R : BoundaryRoots) (i j : ℕ) : ℂ :=
  ((if i = j then 1 + uswDiagonal q R.A R.B R.C R.D i
    else if i = j + 1 then -R.A * R.B * q ^ j * uswA q R j
    else if j = i + 1 then uswB q R i else 0) / (1 - q) : ℝ)

/-- Manuscript subsec:usw, L3288–3306. The empty USW kernel, including the factor `(1-q)⁻¹`. -/
noncomputable def uswE (q : ℝ) (R : BoundaryRoots) (i j : ℕ) : ℂ :=
  ((if i = j then 1 + uswDiagonal q R.C R.D R.A R.B i
    else if i = j + 1 then uswA q R j
    else if j = i + 1 then -R.C * R.D * q ^ i * uswB q R i else 0) / (1 - q) : ℝ)

/-- Manuscript thm:main-qcontour, L772–775 and subsec:usw, L3301–3314.
The normalized end vectors select the `(0,0)` entry of the finite block. -/
noncomputable def uswMatrixElement {d : ℕ} (N : ℕ) (q : ℝ) (R : BoundaryRoots)
    (m : Fin d → ℕ) (t : Fin d → ℂ) : ℂ :=
  let factors := List.ofFn fun i =>
    (Matrix.of fun (j k : Fin (N + 1)) =>
      uswE q R j.val k.val + t i ^ 2 * uswD q R j.val k.val) ^ m i
  factors.prod 0 0

end KPZJT
