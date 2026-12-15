import KPZJT.Proofs.FiniteAWNormalization
import KPZJT.Proofs.FiniteWords

open Set
open scoped BigOperators

namespace KPZJT

private noncomputable def awMomentCoordinate (q : ℝ) (R : BoundaryRoots) (n : ℕ) : ℂ :=
  (R.A : ℂ) * (q : ℂ)^n

private theorem awMomentCoordinate_succ (q : ℝ) (R : BoundaryRoots) (n : ℕ) :
    awMomentCoordinate q R (n+1) = awMomentCoordinate q R n * (q : ℂ) := by
  simp only [awMomentCoordinate, pow_succ, mul_assoc]

private theorem awMomentCoordinate_ne_zero {q : ℝ} (hq : q ≠ 0) {R : BoundaryRoots}
    (hA : R.A ≠ 0) (n : ℕ) : awMomentCoordinate q R n ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr hA) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hq))

noncomputable def awMomentBasis (q : ℝ) (R : BoundaryRoots) (t z : ℂ) (n : ℕ) : ℂ :=
  TauCeti.qPochhammer ((R.A : ℂ)*t*z) (q : ℂ) n *
    TauCeti.qPochhammer ((R.A : ℂ)*t/z) (q : ℂ) n /
      TauCeti.qPochhammer ((R.A : ℂ)*R.B*t^2) (q : ℂ) n

noncomputable def awMomentLetter (q : ℝ) (R : BoundaryRoots) (b : Bool)
    (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  let x := awMomentCoordinate q R n
  if b then ((1 + x) * f n + (R.B : ℂ) * f (n+1)) / (1 - (q : ℂ))
  else ((1 + x⁻¹) * f n - x⁻¹ * f (n+1)) / (1 - (q : ℂ))

private theorem finitePochhammer_ne_zero_of_not_collision {q : ℝ} (hq : q ≠ 0)
    {a : ℂ} (ha : a ∉ qCollision q) (n : ℕ) :
    TauCeti.qPochhammer a (q : ℂ) n ≠ 0 := by
  apply TauCeti.qPochhammer_ne_zero_iff.mpr
  intro j _ hj
  apply ha
  rw [qCollision, ite_eq_right hq]
  exact mem_range.mpr ⟨j, by
    rw [← one_div]
    exact ((eq_div_iff (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hq))).mpr hj).symm⟩

theorem awMomentBasis_zero (q : ℝ) (R : BoundaryRoots) (t z : ℂ) :
    awMomentBasis q R t z 0 = 1 := by simp [awMomentBasis]

theorem awMomentBasis_succ_mul {q : ℝ} (hq : q ≠ 0) (R : BoundaryRoots)
    (t z : ℂ) (ht : (R.A : ℂ)*R.B*t^2 ∉ qCollision q) (n : ℕ) :
    (1 - awMomentCoordinate q R n * R.B * t^2) * awMomentBasis q R t z (n+1) =
      ((1 - awMomentCoordinate q R n * t * z) * (1 - awMomentCoordinate q R n * t / z)) *
        awMomentBasis q R t z n := by
  have hden := finitePochhammer_ne_zero_of_not_collision hq ht n
  have hden' := finitePochhammer_ne_zero_of_not_collision hq ht (n+1)
  have hx : (1 - (R.A : ℂ)*R.B*t^2*(q : ℂ)^n) ≠ 0 := by
    rw [TauCeti.qPochhammer_succ] at hden'
    exact right_ne_zero_of_mul hden'
  unfold awMomentBasis
  simp only [TauCeti.qPochhammer_succ, awMomentCoordinate]
  have h₁ : (R.A : ℂ) * t / z * (q : ℂ)^n = (R.A : ℂ) * (q : ℂ)^n * t / z := by ring
  have h₂ : (R.A : ℂ) * (q : ℂ)^n * R.B * t^2 = (R.A : ℂ)*R.B*t^2*(q : ℂ)^n := by ring
  rw [h₁, h₂]
  field_simp

theorem awMomentBasis_mul_eigenvalue {q : ℝ} (hq : q ≠ 0) (hq₁ : q ≠ 1)
    {R : BoundaryRoots} (hA : R.A ≠ 0)
    (t z : ℂ) (hz : z ≠ 0) (ht : (R.A : ℂ)*R.B*t^2 ∉ qCollision q) (n : ℕ) :
    awEigenvalue t z * awMomentBasis q R t z n =
      (1 - (q : ℂ)) * (awMomentLetter q R false (awMomentBasis q R t z) n +
        t^2 * awMomentLetter q R true (awMomentBasis q R t z) n) := by
  let x := awMomentCoordinate q R n
  let f := awMomentBasis q R t z
  have hx : x ≠ 0 := awMomentCoordinate_ne_zero hq hA n
  have hc : 1 - (q : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hq₁).symm
  have hrec := awMomentBasis_succ_mul hq R t z ht n
  change (1 - x * (R.B : ℂ) * t^2) * f (n+1) =
    (1 - x * t * z) * (1 - x * t / z) * f n at hrec
  symm
  calc
    _ = (1 + x⁻¹ + t^2 * (1+x)) * f n -
        ((1 - x * (R.B : ℂ) * t^2) * f (n+1)) / x := by
      change (1-(q : ℂ)) * (((1 + x⁻¹) * f n - x⁻¹ * f (n+1))/(1-(q : ℂ)) +
        t^2 * (((1+x)*f n + (R.B : ℂ)*f (n+1))/(1-(q : ℂ)))) = _
      field_simp
      ring
    _ = _ := by rw [hrec, awEigenvalue]; field_simp; ring

theorem awMomentLetter_dehp {q : ℝ} (hq : q ≠ 0) (hq₁ : q ≠ 1)
    {R : BoundaryRoots} (hA : R.A ≠ 0) (f : ℕ → ℂ) (n : ℕ) :
    awMomentLetter q R false (awMomentLetter q R true f) n -
      (q : ℂ) * awMomentLetter q R true (awMomentLetter q R false f) n =
      awMomentLetter q R true f n + awMomentLetter q R false f n := by
  have hx := awMomentCoordinate_ne_zero hq hA n
  have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
  have hc : 1 - (q : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hq₁).symm
  simp only [awMomentLetter, Bool.false_eq_true, ite_false, ite_true, awMomentCoordinate_succ]
  field_simp
  ring

noncomputable def awMomentTiltOperator (q : ℝ) (R : BoundaryRoots) (t : ℂ)
    (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  let x := awMomentCoordinate q R n
  (1 + x⁻¹ + t^2 * (1+x)) * f n + ((R.B : ℂ) * t^2 - x⁻¹) * f (n+1)

theorem awMomentTiltOperator_apply {q : ℝ} (hq₁ : q ≠ 1) (R : BoundaryRoots)
    (t : ℂ) (f : ℕ → ℂ) (n : ℕ) :
    awMomentTiltOperator q R t f n = (1 - (q : ℂ)) *
      (awMomentLetter q R false f n + t^2 * awMomentLetter q R true f n) := by
  have hc : 1 - (q : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hq₁).symm
  simp only [awMomentTiltOperator, awMomentLetter, Bool.false_eq_true, ite_false, ite_true]
  field_simp
  ring

theorem awMomentTiltOperator_basis {q : ℝ} (hq : q ≠ 0) (hq₁ : q ≠ 1)
    {R : BoundaryRoots} (hA : R.A ≠ 0) (t z : ℂ) (hz : z ≠ 0)
    (ht : (R.A : ℂ)*R.B*t^2 ∉ qCollision q) (n : ℕ) :
    awMomentTiltOperator q R t (awMomentBasis q R t z) n =
      awEigenvalue t z * awMomentBasis q R t z n := by
  rw [awMomentTiltOperator_apply hq₁]
  exact (awMomentBasis_mul_eigenvalue hq hq₁ hA t z hz ht n).symm

noncomputable def awMomentBoundary (q : ℝ) (R : BoundaryRoots) (n : ℕ) : ℂ :=
  TauCeti.qPochhammer ((R.A : ℂ)*R.C) (q : ℂ) n *
    TauCeti.qPochhammer ((R.A : ℂ)*R.D) (q : ℂ) n /
    TauCeti.qPochhammer ((R.A : ℂ)*R.B*R.C*R.D) (q : ℂ) n

theorem awMomentBoundary_zero (q : ℝ) (R : BoundaryRoots) :
    awMomentBoundary q R 0 = 1 := by simp [awMomentBoundary]

theorem awMomentBoundary_succ_mul {q : ℝ} (hq : q ≠ 0) (R : BoundaryRoots)
    (hres : (R.A : ℂ)*R.B*R.C*R.D ∉ qCollision q) (n : ℕ) :
    (1 - awMomentCoordinate q R n * R.B * R.C * R.D) * awMomentBoundary q R (n+1) =
      ((1 - awMomentCoordinate q R n * R.C) * (1 - awMomentCoordinate q R n * R.D)) *
        awMomentBoundary q R n := by
  have hden := finitePochhammer_ne_zero_of_not_collision hq hres n
  have hden' := finitePochhammer_ne_zero_of_not_collision hq hres (n+1)
  have hx : (1 - (R.A : ℂ)*R.B*R.C*R.D*(q : ℂ)^n) ≠ 0 := by
    rw [TauCeti.qPochhammer_succ] at hden'
    exact right_ne_zero_of_mul hden'
  unfold awMomentBoundary
  simp only [TauCeti.qPochhammer_succ, awMomentCoordinate]
  have h₁ : (R.A : ℂ) * (q : ℂ)^n * R.B * R.C * R.D =
      (R.A : ℂ) * R.B * R.C * R.D * (q : ℂ)^n := by ring
  rw [h₁]
  field_simp

theorem awMomentLetter_leftBoundary {q : ℝ} (hq : 0 < q) {R : BoundaryRoots}
    (hR : physicalRoots q R) (hA : R.A ≠ 0)
    (hres : (R.A : ℂ)*R.B*R.C*R.D ∉ qCollision q) (n : ℕ) :
    ((rootRates q R).α : ℂ) * awMomentLetter q R false (awMomentBoundary q R) n -
      ((rootRates q R).γ : ℂ) * awMomentLetter q R true (awMomentBoundary q R) n =
        awMomentBoundary q R n := by
  let α := ((rootRates q R).α : ℂ)
  let γ := ((rootRates q R).γ : ℂ)
  let x := awMomentCoordinate q R n
  let f := awMomentBoundary q R
  have hx : x ≠ 0 := awMomentCoordinate_ne_zero hq.ne' hA n
  have hq₁ : 1 - (q : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hR.2.1.ne).symm
  have hC : (1 + (R.C : ℂ)) ≠ 0 := by
    exact_mod_cast (show 1 + R.C ≠ 0 by linarith [hR.2.2.2.1])
  have hD : (1 + (R.D : ℂ)) ≠ 0 := by
    exact_mod_cast (show 1 + R.D ≠ 0 by linarith [hR.2.2.2.2.2.2.1])
  have hα : α * (1 + R.C) * (1 + R.D) = 1 - (q : ℂ) := by
    simp only [α, rootRates, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_one]
    field_simp
  have hγ : γ = -(R.C : ℂ) * R.D * α := by
    simp only [α, γ, rootRates, Complex.ofReal_mul, Complex.ofReal_neg]
  have hrec := awMomentBoundary_succ_mul hq.ne' R hres n
  change α * (((1+x⁻¹)*f n-x⁻¹*f (n+1))/(1-(q : ℂ))) -
    γ * (((1+x)*f n+(R.B : ℂ)*f (n+1))/(1-(q : ℂ))) = f n
  rw [hγ]
  apply (mul_right_cancel₀ hq₁)
  calc
    _ = α * ((1 + x⁻¹ + (R.C : ℂ)*R.D*(1+x))*f n -
        ((1 - x*(R.B : ℂ)*R.C*R.D)*f (n+1)) / x) := by
      field_simp
      ring
    _ = (α * (1 + R.C) * (1 + R.D)) * f n := by
      rw [show (1 - x*(R.B : ℂ)*R.C*R.D)*f (n+1) =
        ((1 - x*(R.C : ℂ))*(1 - x*(R.D : ℂ)))*f n from hrec]
      field_simp
      ring
    _ = _ := by rw [hα, mul_comm]

theorem awMomentLetter_rightBoundary {q : ℝ} {R : BoundaryRoots}
    (hR : physicalRoots q R) (hA : R.A ≠ 0) (f : ℕ → ℂ) :
    ((rootRates q R).β : ℂ) * awMomentLetter q R true f 0 -
      ((rootRates q R).δ : ℂ) * awMomentLetter q R false f 0 = f 0 := by
  have hAc : (R.A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
  have hq₁ : 1 - (q : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hR.2.1.ne).symm
  have hA1 : (1 + (R.A : ℂ)) ≠ 0 := by
    exact_mod_cast (show 1 + R.A ≠ 0 by linarith [hR.2.2.1])
  have hB1 : (1 + (R.B : ℂ)) ≠ 0 := by
    exact_mod_cast (show 1 + R.B ≠ 0 by linarith [hR.2.2.2.2.1])
  simp only [awMomentLetter, awMomentCoordinate, pow_zero, mul_one, Bool.false_eq_true, ite_true,
    ite_false, rootRates, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_neg]
  field_simp
  ring

private noncomputable def awMomentWordOperator (q : ℝ) (R : BoundaryRoots) (w : List Bool)
    (f : ℕ → ℂ) : ℕ → ℂ :=
  w.foldl (fun g b => awMomentLetter q R b g) f

noncomputable def awMomentTiltProduct (q : ℝ) (R : BoundaryRoots) (w : List ℂ)
    (f : ℕ → ℂ) : ℕ → ℂ :=
  w.foldl (fun g t => awMomentTiltOperator q R t g) f

theorem awMomentTiltProduct_replicate (q : ℝ) (R : BoundaryRoots) (t : ℂ)
    (n : ℕ) (f : ℕ → ℂ) :
    awMomentTiltProduct q R (List.replicate n t) f = (awMomentTiltOperator q R t)^[n] f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, Function.iterate_succ_apply]
    exact ih _

noncomputable def awMomentWordWeight (q : ℝ) (R : BoundaryRoots) (w : List Bool) : ℂ :=
  awMomentWordOperator q R w (awMomentBoundary q R) 0

theorem awMomentWordWeight_nil (q : ℝ) (R : BoundaryRoots) : awMomentWordWeight q R [] = 1 :=
  awMomentBoundary_zero q R

private theorem awMomentLetter_linear (q : ℝ) (R : BoundaryRoots) (b : Bool)
    (g h : ℕ → ℂ) (x y : ℂ) :
    awMomentLetter q R b (fun n => x * g n + y * h n) =
      fun n => x * awMomentLetter q R b g n + y * awMomentLetter q R b h n := by
  funext n
  cases b <;> simp only [awMomentLetter, Bool.false_eq_true, ite_false, ite_true] <;> ring

private theorem awMomentWordOperator_linear (q : ℝ) (R : BoundaryRoots) (w : List Bool)
    (g h : ℕ → ℂ) (x y : ℂ) :
    awMomentWordOperator q R w (fun n => x * g n + y * h n) =
      fun n => x * awMomentWordOperator q R w g n + y * awMomentWordOperator q R w h n := by
  induction w generalizing g h with
  | nil => rfl
  | cons b w ih =>
    simp only [awMomentWordOperator, List.foldl_cons] at *
    rw [awMomentLetter_linear]
    exact ih _ _

private theorem awMomentWordOperator_cons (q : ℝ) (R : BoundaryRoots) (b : Bool)
    (w : List Bool) (f : ℕ → ℂ) :
    awMomentWordOperator q R (b :: w) f =
      awMomentWordOperator q R w (awMomentLetter q R b f) := rfl

theorem awMomentTiltProduct_eq_sum {q : ℝ} (hq₁ : q ≠ 1) (R : BoundaryRoots)
    (ts : List ℂ) (f : ℕ → ℂ) (n : ℕ) :
    awMomentTiltProduct q R ts f n = (1 - (q : ℂ))^ts.length *
      ∑ τ : Configuration ts.length, occupationWordFactor ts (List.ofFn τ) *
        awMomentWordOperator q R (List.ofFn τ) f n := by
  classical
  induction ts generalizing f with
  | nil =>
    simp [awMomentTiltProduct, awMomentWordOperator, occupationWordFactor]
  | cons t ts ih =>
    change awMomentTiltProduct q R ts (awMomentTiltOperator q R t f) n = _
    rw [ih, List.length_cons, pow_succ]
    let F (τ : Configuration (ts.length+1)) := occupationWordFactor (t::ts) (List.ofFn τ) *
      awMomentWordOperator q R (List.ofFn τ) f n
    let e := Fin.consEquiv (fun _ : Fin (ts.length+1) => Bool)
    have hF : (∑ τ : Configuration (ts.length+1), F τ) =
        ∑ p : Bool × Configuration ts.length, F (e p) := (e.sum_comp F).symm
    change _ = _ * ∑ τ, F τ
    rw [hF, Fintype.sum_prod_type_right]
    simp only [Fintype.sum_bool, F, e, Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      occupationWordFactor, List.zipWith_cons_cons, List.prod_cons, Bool.false_eq_true, ite_false, ite_true,
      one_mul, awMomentWordOperator_cons]
    let Q := 1 - (q : ℂ)
    have hOp : awMomentTiltOperator q R t f = fun i =>
        Q * awMomentLetter q R false f i + (Q*t^2) * awMomentLetter q R true f i := by
      funext i
      rw [awMomentTiltOperator_apply hq₁]
      dsimp [Q]
      ring
    rw [hOp]
    simp only [awMomentWordOperator_linear, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ _
    dsimp only [Q]
    ring

theorem awMomentTiltProduct_eq_wordWeight {N : ℕ} {q : ℝ} (hq₁ : q ≠ 1)
    (R : BoundaryRoots) (ts : List ℂ) (hlen : ts.length = N) :
    awMomentTiltProduct q R ts (awMomentBoundary q R) 0 = (1 - (q : ℂ))^N *
      ∑ τ : Configuration N, occupationWordFactor ts (List.ofFn τ) *
        awMomentWordWeight q R (List.ofFn τ) := by
  subst N
  exact awMomentTiltProduct_eq_sum hq₁ R ts _ 0

theorem awMomentWordWeight_bulk {q : ℝ} (hq : 0 < q) {R : BoundaryRoots}
    (hR : physicalRoots q R) (hA : R.A ≠ 0) (l r : List Bool) :
    awMomentWordWeight q R (l ++ [true,false] ++ r) -
      (q : ℂ) * awMomentWordWeight q R (l ++ [false,true] ++ r) =
        awMomentWordWeight q R (l ++ [true] ++ r) + awMomentWordWeight q R (l ++ [false] ++ r) := by
  let f := awMomentWordOperator q R l (awMomentBoundary q R)
  have hF := funext (awMomentLetter_dehp hq.ne' hR.2.1.ne hA f)
  have hF' :
      (fun n => 1 * awMomentLetter q R false (awMomentLetter q R true f) n +
        (-(q : ℂ)) * awMomentLetter q R true (awMomentLetter q R false f) n) =
      (fun n => 1 * awMomentLetter q R true f n + 1 * awMomentLetter q R false f n) := by
    simpa only [one_mul, neg_mul, ← sub_eq_add_neg] using hF
  have he :
      awMomentWordOperator q R r (fun n => 1 * awMomentLetter q R false (awMomentLetter q R true f) n +
        (-(q : ℂ)) * awMomentLetter q R true (awMomentLetter q R false f) n) =
      awMomentWordOperator q R r (fun n => 1 * awMomentLetter q R true f n +
        1 * awMomentLetter q R false f n) :=
    congrArg (awMomentWordOperator q R r) hF'
  rw [awMomentWordOperator_linear, awMomentWordOperator_linear] at he
  have h := congrFun he 0
  simpa only [awMomentWordWeight, awMomentWordOperator, List.foldl_append, List.foldl_cons,
    List.foldl_nil, f, one_mul, neg_mul, ← sub_eq_add_neg] using h

theorem awMomentWordWeight_left {q : ℝ} (hq : 0 < q) {R : BoundaryRoots}
    (hR : physicalRoots q R) (hA : R.A ≠ 0)
    (hres : (R.A : ℂ)*R.B*R.C*R.D ∉ qCollision q) (r : List Bool) :
    ((rootRates q R).α : ℂ) * awMomentWordWeight q R (false :: r) -
      ((rootRates q R).γ : ℂ) * awMomentWordWeight q R (true :: r) = awMomentWordWeight q R r := by
  have hF (n : ℕ) :
      ((rootRates q R).α : ℂ) * awMomentLetter q R false (awMomentBoundary q R) n +
        (-((rootRates q R).γ : ℂ)) * awMomentLetter q R true (awMomentBoundary q R) n =
          awMomentBoundary q R n := by
    simpa only [neg_mul, ← sub_eq_add_neg] using awMomentLetter_leftBoundary hq hR hA hres n
  have he : awMomentWordOperator q R r (fun n =>
        ((rootRates q R).α : ℂ) * awMomentLetter q R false (awMomentBoundary q R) n +
          (-((rootRates q R).γ : ℂ)) * awMomentLetter q R true (awMomentBoundary q R) n) =
      awMomentWordOperator q R r (awMomentBoundary q R) :=
    congrArg (awMomentWordOperator q R r) (funext hF)
  rw [awMomentWordOperator_linear] at he
  have h := congrFun he 0
  simpa only [neg_mul, ← sub_eq_add_neg, awMomentWordWeight,
    awMomentWordOperator, List.foldl_cons] using h

theorem awMomentWordWeight_right {q : ℝ} {R : BoundaryRoots} (hR : physicalRoots q R)
    (hA : R.A ≠ 0) (l : List Bool) :
    ((rootRates q R).β : ℂ) * awMomentWordWeight q R (l ++ [true]) -
      ((rootRates q R).δ : ℂ) * awMomentWordWeight q R (l ++ [false]) = awMomentWordWeight q R l := by
  simpa only [awMomentWordWeight, awMomentWordOperator, List.foldl_append,
    List.foldl_cons, List.foldl_nil] using
    awMomentLetter_rightBoundary hR hA (awMomentWordOperator q R l (awMomentBoundary q R))

end KPZJT
