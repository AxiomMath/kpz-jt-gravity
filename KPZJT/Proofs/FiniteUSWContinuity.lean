import KPZJT.Proofs.FiniteAWPerturbation
import Mathlib.Topology.Instances.Matrix

open Set
open scoped Topology BigOperators

namespace KPZJT

private theorem nonzero_usw_denominator {q : ℝ} {R : BoundaryRoots} (hq : 0 ≤ q) (hq₁ : q < 1)
    (hX : (R.A : ℂ)*R.B*R.C*R.D ∉ qCollision q) (k : ℕ) :
    1 - (R.A*R.B*R.C*R.D)*q^k ≠ 0 := by
  intro h
  have he : (R.A*R.B*R.C*R.D)*q^k = 1 := (sub_eq_zero.mp h).symm
  apply hX
  apply (qPochhammer_eq_zero_iff_mem_qCollision hq hq₁ _).mp
  apply (qPochhammer_eq_zero_iff_factor hq hq₁ _).mpr
  refine ⟨k,?_,by exact_mod_cast he⟩
  by_cases hq₀ : q = 0
  · right
    by_contra hk
    simp only [hq₀,zero_pow hk,mul_zero] at he
    exact zero_ne_one he
  · exact Or.inl hq₀

set_option maxHeartbeats 650000 in
private theorem continuousAt_uswDiagonal_comp {X : Type*} [TopologicalSpace X] {x : X}
    {q a b c d : X → ℝ} (hq : ContinuousAt q x)
    (ha : ContinuousAt a x) (hb : ContinuousAt b x) (hc : ContinuousAt c x) (hd : ContinuousAt d x)
    (hD : ∀ k : ℕ, 1 - a x*b x*c x*d x*(q x)^k ≠ 0) (j : ℕ) :
    ContinuousAt (fun y => uswDiagonal (q y) (a y) (b y) (c y) (d y) j) x := by
  let F (k : ℕ) (y : X) := 1 - a y*b y*c y*d y*(q y)^k
  have hF (k : ℕ) : ContinuousAt (F k) x := by unfold F; fun_prop
  have hF₀ : ContinuousAt (fun y => 1 - a y*b y*c y*d y) x := by
    simpa only [F,pow_zero,mul_one] using hF 0
  have hn₀ : 1 - a x*b x*c x*d x ≠ 0 := by simpa only [pow_zero,mul_one] using hD 0
  cases j with
  | zero =>
    unfold uswDiagonal
    simp only [ite_true]
    exact (show ContinuousAt (fun y => a y+b y-a y*b y*(c y+d y)) x from by fun_prop).div hF₀ hn₀
  | succ j =>
    let k := j+1
    let P (y : X) := a y*b y*c y*d y
    have hP : ContinuousAt P x := (ha.mul hb |>.mul hc).mul hd
    let U (y : X) := q y^(k-1) * ((1+P y*q y^(2*k-1))*(q y*(a y+b y)+a y*b y*(c y+d y)) -
      q y^(k-1)*(1+q y)*(P y*(a y+b y)+q y*a y*b y*(c y+d y)))
    have hU : ContinuousAt U x := by unfold U; fun_prop
    have hk : k ≠ 0 := Nat.succ_ne_zero j
    have he (y : X) : uswDiagonal (q y) (a y) (b y) (c y) (d y) (j+1) =
        U y / (F (2*k-2) y * F (2*k) y) := by
      unfold uswDiagonal
      rw [ite_eq_right (Nat.succ_ne_zero _)]
      rw [div_mul_eq_mul_div]
    simp_rw [he]
    exact hU.div ((hF _).mul (hF _)) (mul_ne_zero (hD _) (hD _))

set_option maxHeartbeats 900000 in
theorem continuousAt_uswMatrixElement_withA {N d : ℕ} {q : ℝ} {R : BoundaryRoots}
    (hq : 0 ≤ q) (hq₁ : q < 1) (hX : (R.A : ℂ)*R.B*R.C*R.D ∉ qCollision q)
    (m : Fin d → ℕ) (t : Fin d → ℂ) :
    ContinuousAt (fun p : ℝ × ℝ => uswMatrixElement N p.1 (awRootsWithA R p.2) m t)
      (q,R.A) := by
  let x := (q,R.A)
  let Y (p : ℝ × ℝ) : ℝ := p.2 * R.B * R.C * R.D
  let G (k : ℕ) (p : ℝ × ℝ) := 1 - Y p * p.1^k
  have hY : ContinuousAt Y x := by unfold Y; fun_prop
  have hG (k : ℕ) : ContinuousAt (G k) x := by unfold G; fun_prop
  have hGn (k : ℕ) : G k x ≠ 0 := nonzero_usw_denominator hq hq₁ hX k
  have hG₀ : ContinuousAt (fun p => 1 - Y p) x := by simpa only [G,pow_zero,mul_one] using hG 0
  have hGn₀ : 1 - Y x ≠ 0 := by simpa only [G,pow_zero,mul_one] using hGn 0
  have hDs (j : ℕ) : ContinuousAt (fun p : ℝ × ℝ => uswDiagonal p.1 p.2 R.B R.C R.D j) x :=
    continuousAt_uswDiagonal_comp continuous_fst.continuousAt continuous_snd.continuousAt
      continuousAt_const continuousAt_const continuousAt_const hGn j
  have hEs (j : ℕ) : ContinuousAt (fun p : ℝ × ℝ => uswDiagonal p.1 R.C R.D p.2 R.B j) x :=
    continuousAt_uswDiagonal_comp continuous_fst.continuousAt continuousAt_const continuousAt_const
      continuous_snd.continuousAt continuousAt_const (fun k => by
        have he : R.C*R.D*x.2*R.B = Y x := by unfold Y; ring
        rw [he]
        exact hGn k) j
  have hAs (j : ℕ) : ContinuousAt (fun p : ℝ × ℝ => uswA p.1 (awRootsWithA R p.2) j) x := by
    cases j
    · change ContinuousAt (fun p => (1 - Y p)⁻¹) x
      exact hG₀.inv₀ hGn₀
    · unfold uswA
      simp only [Nat.succ_ne_zero,ite_false,awRootsWithA]
      exact (hG _).div ((hG _).mul (hG _)) (mul_ne_zero (hGn _) (hGn _))
  have hBs (j : ℕ) : ContinuousAt (fun p : ℝ × ℝ => uswB p.1 (awRootsWithA R p.2) j) x := by
    let U (p : ℝ × ℝ) := (1-p.1^(j+1)) * (1-p.2*R.C*p.1^j) * (1-p.2*R.D*p.1^j) *
      (1-R.B*R.C*p.1^j) * (1-R.B*R.D*p.1^j)
    have hU : ContinuousAt U x := by unfold U; fun_prop
    change ContinuousAt (fun p : ℝ × ℝ => U p / (G (2*j) p * G (2*j+1) p)) x
    exact hU.div ((hG _).mul (hG _)) (mul_ne_zero (hGn _) (hGn _))
  have hD (j k : ℕ) : ContinuousAt (fun p : ℝ × ℝ => uswD p.1 (awRootsWithA R p.2) j k) x := by
    let U (p : ℝ × ℝ) := if j = k then 1 + uswDiagonal p.1 p.2 R.B R.C R.D j
      else if j = k+1 then -p.2 * R.B * p.1^k * uswA p.1 (awRootsWithA R p.2) k
      else if k = j+1 then uswB p.1 (awRootsWithA R p.2) j else 0
    have hU : ContinuousAt U x := by
      unfold U
      by_cases h₁ : j = k
      · simp only [ite_eq_left h₁]
        exact continuousAt_const.add (hDs j)
      · simp only [ite_eq_right h₁]
        by_cases h₂ : j = k+1
        · simp only [ite_eq_left h₂]
          exact ((continuous_snd.continuousAt.neg.mul continuousAt_const).mul
            (continuous_fst.continuousAt.pow _)).mul (hAs k)
        · simp only [ite_eq_right h₂]
          by_cases h₃ : k = j+1
          · simpa only [ite_eq_left h₃] using hBs j
          · simp only [ite_eq_right h₃]
            exact continuousAt_const
    exact Complex.continuous_ofReal.continuousAt.comp
      (hU.div (continuousAt_const.sub continuous_fst.continuousAt) (sub_ne_zero.mpr hq₁.ne'))
  have hE (j k : ℕ) : ContinuousAt (fun p : ℝ × ℝ => uswE p.1 (awRootsWithA R p.2) j k) x := by
    let U (p : ℝ × ℝ) := if j = k then 1 + uswDiagonal p.1 R.C R.D p.2 R.B j
      else if j = k+1 then uswA p.1 (awRootsWithA R p.2) k
      else if k = j+1 then -R.C * R.D * p.1^j * uswB p.1 (awRootsWithA R p.2) j else 0
    have hU : ContinuousAt U x := by
      unfold U
      by_cases h₁ : j = k
      · simp only [ite_eq_left h₁]
        exact continuousAt_const.add (hEs j)
      · simp only [ite_eq_right h₁]
        by_cases h₂ : j = k+1
        · simp only [ite_eq_left h₂]
          exact hAs k
        · simp only [ite_eq_right h₂]
          by_cases h₃ : k = j+1
          · simp only [ite_eq_left h₃]
            exact (continuousAt_const.mul (continuous_fst.continuousAt.pow _)).mul (hBs j)
          · simp only [ite_eq_right h₃]
            exact continuousAt_const
    exact Complex.continuous_ofReal.continuousAt.comp
      (hU.div (continuousAt_const.sub continuous_fst.continuousAt) (sub_ne_zero.mpr hq₁.ne'))
  let f (i : Fin d) (p : ℝ × ℝ) : Matrix (Fin (N+1)) (Fin (N+1)) ℂ :=
    (Matrix.of fun (j k : Fin (N+1)) => uswE p.1 (awRootsWithA R p.2) j.val k.val +
      t i ^ 2 * uswD p.1 (awRootsWithA R p.2) j.val k.val) ^ m i
  have hf (i : Fin d) : ContinuousAt (f i) x := by
    apply ContinuousAt.pow
    exact continuousAt_pi.mpr fun j => continuousAt_pi.mpr fun k =>
      (hE j.val k.val).add (continuousAt_const.mul (hD j.val k.val))
  have hList (l : List (Fin d)) : ContinuousAt (fun p => (l.map fun i => f i p).prod) x := by
    induction l with
    | nil => exact continuousAt_const
    | cons i l ih =>
      simp only [List.map_cons,List.prod_cons]
      exact (hf i).mul ih
  have he (p : ℝ × ℝ) : List.ofFn (fun i => f i p) = (List.finRange d).map (fun i => f i p) := by
    simp [List.finRange, List.map_ofFn, Function.comp_def]
  change ContinuousAt (fun p : ℝ × ℝ => (List.ofFn (fun i => f i p)).prod 0 0) x
  simp_rw [he]
  exact continuousAt_pi.mp (continuousAt_pi.mp (hList (List.finRange d)) 0) 0

end KPZJT
