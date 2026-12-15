import KPZJT.Proofs.FiniteAWProjection
import KPZJT.Proofs.FiniteAWPrefix

open Set MeasureTheory
open scoped Topology BigOperators Interval

namespace KPZJT

noncomputable def awSliceProjection {r : ℕ} (q : ℝ) (C : AWFamily r)
    (i : Fin r) (p : Fin i.val → ℝ) (a : Fin 4 → ℂ) (g : ℂ → ℂ) : ℂ :=
  awMomentNormalization q (a 0) (a 1) (a 2) (a 3) *
    ∫ θ in Icc (0 : ℝ) 1, awDerivative C i p θ * awMomentWeight (qPochhammer q) a g (C.γ i p θ)

theorem AWAdmissible.sliceProjection_eq {d : ℕ} {q : ℝ} {R : BoundaryRoots} {t : Fin (d+1) → ℂ}
    {C : AWFamily (d+1)} (hC : AWAdmissible q R t C) (hq : 0 ≤ q) (hq₁ : q < 1)
    (i : Fin (d+1)) (p : Fin i.val → ℝ) (hp : inUnitCube p) {a : Fin 4 → ℂ}
    (ha : awQuartet R t C i p = a) (haReg : awSeparatedQuartet q a)
    {g : ℂ → ℂ} (hg : ∀ z : ℂ, z ≠ 0 → AnalyticAt ℂ g z) (hgM : MeromorphicAt g 0) :
    awSliceProjection q C i p a g = awMomentProjection q a g := by
  subst a
  obtain ⟨_,hc,_,_,_,h₀,hI,hE⟩ := hC.2.2.2.2.1 i p hp
  have hD := hC.trace_disjoint_poles i p hp
  have hOff (z : ℂ) (hz : z ∈ insert 0
      (awInteriorStrings q (awQuartet R t C i p) ∪ awExteriorStrings q (awQuartet R t C i p))) :
      z ∉ awTrace C i p := fun hh => Set.disjoint_left.mp hD hh hz
  have hIn (z : ℂ) (hz : z ∈ insert 0 (awInteriorStrings q (awQuartet R t C i p))) :
      TauCeti.Contour.windingNumber (C.γ i p) 0 1 z = 1 := by
    rcases hz with rfl | hz
    · exact (hC.winding_eq_tauCeti i p hp (hOff 0 (Or.inl rfl))).symm.trans h₀
    · exact (hC.winding_eq_tauCeti i p hp (hOff z (Or.inr (Or.inl hz)))).symm.trans (hI z hz)
  have hOut (z : ℂ) (hz : z ∈ awExteriorStrings q (awQuartet R t C i p)) :
      TauCeti.Contour.windingNumber (C.γ i p) 0 1 z = 0 :=
    (hC.winding_eq_tauCeti i p hp (hOff z (Or.inr (Or.inr hz)))).symm.trans (hE z hz)
  simp only [awSliceProjection, awMomentProjection, aw_sliceIntegral_eq_intervalIntegral]
  rw [awContinuedMoment_eq_curveIntegral hq hq₁ haReg hg hgM
    (hC.isPiecewiseC1On i p hp) hc hD hIn hOut]

theorem awMomentProjection_basis_initial {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) (R : BoundaryRoots)
    (t : ℂ) (ht : t ≠ 0)
    (ha : awSeparatedQuartet q ![(R.A : ℂ)*t,(R.B : ℂ)*t,(R.C : ℂ)/t,(R.D : ℂ)/t])
    (hX : (R.A : ℂ)*R.B*R.C*R.D ∉ qCollision q) (n : ℕ) :
    awMomentProjection q ![(R.A : ℂ)*t,(R.B : ℂ)*t,(R.C : ℂ)/t,(R.D : ℂ)/t]
      (fun z => awMomentBasis q R t z n) = awMomentBoundary q R n := by
  have he : (R.A : ℂ)*t*((R.B : ℂ)*t)*((R.C : ℂ)/t)*((R.D : ℂ)/t) =
      (R.A : ℂ)*R.B*R.C*R.D := by field_simp
  rw [awMomentProjection_basis hq hq₁ R t _ _ ha (he.symm ▸ hX), awMomentBoundary]
  rw [show (R.A : ℂ)*t*((R.C : ℂ)/t) = (R.A : ℂ)*R.C by field_simp,
    show (R.A : ℂ)*t*((R.D : ℂ)/t) = (R.A : ℂ)*R.D by field_simp, he]

theorem awMomentProjection_basis_transition {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (R : BoundaryRoots) (s t x : ℂ) (ht : t ≠ 0) (hx : x ≠ 0)
    (ha : awSeparatedQuartet q ![(R.A : ℂ)*t,(R.B : ℂ)*t,s*x/t,s/(t*x)])
    (hX : (R.A : ℂ)*R.B*s^2 ∉ qCollision q) (n : ℕ) :
    awMomentProjection q ![(R.A : ℂ)*t,(R.B : ℂ)*t,s*x/t,s/(t*x)]
      (fun z => awMomentBasis q R t z n) = awMomentBasis q R s x n := by
  have he : (R.A : ℂ)*t*((R.B : ℂ)*t)*(s*x/t)*(s/(t*x)) =
      (R.A : ℂ)*R.B*s^2 := by field_simp
  rw [awMomentProjection_basis hq hq₁ R t _ _ ha (he.symm ▸ hX), awMomentBasis]
  rw [show (R.A : ℂ)*t*(s*x/t) = (R.A : ℂ)*s*x by field_simp,
    show (R.A : ℂ)*t*(s/(t*x)) = (R.A : ℂ)*s/x by field_simp, he]

theorem awMomentBasis_analyticAt (q : ℝ) (R : BoundaryRoots) (t : ℂ) (n : ℕ) {z : ℂ}
    (hz : z ≠ 0) : AnalyticAt ℂ (fun z => awMomentBasis q R t z n) z :=
  (awShiftFactor_analyticAt q ((R.A : ℂ)*t) n hz).div_const

theorem awMomentBasis_meromorphicAt_zero (q : ℝ) (R : BoundaryRoots) (t : ℂ) (n : ℕ) :
    MeromorphicAt (fun z => awMomentBasis q R t z n) 0 :=
  (awShiftFactor_meromorphicAt q ((R.A : ℂ)*t) n).fun_div (MeromorphicAt.const _ _)

theorem awEigenvalue_analyticAt {t z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (awEigenvalue t) z := by unfold awEigenvalue; fun_prop

theorem awEigenvalue_meromorphicAt_zero (t : ℂ) : MeromorphicAt (awEigenvalue t) 0 := by
  unfold awEigenvalue
  fun_prop

theorem awMomentProjection_tiltOperator {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (a : Fin 4 → ℂ) (ha : awSeparatedQuartet q a)
    (R : BoundaryRoots) (t : ℂ) {F : ℂ → ℕ → ℂ}
    (hF : ∀ n, ContinuousOn (fun z => F z n) ({0}ᶜ : Set ℂ)) (n : ℕ) :
    awMomentProjection q a (fun z => awMomentTiltOperator q R t (F z) n) =
      awMomentTiltOperator q R t (fun n => awMomentProjection q a (fun z => F z n)) n := by
  unfold awMomentTiltOperator
  exact awMomentProjection_linear hq hq₁ a ha _ _ (hF n) (hF (n+1))

theorem awMomentProjection_eigenvalue_pow_basis {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (a : Fin 4 → ℂ) (ha : awSeparatedQuartet q a) {R : BoundaryRoots} (hA : R.A ≠ 0) (t : ℂ)
    (ht : (R.A : ℂ)*R.B*t^2 ∉ qCollision q) (m n : ℕ) :
    awMomentProjection q a (fun z => awEigenvalue t z ^ m * awMomentBasis q R t z n) =
      (awMomentTiltOperator q R t)^[m] (fun n =>
        awMomentProjection q a (fun z => awMomentBasis q R t z n)) n := by
  have hΛ : ContinuousOn (awEigenvalue t) ({0}ᶜ : Set ℂ) :=
    fun z hz => (awEigenvalue_analyticAt hz).continuousAt.continuousWithinAt
  have hΦ (n : ℕ) : ContinuousOn (fun z => awMomentBasis q R t z n) ({0}ᶜ : Set ℂ) :=
    fun z hz => (awMomentBasis_analyticAt q R t n hz).continuousAt.continuousWithinAt
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    have he : ∀ z ≠ 0, awEigenvalue t z ^ (m+1) * awMomentBasis q R t z n =
      awMomentTiltOperator q R t (fun j => awEigenvalue t z ^ m * awMomentBasis q R t z j) n := by
      intro z hz
      simp only [pow_succ, mul_assoc]
      rw [← awMomentTiltOperator_basis hq.ne' hq₁.ne hA t z hz ht]
      unfold awMomentTiltOperator
      ring
    let f (z : ℂ) := awEigenvalue t z ^ (m+1) * awMomentBasis q R t z n
    let g (z : ℂ) := awMomentTiltOperator q R t (fun j => awEigenvalue t z ^ m * awMomentBasis q R t z j) n
    have hfg : awMomentProjection q a f = awMomentProjection q a g := by
      let hL := exists_aw_loop_of_quartet hq.le hq₁ a ha
      have hd := separates_disjoint_strings hL.choose_spec
      unfold awMomentProjection
      simp only [awContinuedMoment, dite_eq_left hL]
      apply congrArg (awMomentNormalization q (a 0) (a 1) (a 2) (a 3) * ·)
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hθ
      have hz : hL.choose.param θ ≠ 0 := fun h =>
        Set.disjoint_left.mp hd (mem_image_of_mem _ hθ) (Or.inl h)
      simp only [awMomentWeight, f, g, he (hL.choose.param θ) hz]
    rw [show awMomentProjection q a _ = awMomentProjection q a g from hfg,
      awMomentProjection_tiltOperator hq.le hq₁ a ha R t
        (F := fun z j => awEigenvalue t z ^ m * awMomentBasis q R t z j)
        (fun j => (hΛ.pow m).fun_mul (hΦ j)), Function.iterate_succ_apply']
    simp_rw [ih]

end KPZJT
