import KPZJT.Proofs.GeometryProjectiveGroup

noncomputable section

open Set
open scoped ComplexConjugate

namespace KPZJT.Geometry

private def matrixAlpha (a b c d : ℝ) : ℂ := ⟨(a+d)/2, (b-c)/2⟩

private def matrixBeta (a b c d : ℝ) : ℂ := ⟨(d-a)/2, (b+c)/2⟩

private theorem matrix_normSq_difference (a b c d : ℝ) :
    Complex.normSq (matrixAlpha a b c d) - Complex.normSq (matrixBeta a b c d) = a*d-b*c := by
  simp only [Complex.normSq_apply, matrixAlpha, matrixBeta]
  ring

private theorem matrixAlpha_ne_zero {a b c d : ℝ} (hd : a*d-b*c = 1) :
    matrixAlpha a b c d ≠ 0 := by
  intro h
  have hdet := matrix_normSq_difference a b c d
  rw [h, map_zero, hd] at hdet
  linarith [Complex.normSq_nonneg (matrixBeta a b c d)]

private theorem matrixBeta_div_alpha_norm {a b c d : ℝ} (hd : a*d-b*c = 1) :
    ‖-(matrixBeta a b c d / matrixAlpha a b c d)‖ < 1 := by
  have hdet := matrix_normSq_difference a b c d
  rw [hd, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hdet
  have hlt : ‖matrixBeta a b c d‖ < ‖matrixAlpha a b c d‖ := by
    by_contra! h
    linarith [pow_le_pow_left₀ (norm_nonneg (matrixAlpha a b c d)) h (2 : ℕ)]
  rw [norm_neg, norm_div, div_lt_one (norm_pos_iff.mpr (matrixAlpha_ne_zero hd))]
  exact hlt

def projectiveOfMatrix (a b c d : ℝ) (hd : a*d-b*c = 1) : ProjectiveGroup :=
  let α := matrixAlpha a b c d
  let β := matrixBeta a b c d
  (⟨-(β/α), matrixBeta_div_alpha_norm hd⟩,
    ((Complex.arg (α/star α)/(2*Real.pi) : ℝ) : UnitCircle))

private theorem arg_coe_of_norm_one {r : ℂ} (hr : ‖r‖ = 1) :
    ((AddCircle.toCircle ((Complex.arg r/(2*Real.pi) : ℝ) : UnitCircle)) : ℂ) = r := by
  rw [addCircle_exp, show 2*Real.pi*(Complex.arg r/(2*Real.pi)) = Complex.arg r by
    field_simp [Real.pi_ne_zero]]
  have h := Complex.norm_mul_exp_arg_mul_I r
  rwa [hr, Complex.ofReal_one, one_mul] at h

private theorem projectiveOfMatrix_rotation {a b c d : ℝ} (hd : a*d-b*c = 1) :
    ((projectiveOfMatrix a b c d hd).2.toCircle : ℂ) =
      matrixAlpha a b c d / star (matrixAlpha a b c d) := by
  apply arg_coe_of_norm_one
  rw [norm_div, norm_star, div_self (norm_ne_zero_iff.mpr (matrixAlpha_ne_zero hd))]

private def phase (x : ℝ) : ℂ := ⟨Real.cos x, Real.sin x⟩

private theorem phase_re (x : ℝ) : (phase x).re = Real.cos x := rfl

private theorem phase_im (x : ℝ) : (phase x).im = Real.sin x := rfl

private theorem phase_exp (x : ℝ) : phase x = Complex.exp ((x : ℂ)*Complex.I) := by
  apply Complex.ext <;> simp [Complex.exp_mul_I, phase, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.mul_re, Complex.mul_im]

private theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  rw [phase_exp, Complex.norm_exp, Complex.mul_re]
  simp

private theorem phase_mul_star (x : ℝ) : phase x * star (phase x) = 1 := by
  rw [Complex.star_def, Complex.mul_conj', phase_norm, Complex.ofReal_one, one_pow]

private theorem phase_sq (x : ℝ) :
    phase x ^ 2 = Complex.exp ((↑(2*x) : ℂ)*Complex.I) := by
  rw [phase_exp, pow_two, ← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem phase_sq_eq_circle (t : ℝ) :
    phase (Real.pi*t)^2 = (AddCircle.toCircle (t : UnitCircle) : ℂ) := by
  rw [phase_sq, addCircle_exp]
  push_cast
  congr 1
  ring

private def liftedMatrixValue (a b c d t : ℝ) : ℂ :=
  ⟨c * Real.sin (Real.pi*t) + d * Real.cos (Real.pi*t),
   a * Real.sin (Real.pi*t) + b * Real.cos (Real.pi*t)⟩

private theorem liftedMatrixValue_eq (a b c d t : ℝ) :
    liftedMatrixValue a b c d t = matrixAlpha a b c d * phase (Real.pi*t) +
      matrixBeta a b c d * star (phase (Real.pi*t)) := by
  apply Complex.ext <;> simp only [liftedMatrixValue, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, matrixAlpha, matrixBeta, phase] <;> ring

private theorem liftedMatrixValue_ne_zero {a b c d : ℝ} (hd : a*d-b*c = 1) (t : ℝ) :
    liftedMatrixValue a b c d t ≠ 0 := by
  intro hz
  have hRe := congrArg Complex.re hz
  have hIm := congrArg Complex.im hz
  change c*Real.sin (Real.pi*t)+d*Real.cos (Real.pi*t) = 0 at hRe
  change a*Real.sin (Real.pi*t)+b*Real.cos (Real.pi*t) = 0 at hIm
  have hsin : Real.sin (Real.pi*t) = 0 := by
    linear_combination d*hIm - b*hRe - Real.sin (Real.pi*t)*hd
  have hcos : Real.cos (Real.pi*t) = 0 := by
    linear_combination a*hRe - c*hIm - Real.cos (Real.pi*t)*hd
  simpa [hsin,hcos] using Real.sin_sq_add_cos_sq (Real.pi*t)

private theorem phase_sq_eq_ratio_iff {x : ℝ} {v : ℂ} (hv : v ≠ 0) :
    phase x ^ 2 = v/star v ↔ Real.sin x * v.re = Real.cos x * v.im := by
  let p := phase x
  have hp : p*star p = 1 := phase_mul_star x
  have hinv : star p*p = 1 := by rw [mul_comm, hp]
  have h₀ : p^2*star v = v ↔ p*star v = star p*v := by
    constructor
    · intro h
      have he : star p * (p^2*star v) = star p*v := congrArg (star p * ·) h
      rwa [pow_two, ← mul_assoc, ← mul_assoc, hinv, one_mul] at he
    · intro h
      have he : p*(p*star v) = p*(star p*v) := congrArg (p*·) h
      rwa [← mul_assoc, ← mul_assoc, hp, one_mul, ← pow_two] at he
  rw [eq_div_iff (star_ne_zero.mpr hv), h₀]
  constructor
  · intro h
    have hIm := congrArg Complex.im h
    change (p*star v).im = (star p*v).im at hIm
    simp only [p,Complex.star_def,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      phase_im,phase_re] at hIm
    linarith
  · intro h
    apply Complex.ext
    · simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    · simp only [p,Complex.star_def,Complex.mul_im,Complex.conj_re,Complex.conj_im,
        phase_im,phase_re]
      linarith

set_option maxHeartbeats 900000 in
private theorem projectiveMap_matrix {a b c d : ℝ} (hd : a*d-b*c = 1) (t : ℝ) :
    projectiveMap (projectiveOfMatrix a b c d hd) (AddCircle.toCircle (t : UnitCircle) : ℂ) =
      liftedMatrixValue a b c d t / star (liftedMatrixValue a b c d t) := by
  let α := matrixAlpha a b c d
  let β := matrixBeta a b c d
  let p := phase (Real.pi*t)
  let v := liftedMatrixValue a b c d t
  have hα : α ≠ 0 := matrixAlpha_ne_zero hd
  have hαstar : star α ≠ 0 := star_ne_zero.mpr hα
  have hp : star p*p = 1 := (mul_comm _ _).trans (phase_mul_star _)
  have hv : v = α*p+β*star p := liftedMatrixValue_eq a b c d t
  have hSp : star v = star α*star p+star β*p := by
    rw [hv, star_add, star_mul, star_mul, star_star, mul_comm (star α), mul_comm (star β)]
  have hnum : α*(p^2-(-(β/α))) = v*p := by
    rw [hv, add_mul, mul_assoc, mul_assoc, hp, mul_one, ← pow_two, sub_neg_eq_add, mul_add]
    congr 1
    exact mul_div_cancel₀ _ hα
  have hden : star α*(1-star (-(β/α))*p^2) = star v*p := by
    rw [hSp, add_mul, mul_assoc, hp, mul_one, mul_assoc, ← pow_two, star_neg]
    change star α * (1 - -((starRingEnd ℂ) (β/α)) * p^2) = _
    rw [map_div₀]
    change star α * (1 - -(star β/star α) * p^2) = _
    rw [neg_mul, sub_neg_eq_add, mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ hαstar]
  unfold projectiveMap
  change (((projectiveOfMatrix a b c d hd).2.toCircle : ℂ) *
    ((AddCircle.toCircle (t : UnitCircle) : ℂ) - (-(β/α))) /
      (1-star (-(β/α))*(AddCircle.toCircle (t : UnitCircle) : ℂ))) = v/star v
  rw [projectiveOfMatrix_rotation hd, ← phase_sq_eq_circle]
  change (α/star α)*(p^2 - (-(β/α)))/(1-star (-(β/α))*p^2) = v/star v
  have hrewrite : (α/star α)*(p^2 - (-(β/α))) = α*(p^2 - (-(β/α)))/star α := by ring
  have hp₀ : p ≠ 0 := norm_ne_zero_iff.mp ((phase_norm _).symm ▸ one_ne_zero)
  rw [hrewrite, div_div, hnum, hden, mul_div_mul_right _ _ hp₀]

theorem projectiveOfMatrix_represents {a b c d : ℝ} (hd : a*d-b*c = 1) :
    RepresentsProjectiveMatrix (projectiveOfMatrix a b c d hd) a b c d := by
  refine ⟨hd,fun t => ?_⟩
  change Real.sin (Real.pi * projectiveLift (projectiveOfMatrix a b c d hd) t) *
    (liftedMatrixValue a b c d t).re =
    Real.cos (Real.pi * projectiveLift (projectiveOfMatrix a b c d hd) t) *
    (liftedMatrixValue a b c d t).im
  apply (phase_sq_eq_ratio_iff (liftedMatrixValue_ne_zero hd t)).mp
  rw [phase_sq_eq_circle, projectiveLift_coe, projectivePoint_formula, projectiveMap_matrix hd]

theorem projectivePoint_eq_of_represents {g h : ProjectiveGroup} {a b c d : ℝ}
    (hg : RepresentsProjectiveMatrix g a b c d) (hh : RepresentsProjectiveMatrix h a b c d)
    (x : UnitCircle) : projectivePoint g x = projectivePoint h x := by
  obtain ⟨t,rfl⟩ := Quotient.exists_rep x
  have hArg (k : ProjectiveGroup) (hk : RepresentsProjectiveMatrix k a b c d) :
      ((projectivePoint k (t : UnitCircle)).toCircle : ℂ) =
        liftedMatrixValue a b c d t / star (liftedMatrixValue a b c d t) := by
    rw [← projectiveLift_coe, ← phase_sq_eq_circle]
    exact (phase_sq_eq_ratio_iff (liftedMatrixValue_ne_zero hk.1 t)).mpr (hk.2 t)
  apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  exact (hArg g hg).trans (hArg h hh).symm

theorem circle_markers_distinct :
    let q := ((firstCircleMarker : ℝ) : UnitCircle)
    let r := ((secondCircleMarker : ℝ) : UnitCircle)
    0 ≠ q ∧ (0 : UnitCircle) ≠ r ∧ q ≠ r := by
  have hinj (x y : ℝ) (hx : x ∈ Ico (0 : ℝ) (0+1)) (hy : y ∈ Ico (0 : ℝ) (0+1))
      (hxy : x ≠ y) : (x : UnitCircle) ≠ (y : UnitCircle) :=
    hxy ∘ (AddCircle.coe_eq_coe_iff_of_mem_Ico hx hy).mp
  have h₀ : (0 : ℝ) ∈ Ico 0 (0+1) := by norm_num
  have h₁ : ((1/3 : ℝ)) ∈ Ico 0 (0+1) := by norm_num
  have h₂ : ((2/3 : ℝ)) ∈ Ico 0 (0+1) := by norm_num
  change ((0 : ℝ) : UnitCircle) ≠ ((1/3 : ℝ) : UnitCircle) ∧
    ((0 : ℝ) : UnitCircle) ≠ ((2/3 : ℝ) : UnitCircle) ∧
    ((1/3 : ℝ) : UnitCircle) ≠ ((2/3 : ℝ) : UnitCircle)
  exact ⟨hinj _ _ h₀ h₁ (by norm_num), hinj _ _ h₀ h₂ (by norm_num), hinj _ _ h₁ h₂ (by norm_num)⟩

theorem existsUnique_projectiveOfMatrix {a b c d : ℝ} (hd : a*d-b*c = 1) :
    ∃! g, RepresentsProjectiveMatrix g a b c d := by
  refine ⟨projectiveOfMatrix a b c d hd, projectiveOfMatrix_represents hd, ?_⟩
  intro g hg
  obtain ⟨h₁,h₂,h₃⟩ := circle_markers_distinct
  exact projectiveGroup_eq_of_three_points h₁ h₂ h₃
    (projectivePoint_eq_of_represents hg (projectiveOfMatrix_represents hd) _)
    (projectivePoint_eq_of_represents hg (projectiveOfMatrix_represents hd) _)
    (projectivePoint_eq_of_represents hg (projectiveOfMatrix_represents hd) _)

set_option maxHeartbeats 900000 in
theorem projectiveGroup_representsMatrix (g : ProjectiveGroup) :
    ∃ a b c d, RepresentsProjectiveMatrix g a b c d := by
  let z := g.1.val
  let r : ℂ := g.2.toCircle
  let w := phase (Complex.arg r/2)
  let s := (Real.sqrt (1-‖z‖^2))⁻¹
  let α : ℂ := (s : ℂ)*w
  let β : ℂ := -(α*z)
  let a := α.re-β.re
  let d := α.re+β.re
  let b := α.im+β.im
  let c := β.im-α.im
  have hw : w*star w = 1 := phase_mul_star _
  have hr' := Complex.norm_mul_exp_arg_mul_I r
  rw [show ‖r‖ = 1 from Circle.norm_coe _, Complex.ofReal_one, one_mul] at hr'
  have hr : w^2 = r := by
    simpa only [w,phase_sq,show 2*(Complex.arg r/2) = Complex.arg r by ring] using hr'
  have hz : ‖z‖^2 < 1 := by
    simpa only [one_pow] using pow_lt_pow_left₀ g.1.property (norm_nonneg _) (by norm_num : 2 ≠ 0)
  have hs : 0 < s := inv_pos.mpr (Real.sqrt_pos.2 (sub_pos.mpr hz))
  have hs' : s^2 * (1-‖z‖^2) = 1 := by
    dsimp only [s]
    rw [inv_pow, Real.sq_sqrt (sub_nonneg.mpr hz.le), inv_mul_cancel₀ (sub_pos.mpr hz).ne']
  have hα : matrixAlpha a b c d = α := by
    apply Complex.ext <;> simp only [matrixAlpha,a,b,c,d] <;> ring
  have hβ : matrixBeta a b c d = β := by
    apply Complex.ext <;> simp only [matrixBeta,a,b,c,d] <;> ring
  have hNormα : ‖α‖ = s := by
    dsimp only [α]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, phase_norm, mul_one]
  have hNormβ : ‖β‖ = s*‖z‖ := by
    dsimp only [β]
    rw [norm_neg,norm_mul,hNormα]
  have hdet : a*d-b*c = 1 := by
    rw [← matrix_normSq_difference, hα, hβ, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq,hNormα,hNormβ,mul_pow]
    linear_combination hs'
  have hα₀ : α ≠ 0 := hα ▸ matrixAlpha_ne_zero hdet
  have hEq : projectiveOfMatrix a b c d hdet = g := by
    apply Prod.ext
    · apply Subtype.ext
      change -(matrixBeta a b c d / matrixAlpha a b c d) = z
      rw [hα,hβ,neg_div,neg_neg,mul_comm, mul_div_cancel_right₀ _ hα₀]
    · apply AddCircle.injective_toCircle one_ne_zero
      apply Subtype.ext
      rw [projectiveOfMatrix_rotation hdet, hα]
      change α/star α = r
      apply (div_eq_iff (star_ne_zero.mpr hα₀)).mpr
      rw [← hr]
      dsimp only [α]
      rw [star_mul, show star (s : ℂ) = (s : ℂ) from Complex.conj_ofReal s, pow_two]
      change (s : ℂ)*w = w*w*(star w*(s : ℂ))
      calc
        _ = (s : ℂ)*w*(w*star w) := by rw [hw,mul_one]
        _ = _ := by ring
  exact ⟨a,b,c,d,hEq ▸ projectiveOfMatrix_represents hdet⟩

theorem projectivePoint_eq_of_homogeneous {a b c d : ℝ} (hd : a*d-b*c = 1) (t q : ℝ)
    (hq : Real.sin (Real.pi*q) * (c*Real.sin (Real.pi*t)+d*Real.cos (Real.pi*t)) =
      Real.cos (Real.pi*q) * (a*Real.sin (Real.pi*t)+b*Real.cos (Real.pi*t))) :
    projectivePoint (projectiveOfMatrix a b c d hd) (t : UnitCircle) = (q : UnitCircle) := by
  apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  rw [projectivePoint_formula, projectiveMap_matrix hd, ← phase_sq_eq_circle]
  exact (phase_sq_eq_ratio_iff (liftedMatrixValue_ne_zero hd t)).mpr hq |>.symm

set_option maxHeartbeats 900000 in
theorem continuous_projectiveOfMatrix {X : Type*} [TopologicalSpace X]
    {a b c d : X → ℝ} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d)
    (hdet : ∀ x, a x*d x-b x*c x = 1) :
    Continuous (fun x => projectiveOfMatrix (a x) (b x) (c x) (d x) (hdet x)) := by
  let α := fun x => matrixAlpha (a x) (b x) (c x) (d x)
  let β := fun x => matrixBeta (a x) (b x) (c x) (d x)
  have hα : Continuous α := by
    change Continuous (fun x => Complex.mk ((a x+d x)/2) ((b x-c x)/2))
    exact Complex.equivRealProdCLM.symm.continuous.comp₂ ((ha.add hd).div_const 2) ((hb.sub hc).div_const 2)
  have hβ : Continuous β := by
    change Continuous (fun x => Complex.mk ((d x-a x)/2) ((b x+c x)/2))
    exact Complex.equivRealProdCLM.symm.continuous.comp₂ ((hd.sub ha).div_const 2) ((hb.add hc).div_const 2)
  have hα₀ (x : X) : α x ≠ 0 := matrixAlpha_ne_zero (hdet x)
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    change Continuous (fun x => -(β x/α x))
    exact (hβ.div hα hα₀).neg
  · apply continuous_of_toCircle
    change Continuous (fun x => ((projectiveOfMatrix (a x) (b x) (c x) (d x) (hdet x)).2.toCircle : ℂ))
    simp only [projectiveOfMatrix_rotation]
    exact hα.div hα.star (fun x => star_ne_zero.mpr (hα₀ x))

end KPZJT.Geometry
