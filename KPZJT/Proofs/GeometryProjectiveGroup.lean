import KPZJT.Proofs.GeometryProjectiveCalculus

noncomputable section

open Set Filter
open scoped ComplexConjugate Topology

namespace KPZJT.Geometry

private def rotation (g : ProjectiveGroup) : ℂ := g.2.toCircle

private theorem rotation_norm (g : ProjectiveGroup) : ‖rotation g‖ = 1 :=
  Circle.norm_coe _

private theorem rotation_ne_zero (g : ProjectiveGroup) : rotation g ≠ 0 :=
  Circle.coe_ne_zero _

private theorem rotation_mul_star (g : ProjectiveGroup) : rotation g * star (rotation g) = 1 := by
  rw [Complex.star_def, Complex.mul_conj', rotation_norm, Complex.ofReal_one, one_pow]

def projectiveMap (g : ProjectiveGroup) (w : ℂ) : ℂ :=
  rotation g * (w-g.1.val) / (1 - star g.1.val*w)

theorem diskDenominator_ne_zero (g : ProjectiveGroup) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    1 - star g.1.val*w ≠ 0 := by
  have h : ‖star g.1.val*w‖ < 1 := by
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_right (norm_nonneg _) hw).trans_lt g.1.property
  intro hz
  rw [← sub_eq_zero.mp hz, norm_one] at h
  exact (lt_irrefl _ h)

theorem disk_mobius_norm_difference (z w : ℂ) :
    Complex.normSq (1-star z*w) - Complex.normSq (w-z) =
      (1-Complex.normSq z)*(1-Complex.normSq w) := by
  simp only [Complex.normSq_apply, Complex.star_def, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]
  ring

theorem projectiveMap_norm_le_one (g : ProjectiveGroup) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖projectiveMap g w‖ ≤ 1 := by
  have hz : ‖g.1.val‖^2 ≤ 1 := by
    simpa only [one_pow] using (pow_le_pow_left₀ (norm_nonneg _) g.1.property.le (2 : ℕ))
  have hw' : ‖w‖^2 ≤ 1 := by
    simpa only [one_pow] using (pow_le_pow_left₀ (norm_nonneg _) hw (2 : ℕ))
  have h := disk_mobius_norm_difference g.1.val w
  simp only [Complex.normSq_eq_norm_sq] at h
  have hle : ‖w-g.1.val‖^2 ≤ ‖1-star g.1.val*w‖^2 := sub_nonneg.mp
    (h.symm ▸ mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hw'))
  unfold projectiveMap
  rw [norm_div, norm_mul, rotation_norm, one_mul, div_le_one
    (norm_pos_iff.mpr (diskDenominator_ne_zero g hw))]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle

private theorem point_shift_arg (g : ProjectiveGroup) (x : UnitCircle) :
    projectiveAngleShift g x = Complex.arg (projectiveDenominator g x) / Real.pi := by
  let d := projectiveDenominator g x
  have hRe : 0 < d.re := projectiveDenominator_re_pos g x
  change Real.arctan (d.im/d.re) / Real.pi = _
  rw [show Complex.arg d = Real.arctan (d.im/d.re) by
    rw [← Complex.tan_arg]
    exact (Real.arctan_tan (Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hRe))
      (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hRe))).symm]

private theorem exp_arg_sq_inv_eq_star_div (d : ℂ) (hd : d ≠ 0) :
    (Complex.exp ((↑(2*Complex.arg d) : ℂ)*Complex.I))⁻¹ = star d/d := by
  let a := Complex.arg d
  let e := Complex.exp ((a : ℂ)*Complex.I)
  have h := Complex.norm_mul_exp_arg_mul_I d
  change (↑‖d‖ : ℂ)*e = d at h
  have hstar : (↑‖d‖ : ℂ)*e⁻¹ = star d := by
    have he : conj e = e⁻¹ := by
      dsimp only [e]
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.exp_neg]
    simpa only [star_mul, Complex.star_def, Complex.conj_ofReal, he, mul_comm] using
      congrArg star h
  have hExp : Complex.exp ((↑(2*a) : ℂ)*Complex.I) = e^2 := by
    push_cast
    rw [show (2 : ℂ) * (a : ℂ) * Complex.I = (a : ℂ)*Complex.I + (a : ℂ)*Complex.I by ring,
      Complex.exp_add, pow_two]
  change (Complex.exp ((↑(2*a) : ℂ)*Complex.I))⁻¹ = _
  rw [hExp, ← hstar]
  apply (eq_div_iff hd).2
  calc
    (e ^ 2)⁻¹ * d = (e ^ 2)⁻¹ * ((↑‖d‖ : ℂ)*e) := congrArg _ h.symm
    _ = _ := by
      have he : e ≠ 0 := Complex.exp_ne_zero _
      field_simp

theorem projectivePoint_formula (g : ProjectiveGroup) (x : UnitCircle) :
    ((projectivePoint g x).toCircle : ℂ) = projectiveMap g (x.toCircle : ℂ) := by
  let z := g.1.val
  let w : ℂ := x.toCircle
  let d := projectiveDenominator g x
  have hd : d ≠ 0 := projectiveDenominator_ne_zero g x
  have hArg : ((AddCircle.toCircle ((projectiveAngleShift g x : ℝ) : UnitCircle)) : ℂ) =
      Complex.exp ((↑(2*Complex.arg d) : ℂ)*Complex.I) := by
    rw [addCircle_exp, point_shift_arg, show 2*Real.pi*(Complex.arg d/Real.pi) = 2*Complex.arg d by
      field_simp [Real.pi_ne_zero]]
  have hUnit : w * star w = 1 := by
    rw [Complex.star_def, Complex.mul_conj', show ‖w‖ = 1 from Circle.norm_coe _,
      Complex.ofReal_one, one_pow]
  have hNum : w * star d = w-z := by
    change w * star (1-star z*w) = _
    rw [star_sub, star_one, star_mul, star_star, mul_sub, mul_one, ← mul_assoc, hUnit, one_mul]
  unfold projectivePoint
  rw [sub_eq_add_neg, AddCircle.toCircle_add, AddCircle.toCircle_add, AddCircle.toCircle_neg,
    Circle.coe_mul, Circle.coe_mul, Circle.coe_inv, hArg, exp_arg_sq_inv_eq_star_div d hd]
  change rotation g * w * (star d/d) = rotation g * (w-z)/d
  simp only [← mul_div_assoc, mul_assoc, hNum]

private def productNumerator (g h : ProjectiveGroup) : ℂ :=
  rotation h + g.1.val * star h.1.val

private def productDenominator (g h : ProjectiveGroup) : ℂ :=
  1 + star g.1.val * rotation h * h.1.val

private theorem productNumerator_ne_zero (g h : ProjectiveGroup) : productNumerator g h ≠ 0 := by
  have hSmall : ‖g.1.val * star h.1.val‖ < 1 := by
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_right (norm_nonneg _) h.1.property.le).trans_lt g.1.property
  intro hZero
  have he : rotation h = -(g.1.val * star h.1.val) := eq_neg_of_add_eq_zero_left hZero
  have h := congrArg norm he
  rw [rotation_norm, norm_neg] at h
  linarith

private theorem productDenominator_eq (g h : ProjectiveGroup) :
    productDenominator g h = rotation h * star (productNumerator g h) := by
  rw [productDenominator, productNumerator, star_add, star_mul, star_star, mul_add, rotation_mul_star]
  ring

private theorem productDenominator_ne_zero (g h : ProjectiveGroup) :
    productDenominator g h ≠ 0 := by
  rw [productDenominator_eq]
  exact mul_ne_zero (rotation_ne_zero h) (star_ne_zero.mpr (productNumerator_ne_zero g h))

private theorem projectiveProduct_disk (g h : ProjectiveGroup) :
    (projectiveProduct g h).1.val =
      (rotation h * h.1.val+g.1.val)/productNumerator g h := rfl

private theorem projectiveProduct_rotation (g h : ProjectiveGroup) :
    rotation (projectiveProduct g h) =
      rotation g * productNumerator g h / productDenominator g h := by
  let r := rotation g * productNumerator g h / productDenominator g h
  have hr : ‖r‖ = 1 := by
    dsimp only [r]
    rw [productDenominator_eq, norm_div, norm_mul, norm_mul, norm_star, rotation_norm,
      rotation_norm, one_mul, div_self (norm_ne_zero_iff.mpr (productNumerator_ne_zero _ _))]
  change (AddCircle.toCircle ((Complex.arg r / (2*Real.pi) : ℝ) : UnitCircle) : ℂ) = r
  rw [addCircle_exp, show 2*Real.pi*(Complex.arg r/(2*Real.pi)) = Complex.arg r by
    field_simp [Real.pi_ne_zero]]
  have hR := Complex.norm_mul_exp_arg_mul_I r
  rwa [hr, Complex.ofReal_one, one_mul] at hR

private theorem projectiveProduct_star_disk (g h : ProjectiveGroup) :
    star (projectiveProduct g h).1.val =
      (star h.1.val + star g.1.val * rotation h) / productDenominator g h := by
  rw [projectiveProduct_disk]
  change (starRingEnd ℂ) ((rotation h * h.1.val + g.1.val) / productNumerator g h) = _
  rw [map_div₀, map_add, map_mul, productDenominator_eq]
  change (star (rotation h) * star h.1.val + star g.1.val) / star (productNumerator g h) = _
  have he : rotation h * (star h.1.val * star (rotation h) + star g.1.val) =
      star h.1.val + star g.1.val * rotation h := by
    rw [mul_add]
    have hmul : rotation h * (star h.1.val * star (rotation h)) =
        star h.1.val * (rotation h * star (rotation h)) := by ring
    rw [hmul, rotation_mul_star, mul_one, mul_comm (rotation h)]
  rw [← he, mul_div_mul_left _ _ (rotation_ne_zero h), mul_comm (star h.1.val)]

set_option maxHeartbeats 1100000 in
theorem projectiveMap_product (g h : ProjectiveGroup) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    projectiveMap (projectiveProduct g h) w = projectiveMap g (projectiveMap h w) := by
  let z := g.1.val
  let u := h.1.val
  let a := rotation g
  let b := rotation h
  let N := productNumerator g h
  let D := productDenominator g h
  have hN : N ≠ 0 := productNumerator_ne_zero g h
  have hD : D ≠ 0 := productDenominator_ne_zero g h
  have h₁ := diskDenominator_ne_zero h hw
  have h₂ := diskDenominator_ne_zero g (projectiveMap_norm_le_one h hw)
  have h₃ := diskDenominator_ne_zero (projectiveProduct g h) hw
  rw [projectiveProduct_star_disk] at h₃
  unfold projectiveMap at h₂
  unfold projectiveMap
  rw [projectiveProduct_rotation, projectiveProduct_star_disk, projectiveProduct_disk]
  change (a*N/D) * (w-(b*u+z)/N)/(1-(star u+star z*b)/D*w) =
    a*(b*(w-u)/(1-star u*w)-z)/(1-star z*(b*(w-u)/(1-star u*w)))
  change 1-(star u+star z*b)/D*w ≠ 0 at h₃
  change 1-star z*(b*(w-u)/(1-star u*w)) ≠ 0 at h₂
  change 1-star u*w ≠ 0 at h₁
  have hDefN : N = b+z*star u := rfl
  have hDefD : D = 1+star z*b*u := rfl
  let n := N*w-(b*u+z)
  let d := D-(star u+star z*b)*w
  have hn₁ : w-(b*u+z)/N = n/N := by
    apply (eq_div_iff hN).2
    dsimp only [n]
    have hv : (b*u+z)/N*N = b*u+z := div_mul_cancel₀ _ hN
    rw [sub_mul,hv,mul_comm w]
  have hn₂ : b*(w-u)/(1-star u*w)-z = n/(1-star u*w) := by
    apply (eq_div_iff h₁).2
    rw [sub_mul, div_mul_cancel₀ _ h₁]
    dsimp only [n]
    rw [hDefN]
    ring
  have hd₁ : 1-(star u+star z*b)/D*w = d/D := by
    rw [div_mul_eq_mul_div, one_sub_div hD]
  have hd₂ : 1-star z*(b*(w-u)/(1-star u*w)) = d/(1-star u*w) := by
    rw [← mul_div_assoc, one_sub_div h₁]
    congr 1
    dsimp only [d]
    rw [hDefD]
    ring
  have hd : d ≠ 0 := by
    rw [hd₁, div_ne_zero_iff] at h₃
    exact h₃.1
  rw [hn₁, hn₂, hd₁, hd₂]
  field_simp

theorem projectivePoint_product (g h : ProjectiveGroup) (x : UnitCircle) :
    projectivePoint (projectiveProduct g h) x = projectivePoint g (projectivePoint h x) := by
  apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  rw [projectivePoint_formula, projectivePoint_formula, projectivePoint_formula]
  exact projectiveMap_product g h (Circle.norm_coe x.toCircle).le

private theorem projectiveMap_one_ne_root (g : ProjectiveGroup) : (1 : ℂ) - g.1.val ≠ 0 := by
  intro h
  have hz := g.1.property
  rw [← sub_eq_zero.mp h, norm_one] at hz
  exact (lt_irrefl _ hz)

theorem projectiveGroup_ext {g h : ProjectiveGroup}
    (H : ∀ w : ℂ, ‖w‖ ≤ 1 → projectiveMap g w = projectiveMap h w) : g = h := by
  have hz : g.1.val = h.1.val := by
    have he := H g.1.val g.1.property.le
    have hh := diskDenominator_ne_zero h g.1.property.le
    unfold projectiveMap at he
    simp only [sub_self, mul_zero, zero_div] at he
    have hnum := (div_eq_zero_iff).1 he.symm
    exact sub_eq_zero.mp ((mul_eq_zero.mp (hnum.resolve_right hh)).resolve_left
      (rotation_ne_zero h))
  apply Prod.ext (Subtype.ext hz)
  apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  have he := H 1 (by simp)
  unfold projectiveMap at he
  rw [← hz, div_left_inj₀ (diskDenominator_ne_zero g (by simp)),
    mul_left_inj' (projectiveMap_one_ne_root _)] at he
  exact he

private theorem quadratic_eq_zero_of_three {A B C x y z : ℂ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : A*x^2+B*x+C = 0) (hy : A*y^2+B*y+C = 0) (hz : A*z^2+B*z+C = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have hSub {u v : ℂ} (huv : u ≠ v)
      (hu : A*u^2+B*u+C = 0) (hv : A*v^2+B*v+C = 0) : A*(u+v)+B = 0 := by
    have h : (u-v)*(A*(u+v)+B) = 0 := by linear_combination hu-hv
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr huv)
  have h₁ := hSub hxy hx hy
  have h₂ := hSub hxz hx hz
  have ha : A*(y-z) = 0 := by linear_combination h₁-h₂
  have hA := (mul_eq_zero.mp ha).resolve_right (sub_ne_zero.mpr hyz)
  have hB : B = 0 := by simpa only [hA, zero_mul, zero_add] using h₁
  exact ⟨hA,hB,by simpa only [hA,hB,zero_mul,zero_add] using hx⟩

set_option maxHeartbeats 900000 in
theorem projectiveGroup_eq_of_three_points {g h : ProjectiveGroup} {x y z : UnitCircle}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : projectivePoint g x = projectivePoint h x)
    (hy : projectivePoint g y = projectivePoint h y)
    (hz : projectivePoint g z = projectivePoint h z) : g = h := by
  let a := g.1.val
  let b := h.1.val
  let r := rotation g
  let s := rotation h
  let A := s*star a-r*star b
  let B := r*(1+a*star b)-s*(1+b*star a)
  let C := s*b-r*a
  have hPoly (w : ℂ) (hw : ‖w‖ ≤ 1) :
      projectiveMap g w = projectiveMap h w ↔ A*w^2+B*w+C = 0 := by
    unfold projectiveMap
    rw [div_eq_div_iff (diskDenominator_ne_zero g hw) (diskDenominator_ne_zero h hw), ← sub_eq_zero]
    change r*(w-a)*(1-star b*w)-s*(w-b)*(1-star a*w) = 0 ↔ _
    dsimp only [A,B,C]
    ring_nf
  have hRoot (p : UnitCircle) (hp : projectivePoint g p = projectivePoint h p) :
      A*(p.toCircle : ℂ)^2+B*(p.toCircle : ℂ)+C = 0 := by
    apply (hPoly _ (Circle.norm_coe p.toCircle).le).mp
    rw [← projectivePoint_formula, ← projectivePoint_formula, hp]
  have hInj : Function.Injective (fun p : UnitCircle => (p.toCircle : ℂ)) :=
    Subtype.coe_injective.comp (AddCircle.injective_toCircle one_ne_zero)
  obtain ⟨hA,hB,hC⟩ := quadratic_eq_zero_of_three (hInj.ne hxy) (hInj.ne hxz) (hInj.ne hyz)
    (hRoot x hx) (hRoot y hy) (hRoot z hz)
  apply projectiveGroup_ext
  intro w hw
  exact (hPoly w hw).mpr (by simp [hA,hB,hC])

theorem projectiveProduct_assoc (g h k : ProjectiveGroup) :
    projectiveProduct (projectiveProduct g h) k = projectiveProduct g (projectiveProduct h k) := by
  apply projectiveGroup_ext
  intro w hw
  rw [projectiveMap_product _ k hw,
    projectiveMap_product g h (projectiveMap_norm_le_one k hw),
    projectiveMap_product g _ hw, projectiveMap_product h k hw]

private theorem rotation_identity : rotation projectiveIdentity = 1 := by
  change ((AddCircle.toCircle (0 : UnitCircle)) : ℂ) = 1
  simp

theorem projectiveMap_identity (w : ℂ) : projectiveMap projectiveIdentity w = w := by
  rw [projectiveMap, rotation_identity]
  change 1 * (w - 0) / (1 - star (0 : ℂ) * w) = w
  simp

theorem projectiveProduct_identity (g : ProjectiveGroup) :
    projectiveProduct projectiveIdentity g = g ∧ projectiveProduct g projectiveIdentity = g := by
  constructor <;> apply projectiveGroup_ext <;> intro w hw <;>
    rw [projectiveMap_product _ _ hw, projectiveMap_identity]

private theorem rotation_inverse (g : ProjectiveGroup) :
    rotation (projectiveInverse g) = star (rotation g) := by
  change ((AddCircle.toCircle (-g.2)) : ℂ) = star (g.2.toCircle : ℂ)
  rw [AddCircle.toCircle_neg]
  exact Circle.coe_inv_eq_conj _

theorem projectiveProduct_disk_right (g h : ProjectiveGroup) :
    (projectiveProduct g h).1.val = projectiveMap (projectiveInverse h) g.1.val := by
  let z := g.1.val
  let u := h.1.val
  let b := rotation h
  have hb : b*star b = 1 := rotation_mul_star h
  have hbi : b⁻¹ = star b := (Circle.coe_inv_eq_conj h.2.toCircle)
  rw [projectiveProduct_disk,projectiveMap,rotation_inverse]
  change (b*u+z)/(b+z*star u) = star b*(z-(-(b*u)))/(1-star (-(b*u))*z)
  have hDen : b+z*star u = b*(1-star (-(b*u))*z) := by
    rw [star_neg,star_mul]
    calc
      _ = b + (b*star b) * (z*star u) := by rw [hb,one_mul]
      _ = _ := by ring
  rw [hDen,sub_neg_eq_add,← div_div,div_eq_mul_inv (b*u+z),hbi]
  congr 1
  ring

theorem projectiveProduct_angle_right (g h : ProjectiveGroup) :
    (projectiveProduct g h).2 = g.2 + (projectiveProduct (g.1,0) h).2 := by
  apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  rw [AddCircle.toCircle_add,Circle.coe_mul]
  change rotation (projectiveProduct g h) = rotation g*rotation (projectiveProduct (g.1,0) h)
  rw [projectiveProduct_rotation,projectiveProduct_rotation]
  have hRot : rotation (g.1,0) = 1 := rotation_identity
  rw [hRot]
  change rotation g*productNumerator g h/productDenominator g h =
    rotation g*(1*productNumerator g h/productDenominator g h)
  ring

set_option maxHeartbeats 600000 in
theorem projectiveProduct_inverse (g : ProjectiveGroup) :
    projectiveProduct (projectiveInverse g) g = projectiveIdentity ∧
      projectiveProduct g (projectiveInverse g) = projectiveIdentity := by
  have hDisk (g : ProjectiveGroup) : (projectiveInverse g).1.val = -(rotation g * g.1.val) := rfl
  have hleft (g : ProjectiveGroup) : projectiveProduct (projectiveInverse g) g = projectiveIdentity := by
    apply Prod.ext
    · apply Subtype.ext
      rw [projectiveProduct_disk, hDisk]
      change (rotation g * g.1.val + -(rotation g * g.1.val)) /
        productNumerator (projectiveInverse g) g = 0
      rw [add_neg_cancel, zero_div]
    · apply AddCircle.injective_toCircle one_ne_zero
      apply Subtype.ext
      change rotation (projectiveProduct (projectiveInverse g) g) = rotation projectiveIdentity
      rw [projectiveProduct_rotation, rotation_identity, rotation_inverse]
      apply (div_eq_iff (productDenominator_ne_zero _ _)).2
      rw [one_mul, productDenominator, productNumerator, hDisk, star_neg, star_mul]
      calc
        _ = star (rotation g) * rotation g +
            (star (rotation g) * rotation g) * -(g.1.val * star g.1.val) := by ring
        _ = _ := by
          have ha : star (rotation g) * rotation g = 1 := by
            rw [mul_comm, rotation_mul_star]
          calc
            _ = 1 - g.1.val * star g.1.val := by rw [ha]; ring
            _ = (star (rotation g) * rotation g) * -(star g.1.val * g.1.val) + 1 := by
              rw [ha]; ring
            _ = _ := by ring
  have hinv : projectiveInverse (projectiveInverse g) = g := by
    apply Prod.ext
    · apply Subtype.ext
      rw [hDisk (projectiveInverse g), rotation_inverse, hDisk g, mul_neg, neg_neg, ← mul_assoc,
        mul_comm (star (rotation g)) (rotation g), rotation_mul_star, one_mul]
    · change -(-g.2) = g.2
      exact neg_neg _
  refine ⟨hleft g, ?_⟩
  have h := hleft (projectiveInverse g)
  rw [hinv] at h
  exact h

private theorem continuous_rotation : Continuous rotation :=
  continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_snd)

theorem continuous_of_toCircle {X : Type*} [TopologicalSpace X] {f : X → UnitCircle}
    (h : Continuous fun x => (AddCircle.toCircle (f x) : ℂ)) : Continuous f := by
  let e := AddCircle.homeomorphCircle (T := 1) one_ne_zero
  have he : Continuous (fun x => e (f x)) := by
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    change Continuous (fun x => (e (f x) : ℂ))
    simpa only [Function.comp_apply, e, AddCircle.homeomorphCircle_apply] using h
  convert e.symm.continuous.comp he using 1
  funext x
  exact (e.symm_apply_apply _).symm

theorem continuous_projectiveProduct :
    Continuous (fun p : ProjectiveGroup × ProjectiveGroup => projectiveProduct p.1 p.2) := by
  have hg : Continuous (fun p : ProjectiveGroup × ProjectiveGroup => p.1.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hh : Continuous (fun p : ProjectiveGroup × ProjectiveGroup => p.2.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hr₁ := continuous_rotation.comp (continuous_fst (Y := ProjectiveGroup))
  have hr₂ := continuous_rotation.comp (continuous_snd (X := ProjectiveGroup))
  have hN : Continuous (fun p : ProjectiveGroup × ProjectiveGroup => productNumerator p.1 p.2) :=
    hr₂.add (hg.mul hh.star)
  have hD : Continuous (fun p : ProjectiveGroup × ProjectiveGroup => productDenominator p.1 p.2) :=
    continuous_const.add ((hg.star.mul hr₂).mul hh)
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    change Continuous (fun p : ProjectiveGroup × ProjectiveGroup => (projectiveProduct p.1 p.2).1.val)
    simp only [projectiveProduct_disk]
    exact ((hr₂.mul hh).add hg).div hN (fun p => productNumerator_ne_zero p.1 p.2)
  · apply continuous_of_toCircle
    change Continuous (fun p : ProjectiveGroup × ProjectiveGroup => rotation (projectiveProduct p.1 p.2))
    simp only [projectiveProduct_rotation]
    exact (hr₁.mul hN).div hD (fun p => productDenominator_ne_zero p.1 p.2)

theorem continuous_projectiveInverse : Continuous projectiveInverse := by
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    change Continuous fun g : ProjectiveGroup => -(rotation g * g.1.val)
    exact (continuous_rotation.mul (continuous_subtype_val.comp continuous_fst)).neg
  · change Continuous fun g : ProjectiveGroup => -g.2
    exact continuous_snd.neg

theorem projectivePoint_identity (x : UnitCircle) : projectivePoint projectiveIdentity x = x := by
  apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  rw [projectivePoint_formula, projectiveMap_identity]

private theorem hasDerivAt_eq_of_circle_eq {f g : ℝ → ℝ} {x a b : ℝ}
    (hf : HasDerivAt f a x) (hg : HasDerivAt g b x)
    (h : ∀ t, (f t : UnitCircle) = (g t : UnitCircle)) : a = b := by
  have hInt (t : ℝ) : ∃ k : ℤ, (k : ℝ) = f t-g t := by
    have hZero : ((f t-g t : ℝ) : UnitCircle) = 0 := by
      rw [AddCircle.coe_sub, h t, sub_self]
    obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hZero
    exact ⟨k, by simpa using hk⟩
  have hc := (hf.sub hg).continuousAt
  have hBound := Metric.tendsto_nhds.1 hc 1 zero_lt_one
  have hNear : (f-g) =ᶠ[𝓝 x] (fun _ => f x-g x) := by
    obtain ⟨k,hk⟩ := hInt x
    filter_upwards [hBound] with t ht
    obtain ⟨l,hl⟩ := hInt t
    change |(f t-g t)-(f x-g x)| < 1 at ht
    rw [← hk, ← hl, ← Int.cast_sub] at ht
    have hSub : l-k = 0 := by
      rw [abs_lt] at ht
      have hLower : -1 < l-k := by exact_mod_cast ht.1
      have hUpper : l-k < 1 := by exact_mod_cast ht.2
      omega
    change f t-g t = f x-g x
    rw [← hl, ← hk, sub_eq_zero.mp hSub]
  have hd := (hf.sub hg).congr_of_eventuallyEq hNear.symm
  exact sub_eq_zero.mp (hd.unique (hasDerivAt_const x (f x-g x)))

theorem projectiveDerivative_identity (x : UnitCircle) :
    projectiveDerivative projectiveIdentity x = 1 := by
  change (1-‖(0 : ℂ)‖^2)/‖1-star (0 : ℂ)*(x.toCircle : ℂ)‖^2 = _
  simp

theorem projectiveDerivative_product (g h : ProjectiveGroup) (x : UnitCircle) :
    projectiveDerivative (projectiveProduct g h) x =
      projectiveDerivative g (projectivePoint h x) * projectiveDerivative h x := by
  obtain ⟨r, rfl⟩ := Quotient.exists_rep x
  have hg := projectiveLift_hasDerivAt g (projectiveLift h r)
  have hh := projectiveLift_hasDerivAt h r
  have hp := projectiveLift_hasDerivAt (projectiveProduct g h) r
  have hEq : ∀ t : ℝ, (projectiveLift (projectiveProduct g h) t : UnitCircle) =
      (projectiveLift g (projectiveLift h t) : UnitCircle) := by
    intro t
    rw [projectiveLift_coe, projectiveLift_coe, projectiveLift_coe, projectivePoint_product]
  simpa only [projectiveLift_coe] using hasDerivAt_eq_of_circle_eq hp (hg.comp r hh) hEq

private theorem circleDiffeomorphism_ext {φ ψ : CircleDiffeomorphism}
    (hStart : φ.1 = ψ.1) (hDeriv : ∀ t, circleDerivative φ t = circleDerivative ψ t) : φ = ψ := by
  apply Prod.ext hStart
  apply Subtype.ext
  ext t
  have h := hDeriv t
  have hz := hDeriv 0
  simp only [circleDerivative, intervalClock_derivative, φ.2.property.1, ψ.2.property.1,
    Real.exp_zero] at h hz
  rw [one_div, one_div, inv_inj] at hz
  rw [hz, div_left_inj₀] at h
  · exact Real.exp_injective h
  · rw [pathArea_eq_physical_unitArea, one_mul]
    exact (exponentialUnitArea_pos _).ne'

theorem projectivePostcompose_identity (φ : CircleDiffeomorphism) :
    projectivePostcompose projectiveIdentity φ = φ := by
  apply circleDiffeomorphism_ext
  · exact projectivePoint_identity φ.1
  · intro t
    rw [projectivePostcompose_derivative, projectiveDerivative_identity, one_mul]

theorem projectivePostcompose_product (g h : ProjectiveGroup) (φ : CircleDiffeomorphism) :
    projectivePostcompose (projectiveProduct g h) φ =
      projectivePostcompose g (projectivePostcompose h φ) := by
  apply circleDiffeomorphism_ext
  · exact projectivePoint_product g h φ.1
  · intro t
    simp only [projectivePostcompose_derivative, projectivePostcompose_value,
      projectiveDerivative_product, mul_assoc]

theorem projectiveRelated_equivalence : Equivalence ProjectiveRelated where
  refl φ := ⟨projectiveIdentity, projectivePostcompose_identity φ⟩
  symm := by
    rintro φ ψ ⟨g,hg⟩
    refine ⟨projectiveInverse g, ?_⟩
    rw [← hg, ← projectivePostcompose_product, (projectiveProduct_inverse g).1,
      projectivePostcompose_identity]
  trans := by
    rintro φ ψ χ ⟨g,hg⟩ ⟨h,hh⟩
    exact ⟨projectiveProduct h g, by rw [projectivePostcompose_product, hg, hh]⟩

theorem projectiveOrbit_eq_iff (φ ψ : CircleDiffeomorphism) :
    projectiveOrbit φ = projectiveOrbit ψ ↔ ProjectiveRelated φ ψ := by
  change Quot.mk ProjectiveRelated φ = Quot.mk ProjectiveRelated ψ ↔ _
  rw [Quot.eq]
  exact projectiveRelated_equivalence.eqvGen_iff

def unitPrimitiveCLM : Profile →L[ℝ] Profile := by
  let I : Profile →ₗ[ℝ] Profile :=
    { toFun := unitPrimitive
      map_add' := fun f g => by
        ext t
        change (∫ s in (0 : ℝ)..t.val, f (clampUnit s) + g (clampUnit s)) = _
        have hf : Continuous (fun s => f (clampUnit s)) := f.continuous.comp continuous_projIcc
        have hg : Continuous (fun s => g (clampUnit s)) := g.continuous.comp continuous_projIcc
        exact intervalIntegral.integral_add (hf.intervalIntegrable 0 _) (hg.intervalIntegrable 0 _)
      map_smul' := fun c f => by
        ext t
        exact intervalIntegral.integral_const_mul c (fun s => f (clampUnit s)) }
  have hI (f : Profile) : ‖I f‖ ≤ 1 * ‖f‖ := by
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
    intro t
    change ‖∫ s in (0 : ℝ)..t.val, f (clampUnit s)‖ ≤ ‖f‖
    calc
      _ ≤ ‖f‖ * |t.val-0| := intervalIntegral.norm_integral_le_of_norm_le_const
        (fun s _ => f.norm_coe_le_norm (clampUnit s))
      _ ≤ _ := by
        simp only [sub_zero, abs_of_nonneg t.property.1]
        exact mul_le_of_le_one_right (norm_nonneg _) t.property.2
  exact I.mkContinuous 1 hI

theorem unitPrimitiveCLM_apply (f : Profile) : unitPrimitiveCLM f = unitPrimitive f := rfl

theorem continuous_unitPrimitive : Continuous unitPrimitive :=
  unitPrimitiveCLM.continuous

theorem continuous_circleValue_joint :
    Continuous (fun p : CircleDiffeomorphism × unitInterval => circleValue p.1 p.2) := by
  have hVel : Continuous (fun p : CircleDiffeomorphism × unitInterval =>
      (intervalClock p.1.2.val).val) :=
    continuous_subtype_val.comp (continuous_intervalClock.comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))
  exact (continuous_fst.comp continuous_fst).add ((AddCircle.continuous_mk' 1).comp
    (continuous_eval.comp ((continuous_unitPrimitive.comp hVel).prodMk continuous_snd)))

theorem continuous_projectivePoint :
    Continuous (fun p : ProjectiveGroup × UnitCircle => projectivePoint p.1 p.2) := by
  have hz : Continuous (fun p : ProjectiveGroup × UnitCircle => p.1.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hw : Continuous (fun p : ProjectiveGroup × UnitCircle => (p.2.toCircle : ℂ)) :=
    continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_snd)
  apply continuous_of_toCircle
  simp only [projectivePoint_formula, projectiveMap]
  exact ((continuous_rotation.comp continuous_fst).mul (hw.sub hz)).div
    (continuous_const.sub (hz.star.mul hw)) (fun p => projectiveDenominator_ne_zero p.1 p.2)

theorem continuous_pinProfile : Continuous pinProfile := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Profile × unitInterval =>
    p.1 p.2 - p.1 0 - p.2.val * (p.1 1 - p.1 0))
  have h₀ : Continuous (fun p : Profile × unitInterval => p.1 0) :=
    (continuous_eval_const (0 : unitInterval)).comp continuous_fst
  have h₁ : Continuous (fun p : Profile × unitInterval => p.1 1) :=
    (continuous_eval_const (1 : unitInterval)).comp continuous_fst
  have ht : Continuous (fun p : Profile × unitInterval => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  exact (continuous_eval.sub h₀).sub (ht.mul (h₁.sub h₀))

set_option maxHeartbeats 600000 in
theorem continuous_projectivePostcompose :
    Continuous (fun p : ProjectiveGroup × CircleDiffeomorphism => projectivePostcompose p.1 p.2) := by
  have hCorrection : Continuous (fun p : ProjectiveGroup × CircleDiffeomorphism =>
      projectiveLogCorrection p.1 p.2) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    let E := (ProjectiveGroup × CircleDiffeomorphism) × unitInterval
    let δ : E → ℂ := fun p => projectiveDenominator p.1.1 (circleValue p.1.2 p.2)
    change Continuous (fun p : E => -2 * Real.log ‖δ p‖)
    have hπ : Continuous (fun p : E => p.1.2) := continuous_snd.comp continuous_fst
    have hτ : Continuous (fun p : E => p.2) := continuous_snd
    have hCircle : Continuous (fun p : E => circleValue p.1.2 p.2) :=
      continuous_circleValue_joint.comp₂ hπ hτ
    have hDisk : Continuous (fun p : E => p.1.1.1.val) :=
      continuous_subtype_val.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))
    have hδ : Continuous δ := continuous_const.sub (hDisk.star.mul
      (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp hCircle)))
    exact continuous_const.mul (hδ.norm.log (fun p => norm_ne_zero_iff.mpr
      (projectiveDenominator_ne_zero p.1.1 (circleValue p.1.2 p.2))))
  change Continuous (fun p : ProjectiveGroup × CircleDiffeomorphism =>
    (projectivePoint p.1 p.2.1, pinProfile (p.2.2.val + projectiveLogCorrection p.1 p.2)))
  have hπ : Continuous (fun p : ProjectiveGroup × CircleDiffeomorphism => p.1) := continuous_fst
  have hθ : Continuous (fun p : ProjectiveGroup × CircleDiffeomorphism => p.2.1) :=
    continuous_fst.comp continuous_snd
  have hPt : Continuous (fun p : ProjectiveGroup × CircleDiffeomorphism =>
      projectivePoint p.1 p.2.1) := continuous_projectivePoint.comp₂ hπ hθ
  have hProf : Continuous (fun p : ProjectiveGroup × CircleDiffeomorphism => p.2.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  exact hPt.prodMk (continuous_pinProfile.comp (hProf.add hCorrection))

end KPZJT.Geometry
