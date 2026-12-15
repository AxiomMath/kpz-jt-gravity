import KPZJT.Proofs.FiniteQSeries
import KPZJT.Proofs.FiniteQProductBounds

open Set Filter
open scoped Topology BigOperators

namespace KPZJT

private noncomputable def qDifferenceApply (q : ℝ) (p : List ℝ) (r : ℕ) (f : List ℝ → ℂ) : ℂ :=
  ((qDifferenceIter q p r).map fun x => (x.1:ℂ)*f x.2).sum

private theorem qDifferenceApply_add (q : ℝ) (p : List ℝ) (r : ℕ) (f g : List ℝ → ℂ) :
    qDifferenceApply q p r (fun l => f l + g l) =
      qDifferenceApply q p r f + qDifferenceApply q p r g := by
  unfold qDifferenceApply
  simp only [mul_add,List.sum_map_add]

private theorem qDifferenceApply_mul (q : ℝ) (p : List ℝ) (r : ℕ) (c : ℂ) (f : List ℝ → ℂ) :
    qDifferenceApply q p r (fun l => c*f l) = c*qDifferenceApply q p r f := by
  unfold qDifferenceApply
  induction qDifferenceIter q p r with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,ih]
    rw [mul_left_comm]

private theorem qDifferenceApply_succ (q : ℝ) (p : List ℝ) (r : ℕ) (f : List ℝ → ℂ) :
    qDifferenceApply q p (r+1) f =
      qDifferenceApply q p r (fun l => ((qDifference q l).map fun x => (x.1:ℂ)*f x.2).sum) := by
  unfold qDifferenceApply
  rw [qDifferenceIter]
  induction qDifferenceIter q p r with
  | nil => rfl
  | cons x w ih =>
    obtain ⟨c,l⟩ := x
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_map,List.map_cons,List.sum_cons,ih]
    congr 1
    induction qDifference q l with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons,List.sum_cons,Function.comp_apply,Complex.ofReal_mul,mul_add,ih]
      ring

private theorem qDifferenceApply_product (q : ℝ) (p : List ℝ) (r : ℕ) (x : ℝ) :
    qDifferenceApply q p r (fun l => walkProduct l x) = (qDifferenceValue q p r x : ℂ) := by
  unfold qDifferenceApply qDifferenceValue
  induction qDifferenceIter q p r with
  | nil => simp
  | cons p l ih =>
    simp only [walkProduct_ofReal] at ih
    simp only [List.map_cons,List.sum_cons,walkProduct_ofReal,Complex.ofReal_add,Complex.ofReal_mul,ih]

noncomputable def qDifferenceRegularized (q : ℝ) (p : List ℝ) (r : ℕ) (s : ℂ) : ℂ :=
  qDifferenceApply q p r (fun l => walkListRegularized q l s)

@[simp] theorem qDifferenceRegularized_zero (q : ℝ) (p : List ℝ) (s : ℂ) :
    qDifferenceRegularized q p 0 s = walkListRegularized q p s := by
  simp [qDifferenceRegularized,qDifferenceApply,qDifferenceIter]

theorem qDifferenceRegularized_step {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (p : List ℝ) (r : ℕ) (s : ℂ) :
    qDifferenceRegularized q p r s =
      walkGammaInv q (s+1)/(1-(q:ℂ)) * (qDifferenceValue q p r 1:ℂ) +
      positiveComplexPow q s * qDifferenceRegularized q p (r+1) (s+1) := by
  unfold qDifferenceRegularized
  conv_lhs => simp only [walkListRegularized_parts hq hq₁ _ s]
  rw [qDifferenceApply_add,qDifferenceApply_mul,qDifferenceApply_mul,qDifferenceApply_succ]
  rw [show (1:ℂ) = ((1:ℝ):ℂ) from Complex.ofReal_one.symm,qDifferenceApply_product]

theorem qDifferenceRegularized_eq_tsum {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (p : List ℝ) (r : ℕ) {s : ℂ} (hs : 0 < s.re) :
    qDifferenceRegularized q p r s =
      (∑' k : ℕ, (positiveComplexPow q s)^k * (qDifferenceValue q p r (q^k):ℂ)) * walkGammaInv q s := by
  unfold qDifferenceRegularized
  simp only [walkListRegularized_eq hq hq₁ _ hs]
  rw [show qDifferenceApply q p r (fun l => walkListMellin q l s * walkGammaInv q s) =
      walkGammaInv q s * qDifferenceApply q p r (fun l => walkListMellin q l s) by
    simp only [mul_comm (walkListMellin q _ s),qDifferenceApply_mul],mul_comm (walkGammaInv q s)]
  congr 1
  conv_rhs => simp only [← qDifferenceApply_product,Complex.ofReal_pow]
  have he (k : ℕ) : (positiveComplexPow q s)^k * qDifferenceApply q p r
      (fun l => walkProduct l ((q:ℂ)^k)) =
      ((qDifferenceIter q p r).map (fun x => (x.1:ℂ)*
        ((positiveComplexPow q s)^k * walkProduct x.2 ((q:ℂ)^k)))).sum := by
    rw [← qDifferenceApply_mul]
    rfl
  simp_rw [he]
  rw [tsum_list_map]
  · simp only [tsum_mul_left,walkListMellin,qDifferenceApply]
  · intro x _
    exact (summable_walkListMellin hq hq₁ x.2 hs).mul_left (x.1:ℂ)

private theorem walkGammaInv_step_of_re_pos {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) {s : ℂ}
    (hs : 0 < s.re) :
    walkGammaInv q s = ((1-positiveComplexPow q s)/(1-(q:ℂ)))*walkGammaInv q (s+1) := by
  have h := qGamma_add_one hq hq₁ hs
  rw [← qGamma_eq_complexQGamma hq hq₁,← qGamma_eq_complexQGamma hq hq₁,
    ← positiveComplexPow_eq_cpow hq] at h
  have hq0 : (1-(q:ℂ)) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hq₁.ne' : 1-q ≠ 0)
  have hqs : 1-positiveComplexPow q s ≠ 0 := sub_ne_zero.mpr fun he => by
    have hh := norm_positiveComplexPow_lt_one hq hq₁ hs
    rw [← he, norm_one] at hh
    exact (lt_irrefl _) hh
  have hg := qGamma_ne_zero hq hq₁ hs
  rw [← qGamma_eq_complexQGamma hq hq₁] at hg
  simp only [walkGammaInv_eq_inv,h]
  field_simp

theorem walkGammaInv_step {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (s : ℂ) :
    walkGammaInv q s = ((1-positiveComplexPow q s)/(1-(q:ℂ)))*walkGammaInv q (s+1) := by
  let F := walkGammaInv q
  let G (z : ℂ) := ((1-positiveComplexPow q z)/(1-(q:ℂ)))*walkGammaInv q (z+1)
  have hPow (z : ℂ) : AnalyticAt ℂ (positiveComplexPow q) z := by unfold positiveComplexPow; fun_prop
  have hF : AnalyticOnNhd ℂ F univ := fun z _ => walkGammaInv_analytic q hq hq₁ z
  have hG : AnalyticOnNhd ℂ G univ := by
    intro z _
    have hA : AnalyticAt ℂ (fun z => (1-positiveComplexPow q z)/(1-(q:ℂ))) z :=
      (analyticAt_const.fun_sub (hPow z)).div_const
    have hB : AnalyticAt ℂ (fun z => walkGammaInv q (z+1)) z :=
      (walkGammaInv_analytic q hq hq₁ (z+1)).comp (f := fun y : ℂ => y+1) (by fun_prop)
    exact hA.fun_mul hB
  have hE : F =ᶠ[𝓝 (1:ℂ)] G :=
    (Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds (by simp : 0 < (1:ℂ).re))).mono
      fun _ hz => walkGammaInv_step_of_re_pos hq hq₁ hz
  exact congrFun (hF.eq_of_eventuallyEq hG hE) s

end KPZJT
