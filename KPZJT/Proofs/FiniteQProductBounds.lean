import KPZJT.Proofs.FiniteQDifference

open Set Filter
open scoped BigOperators Topology

namespace KPZJT

noncomputable def walkRealProduct (p : List ℝ) (x : ℝ) : ℝ :=
  (p.map fun a => 1-a*x).prod

@[simp] theorem walkProduct_ofReal (p : List ℝ) (x : ℝ) :
    walkProduct p (x:ℂ) = (walkRealProduct p x : ℂ) := by
  induction p with
  | nil => simp [walkRealProduct]
  | cons a p ih => simp [walkRealProduct, walkRealProduct, ih]

private theorem walkRealProduct_cons (a : ℝ) (p : List ℝ) (x : ℝ) :
    walkRealProduct (a::p) x = (1-a*x)*walkRealProduct p x := rfl

private theorem factor_exp_comparison {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ Real.exp (-y) - (1-y) ∧ Real.exp (-y) - (1-y) ≤ y^2 := by
  constructor
  · linarith [Real.add_one_le_exp (-y)]
  · have hp : 0 < 1+y := by positivity
    have he := Real.add_one_le_exp y
    have hb : Real.exp (-y) ≤ (1+y)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_le_inv₀ (Real.exp_pos _) hp |>.2 (by linarith)
    refine (sub_le_sub_right hb _).trans ?_
    have ht : (1+y)⁻¹ - (1-y) = y^2 / (1+y) := by field_simp; ring
    rw [ht]
    exact div_le_self (sq_nonneg _) (by linarith)

theorem walkRealProduct_estimate {p : List ℝ} (hp : ∀ a ∈ p, 0 ≤ a ∧ a ≤ 1)
    {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ walkRealProduct p x ∧ walkRealProduct p x ≤ Real.exp (-x*p.sum) ∧
      Real.exp (-x*p.sum)-walkRealProduct p x ≤ x^2*p.sum := by
  induction p with
  | nil => simp [walkRealProduct]
  | cons a p ih =>
    obtain ⟨ha,ha₁⟩ := hp a (by simp)
    have hP : ∀ b ∈ p, 0 ≤ b ∧ b ≤ 1 := fun b hb => hp b (by simp [hb])
    obtain ⟨h₀,he,h⟩ := ih hP
    have haX : 0 ≤ a*x := mul_nonneg ha hx
    have h1 : 0 ≤ 1-a*x := sub_nonneg.mpr ((mul_le_of_le_one_right ha hx₁).trans ha₁)
    obtain ⟨hf₀,hf₁⟩ := factor_exp_comparison haX
    have heq : Real.exp (-x*(a+p.sum)) = Real.exp (-(a*x))*Real.exp (-x*p.sum) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [walkRealProduct_cons,List.sum_cons,heq]
    refine ⟨mul_nonneg h1 h₀,mul_le_mul (sub_nonneg.mp hf₀) he h₀ (Real.exp_pos _).le,?_⟩
    have hp₀ : 0 ≤ p.sum := List.sum_nonneg fun y hy => (hP y hy).1
    have hep : Real.exp (-x*p.sum) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) hp₀)
    calc
      _ = (Real.exp (-(a*x))-(1-a*x))*Real.exp (-x*p.sum) +
          (1-a*x)*(Real.exp (-x*p.sum)-walkRealProduct p x) := by ring
      _ ≤ (a*x)^2 + x^2*p.sum := by
        apply add_le_add
        · exact (mul_le_of_le_one_right hf₀ hep).trans hf₁
        · exact (mul_le_of_le_one_left (sub_nonneg.mpr he) (sub_le_self _ haX)).trans h
      _ ≤ _ := by
        have ha₂ : a^2 ≤ a := by simpa only [pow_two] using mul_le_of_le_one_right ha ha₁
        nlinarith only [mul_le_mul_of_nonneg_right ha₂ (sq_nonneg x)]

noncomputable def qDifferenceValue (q : ℝ) (p : List ℝ) (r : ℕ) (x : ℝ) : ℝ :=
  ((qDifferenceIter q p r).map fun (c,l) => c * walkRealProduct l x).sum

noncomputable def qDifferenceMass (q : ℝ) (p : List ℝ) (r : ℕ) : ℝ :=
  ((qDifferenceIter q p r).map Prod.fst).sum

private theorem list_sum_mul {X : Type*} (w : List X) (b : ℝ) (f : X → ℝ) :
    (w.map fun v => b*f v).sum = b*(w.map f).sum := by
  induction w with
  | nil => simp
  | cons v w ih => simp [ih,mul_add]

private theorem list_sum_comparison {X : Type*} (w : List X) (f g : X → ℝ)
    (h : ∀ v ∈ w, f v ≤ g v) : (w.map f).sum ≤ (w.map g).sum := by
  induction w with
  | nil => simp
  | cons v w ih =>
    exact add_le_add (h v (by simp)) (ih (fun z hz => h z (by simp [hz])))

theorem qDifferenceValue_estimate {q x : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) {p : List ℝ}
    (hp : ∀ a ∈ p, 0 ≤ a ∧ a ≤ 1) (r : ℕ) (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ qDifferenceValue q p r x ∧
    (Real.exp (-x*p.sum)-x^2*p.sum)*qDifferenceMass q p r ≤ qDifferenceValue q p r x ∧
    qDifferenceValue q p r x ≤ Real.exp (-x*(q^r*p.sum-r))*qDifferenceMass q p r := by
  have hP : 0 ≤ p.sum := List.sum_nonneg fun a ha => (hp a ha).1
  let W := qDifferenceIter q p r
  have he (c : ℝ) (l : List ℝ) (hw : (c,l) ∈ W) :
      0 ≤ c*walkRealProduct l x ∧ c*(Real.exp (-x*p.sum)-x^2*p.sum) ≤ c*walkRealProduct l x ∧
      c*walkRealProduct l x ≤ c*Real.exp (-x*(q^r*p.sum-r)) := by
    obtain ⟨hc,hl,hL,hU⟩ := qDifferenceIter_mem hq hq₁ hp r hw
    obtain ⟨hn,hb,he⟩ := walkRealProduct_estimate hl hx hx₁
    refine ⟨mul_nonneg hc hn,mul_le_mul_of_nonneg_left ?_ hc,mul_le_mul_of_nonneg_left ?_ hc⟩
    · have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hU (neg_nonpos.mpr hx))
      have hErr := mul_le_mul_of_nonneg_left hU (sq_nonneg x)
      linarith only [he,hExp,hErr]
    · exact hb.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hL (neg_nonpos.mpr hx)))
  refine ⟨?_,?_,?_⟩
  · exact List.sum_nonneg (by
      intro a ha
      obtain ⟨⟨c,l⟩,hh,rfl⟩ := List.mem_map.mp ha
      exact (he c l hh).1)
  · unfold qDifferenceMass
    rw [← list_sum_mul]
    exact list_sum_comparison W _ _ (fun ⟨c,l⟩ hw => by rw [mul_comm]; exact (he c l hw).2.1)
  · unfold qDifferenceMass
    rw [← list_sum_mul]
    exact list_sum_comparison W _ _ (fun ⟨c,l⟩ hw => by rw [mul_comm _ c]; exact (he c l hw).2.2)

theorem qDifferenceValue_bound {q x : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) {p : List ℝ}
    (hp : ∀ a ∈ p, 0 ≤ a ∧ a ≤ 1) (r : ℕ) (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    qDifferenceValue q p r x ≤ Real.exp r * p.sum^r * Real.exp (-q^r*p.sum*x) := by
  have h := (qDifferenceValue_estimate hq hq₁ hp r hx hx₁).2.2
  refine h.trans ((mul_le_mul_of_nonneg_left (qDifferenceIter_weight_bounds hq hq₁ hp r).2
    (Real.exp_pos _).le).trans ?_)
  rw [mul_right_comm, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (List.sum_nonneg fun a ha => (hp a ha).1) _)
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) r) hx₁]

end KPZJT
