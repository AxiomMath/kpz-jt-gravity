import KPZJT.Proofs.FiniteWalkMellin

open scoped BigOperators

namespace KPZJT

noncomputable def walkProduct (p : List ℝ) (z : ℂ) : ℂ :=
  (p.map (fun a : ℝ => 1-(a:ℂ)*z)).prod

@[simp] theorem walkProduct_nil (z : ℂ) : walkProduct [] z = 1 := rfl

@[simp] theorem walkProduct_cons (a : ℝ) (p : List ℝ) (z : ℂ) :
    walkProduct (a :: p) z = (1-(a:ℂ)*z) * walkProduct p z := rfl

def qDifference (q : ℝ) : List ℝ → List (ℝ × List ℝ)
  | [] => []
  | a :: p => (a,p) :: (qDifference q p).map (fun (c,l) => (c,(q*a)::l))

def qDifferenceIter (q : ℝ) (p : List ℝ) : ℕ → List (ℝ × List ℝ)
  | 0 => [(1,p)]
  | r+1 => (qDifferenceIter q p r).flatMap fun (c,l) =>
      (qDifference q l).map (fun (c',l') => (c*c',l'))

private theorem list_sum_mul_left {R X : Type*} [NonUnitalNonAssocSemiring R]
    (a : R) (p : List X) (f : X → R) : (p.map (fun x => a*f x)).sum = a*(p.map f).sum := by
  induction p with
  | nil => simp
  | cons x p ih => simp [ih,mul_add]

private theorem list_sum_mono {X : Type*} (p : List X) (f g : X → ℝ)
    (h : ∀ x ∈ p, f x ≤ g x) : (p.map f).sum ≤ (p.map g).sum := by
  induction p with
  | nil => simp
  | cons x p ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

private theorem list_sum_map_nonneg {X : Type*} (p : List X) (f : X → ℝ)
    (h : ∀ x ∈ p, 0 ≤ f x) : 0 ≤ (p.map f).sum := by
  simpa using list_sum_mono p (fun _ => 0) f h

theorem walkProduct_qdiff (q : ℝ) (p : List ℝ) (z : ℂ) :
    walkProduct p ((q : ℂ)*z) - walkProduct p z = (1-(q : ℂ))*z *
      ((qDifference q p).map fun (c,l) => (c:ℂ)*walkProduct l z).sum := by
  induction p with
  | nil => simp [qDifference]
  | cons a p ih =>
    have he : (((qDifference q p).map (fun (c,l) => (c,(q*a)::l))).map
        (fun (c,l) => (c:ℂ)*walkProduct l z)).sum =
        (1-(a:ℂ)*(q:ℂ)*z)*((qDifference q p).map (fun (c,l) => (c:ℂ)*walkProduct l z)).sum := by
      simp only [List.map_map]
      rw [← list_sum_mul_left]
      congr 1
      apply List.map_congr_left
      rintro ⟨c,l⟩ _
      simp only [Function.comp_apply,walkProduct_cons,Complex.ofReal_mul]
      ring
    simp only [walkProduct_cons,qDifference,List.map_cons,List.sum_cons,he]
    linear_combination (1-(a:ℂ)*(q:ℂ)*z)*ih

@[simp] theorem qDifference_weight (q : ℝ) (p : List ℝ) :
    ((qDifference q p).map Prod.fst).sum = p.sum := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [qDifference,Function.comp_def,ih]

private theorem qDifference_mem {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) {p : List ℝ}
    (hp : ∀ a ∈ p, 0 ≤ a ∧ a ≤ 1) {c : ℝ} {l : List ℝ} (h : (c,l) ∈ qDifference q p) :
    0 ≤ c ∧ (∀ a ∈ l, 0 ≤ a ∧ a ≤ 1) ∧ q*(p.sum-1) ≤ l.sum ∧ l.sum ≤ p.sum := by
  induction p generalizing c l with
  | nil => simp [qDifference] at h
  | cons a p ih =>
    have ha := hp a (by simp)
    have hp' : ∀ b ∈ p, 0 ≤ b ∧ b ≤ 1 := fun b hb => hp b (by simp [hb])
    have hP : 0 ≤ p.sum := List.sum_nonneg fun b hb => (hp' b hb).1
    simp only [qDifference,List.mem_cons,List.mem_map] at h
    rcases h with h|⟨⟨b,k⟩,hk,h⟩
    · cases h
      refine ⟨ha.1,hp',?_,?_⟩
      · rw [List.sum_cons]
        have H := mul_le_of_le_one_left hP hq₁
        nlinarith [mul_le_mul_of_nonneg_left ha.2 hq]
      · simp [ha.1]
    · cases h
      obtain ⟨hb,hk',hL,hU⟩ := ih hp' hk
      refine ⟨hb,?_,?_,?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact ⟨mul_nonneg hq ha.1, (mul_le_of_le_one_left ha.1 hq₁).trans ha.2⟩
        · exact hk' x hx
      · rw [List.sum_cons,List.sum_cons]
        linarith only [hL,show q*(a+p.sum-1) = q*a+q*(p.sum-1) by ring]
      · rw [List.sum_cons,List.sum_cons]
        linarith only [hU,mul_le_of_le_one_left ha.1 hq₁]

theorem qDifferenceIter_mem {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) {p : List ℝ}
    (hp : ∀ a ∈ p, 0 ≤ a ∧ a ≤ 1) (r : ℕ) {c : ℝ} {l : List ℝ} (h : (c,l) ∈ qDifferenceIter q p r) :
    0 ≤ c ∧ (∀ a ∈ l, 0 ≤ a ∧ a ≤ 1) ∧ q^r*p.sum-r ≤ l.sum ∧ l.sum ≤ p.sum := by
  induction r generalizing c l with
  | zero =>
    simp only [qDifferenceIter,List.mem_singleton] at h
    cases h
    simpa using hp
  | succ r ih =>
    simp only [qDifferenceIter,List.mem_flatMap,List.mem_map] at h
    obtain ⟨⟨a,k⟩,hk,⟨b,j⟩,hj,h⟩ := h
    cases h
    obtain ⟨ha,hk',hL,hU⟩ := ih hk
    obtain ⟨hb,hj',hL',hU'⟩ := qDifference_mem hq hq₁ hk' hj
    refine ⟨mul_nonneg ha hb,hj',?_,hU'.trans hU⟩
    have hLL := mul_le_mul_of_nonneg_left (sub_le_sub_right hL 1) hq
    have hR := mul_le_of_le_one_left (by positivity : 0 ≤ (r:ℝ)+1) hq₁
    simp only [pow_succ,Nat.cast_add,Nat.cast_one]
    nlinarith only [hLL,hL',hR]

theorem qDifferenceIter_weight_succ (q : ℝ) (p : List ℝ) (r : ℕ) :
    ((qDifferenceIter q p (r+1)).map Prod.fst).sum =
      ((qDifferenceIter q p r).map fun (c,l) => c*l.sum).sum := by
  rw [qDifferenceIter]
  induction qDifferenceIter q p r with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨c,l⟩ := x
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
      List.map_map,ih]
    congr 1
    change ((qDifference q l).map (fun w => c * w.1)).sum = _
    rw [list_sum_mul_left,qDifference_weight]

theorem qDifferenceIter_weight_bounds {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) {p : List ℝ}
    (hp : ∀ a ∈ p, 0 ≤ a ∧ a ≤ 1) (r : ℕ) :
    0 ≤ ((qDifferenceIter q p r).map Prod.fst).sum ∧
    ((qDifferenceIter q p r).map Prod.fst).sum ≤ p.sum^r := by
  constructor
  · apply list_sum_map_nonneg
    rintro ⟨c,l⟩ h
    exact (qDifferenceIter_mem hq hq₁ hp r h).1
  · induction r with
    | zero => simp [qDifferenceIter]
    | succ r ih =>
      rw [qDifferenceIter_weight_succ]
      have hP : 0 ≤ p.sum := List.sum_nonneg fun a ha => (hp a ha).1
      have h := list_sum_mono (qDifferenceIter q p r) (fun (c,l) => c*l.sum)
        (fun x => p.sum * x.1) (fun ⟨c,l⟩ h => by
          have h := qDifferenceIter_mem hq hq₁ hp r h
          rw [mul_comm p.sum]
          exact mul_le_mul_of_nonneg_left h.2.2.2 h.1)
      rw [list_sum_mul_left] at h
      exact h.trans (by rw [pow_succ']; exact mul_le_mul_of_nonneg_left ih hP)

theorem qDifferenceIter_weight_lower {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) {p : List ℝ}
    (hp : ∀ a ∈ p, 0 ≤ a ∧ a ≤ 1) (r : ℕ) :
    (q^r*p.sum-r) * ((qDifferenceIter q p r).map Prod.fst).sum ≤
      ((qDifferenceIter q p (r+1)).map Prod.fst).sum := by
  rw [qDifferenceIter_weight_succ, ← list_sum_mul_left]
  apply list_sum_mono
  rintro ⟨c,l⟩ h
  have h := qDifferenceIter_mem hq hq₁ hp r h
  rw [mul_comm _ c]
  exact mul_le_mul_of_nonneg_left h.2.2.1 h.1

end KPZJT
