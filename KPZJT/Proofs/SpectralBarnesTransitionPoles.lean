import KPZJT.Proofs.SpectralBarnesSliceIntegral
import KPZJT.Proofs.SpectralBarnesReflection

noncomputable section

open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace KPZJT

def transitionLeft (a w : ℂ) : Set ℂ :=
  leftBarnesString (a+w) ∪ leftBarnesString (a-w)

def transitionRight (a w : ℂ) : Set ℂ :=
  rightBarnesString (-a+w) ∪ rightBarnesString (-a-w)

def transitionStrings (a b w : ℂ) : BromwichStrings where
  leftHeads := {a+w,a-w,b}
  rightHeads := {-a+w,-a-w,-b}

def reflectedTransitionStrings (a b w : ℂ) (sign : Bool) : BromwichStrings where
  leftHeads := if sign then {b} else {a+w,a-w,b}
  rightHeads := if sign then {-a+w,-a-w,-b} else {-b}

theorem transitionStrings_left (a b w : ℂ) :
    (transitionStrings a b w).left = transitionLeft a w ∪ leftBarnesString b := by
  simp only [BromwichStrings.left,transitionStrings,Finset.set_biUnion_insert,
    Finset.set_biUnion_singleton,transitionLeft,Set.union_assoc]

theorem transitionStrings_right (a b w : ℂ) :
    (transitionStrings a b w).right = transitionRight a w ∪ rightBarnesString (-b) := by
  simp only [BromwichStrings.right,transitionStrings,Finset.set_biUnion_insert,
    Finset.set_biUnion_singleton,transitionRight,Set.union_assoc]

theorem reflectedTransitionStrings_left (a b w : ℂ) (sign : Bool) :
    (reflectedTransitionStrings a b w sign).left =
      (if sign then ∅ else transitionLeft a w) ∪ leftBarnesString b := by
  cases sign <;> simp [BromwichStrings.left,reflectedTransitionStrings,transitionLeft,Set.union_assoc]

theorem reflectedTransitionStrings_right (a b w : ℂ) (sign : Bool) :
    (reflectedTransitionStrings a b w sign).right =
      (if sign then transitionRight a w else ∅) ∪ rightBarnesString (-b) := by
  cases sign <;> simp [BromwichStrings.right,reflectedTransitionStrings,transitionRight,Set.union_assoc]

theorem reflectedTransitionStrings_subset (a b w : ℂ) (sign : Bool) :
    (reflectedTransitionStrings a b w sign).left ⊆ (transitionStrings a b w).left ∧
    (reflectedTransitionStrings a b w sign).right ⊆ (transitionStrings a b w).right := by
  rw [reflectedTransitionStrings_left,reflectedTransitionStrings_right,transitionStrings_left,transitionStrings_right]
  cases sign <;> simp

theorem transition_boundary_disjoint {a b w : ℂ}
    (hL : w ∉ leftBarnesString (a+b)) (hR : w ∉ rightBarnesString (-(a+b))) :
    Disjoint (transitionLeft a w) (rightBarnesString (-b)) ∧
    Disjoint (leftBarnesString b) (transitionRight a w) := by
  constructor
  · apply Set.disjoint_left.mpr
    rintro z (⟨n,hn⟩|⟨n,hn⟩) ⟨m,hm⟩
    · exact hR ⟨n+m, by push_cast; linear_combination hm - hn⟩
    · exact hL ⟨n+m, by push_cast; linear_combination hn - hm⟩
  · apply Set.disjoint_left.mpr
    rintro z ⟨n,hn⟩ (⟨m,hm⟩|⟨m,hm⟩)
    · exact hL ⟨n+m, by push_cast; linear_combination hn - hm⟩
    · exact hR ⟨n+m, by push_cast; linear_combination hm - hn⟩

theorem reflectedTransitionStrings_disjoint {a b w : ℂ}
    {sign : Bool} (hb : Disjoint (leftBarnesString b) (rightBarnesString (-b)))
    (hL : w ∉ leftBarnesString (a+b)) (hR : w ∉ rightBarnesString (-(a+b))) :
    Disjoint (reflectedTransitionStrings a b w sign).left (reflectedTransitionStrings a b w sign).right := by
  obtain ⟨h₁,h₂⟩ := transition_boundary_disjoint hL hR
  rw [reflectedTransitionStrings_left,reflectedTransitionStrings_right]
  cases sign
  · simpa only [Bool.false_eq_true,ite_false,empty_union,Set.disjoint_union_left] using And.intro h₁ hb
  · simpa only [ite_true,empty_union,Set.disjoint_union_right] using And.intro h₂ hb

theorem notMem_nonpositiveIntegers_of_notMem_transitionLeft {a w z : ℂ}
    (hz : z ∉ transitionLeft a w) (sign : Bool) :
    barnesSignedTransition a w z sign true ∉ nonpositiveIntegers := by
  rintro ⟨n,hn⟩
  apply hz
  cases sign
  · exact Or.inl ⟨n,by simp [barnesSignedTransition,barnesSign] at hn; linear_combination 2*hn⟩
  · exact Or.inr ⟨n,by simp [barnesSignedTransition,barnesSign] at hn; linear_combination 2*hn⟩

theorem notMem_nonpositiveIntegers_of_notMem_transitionRight {a w z : ℂ}
    (hz : z ∉ transitionRight a w) (sign : Bool) :
    barnesSignedTransition a w z sign false ∉ nonpositiveIntegers := by
  rintro ⟨n,hn⟩
  apply hz
  cases sign
  · exact Or.inr ⟨n,by simp [barnesSignedTransition,barnesSign] at hn; linear_combination -2*hn⟩
  · exact Or.inl ⟨n,by simp [barnesSignedTransition,barnesSign] at hn; linear_combination -2*hn⟩

theorem transitionStrings_eq_barnesPoleData {d : ℕ} (q : BarnesParams (d+1)) (i : Fin d) (w : ℂ) :
    let S := transitionStrings (barnesDelta q i) (q.2.2 i.succ-2*q.2.1) w
    S.left = barnesLeftPoles q i.succ w ∪ barnesPropagatedLeft q i.succ ∧
    S.right = barnesRightPoles q i.succ w ∪ barnesPropagatedRight q i.succ := by
  dsimp only
  have hs : 0 < i.succ.val := by simp
  have he : (⟨i.succ.val-1,by omega⟩ : Fin d) = i := by ext; simp
  constructor
  · rw [transitionStrings_left,barnesLeftPoles,barnesPropagatedLeft,dite_eq_left hs,he]
    by_cases h : i.succ = Fin.last d
    · rw [ite_eq_left h, ← h,Set.union_assoc,union_self]
      rfl
    · rw [ite_eq_right h,union_empty]
      rfl
  · rw [transitionStrings_right,barnesRightPoles,barnesPropagatedRight,dite_eq_left hs,he,neg_sub]
    by_cases h : i.succ = Fin.last d
    · rw [ite_eq_left h, ← h,Set.union_assoc,union_self]
      rfl
    · rw [ite_eq_right h,union_empty]
      rfl

theorem barnes_state_gamma_clearance (a w z : ℂ) (b : Bool) {η : ℝ}
    (h : ∀ p ∈ (if b then transitionLeft a w else transitionRight a w), η ≤ dist p z) :
    ∀ (u : Bool) (n : ℕ), η/2 ≤ dist (barnesSignedTransition a w z u b) (-(n : ℂ)) := by
  intro u n
  have hDist (p c : ℂ) (hc : ‖c‖ = 1)
      (hp : p-z = 2*c*(barnesSignedTransition a w z u b+(n : ℂ)))
      (hD : η ≤ dist p z) : η/2 ≤ dist (barnesSignedTransition a w z u b) (-(n : ℂ)) := by
    rw [dist_eq_norm, hp, norm_mul, norm_mul, Complex.norm_two, hc, mul_one] at hD
    rw [dist_eq_norm,sub_neg_eq_add]
    linarith
  cases b
  · let p := -a+barnesSign u*w+2*(n : ℂ)
    have hp : p ∈ transitionRight a w := by
      cases u
      · exact Or.inr ⟨n,by simp [p,barnesSign, sub_eq_add_neg]⟩
      · exact Or.inl ⟨n,by simp [p,barnesSign]⟩
    exact hDist p 1 (by simp) (by simp [p,barnesSignedTransition,barnesSign]; ring)
      (h p (by simpa only [Bool.false_eq_true,ite_false] using hp))
  · let p := a-barnesSign u*w-2*(n : ℂ)
    have hp : p ∈ transitionLeft a w := by
      cases u
      · exact Or.inl ⟨n,by simp [p,barnesSign]⟩
      · exact Or.inr ⟨n,by simp [p,barnesSign]⟩
    exact hDist p (-1) (by simp) (by simp [p,barnesSignedTransition,barnesSign]; ring)
      (h p (by simpa only [ite_true] using hp))

private theorem move_transitionLeft (a w w' : ℂ) {p : ℂ} (hp : p ∈ transitionLeft a w') :
    ∃ q ∈ transitionLeft a w, dist p q ≤ dist w' w := by
  rcases hp with ⟨n,rfl⟩|⟨n,rfl⟩
  · exact ⟨_,Or.inl ⟨n,rfl⟩,by rw [dist_sub_right,dist_add_left]⟩
  · exact ⟨_,Or.inr ⟨n,rfl⟩,by rw [dist_sub_right,dist_sub_left]⟩

private theorem move_transitionRight (a w w' : ℂ) {p : ℂ} (hp : p ∈ transitionRight a w') :
    ∃ q ∈ transitionRight a w, dist p q ≤ dist w' w := by
  rcases hp with ⟨n,rfl⟩|⟨n,rfl⟩
  · exact ⟨_,Or.inl ⟨n,rfl⟩,by rw [dist_add_right,dist_add_left]⟩
  · exact ⟨_,Or.inr ⟨n,rfl⟩,by rw [dist_add_right,dist_sub_left]⟩

theorem reflectedTransitionStrings_stable (a b w w' : ℂ) (sgn : Bool)
    {γ : ℝ → ℂ} {l r : Set ℂ} (hγ : IsBromwichSeparator γ l r) {η : ℝ} (hη : dist w' w < η)
    (hL : (reflectedTransitionStrings a b w sgn).left ⊆ l)
    (hR : (reflectedTransitionStrings a b w sgn).right ⊆ r)
    (hGap : ∀ z ∈ (reflectedTransitionStrings a b w sgn).left ∪ (reflectedTransitionStrings a b w sgn).right,
      ∀ t, η ≤ dist z (γ t)) :
    (reflectedTransitionStrings a b w' sgn).left ⊆ l ∧
    (reflectedTransitionStrings a b w' sgn).right ⊆ r ∧
    ∀ z ∈ (reflectedTransitionStrings a b w' sgn).left ∪ (reflectedTransitionStrings a b w' sgn).right,
      ∀ t, η-dist w' w ≤ dist z (γ t) := by
  simp only [reflectedTransitionStrings_left,reflectedTransitionStrings_right] at *
  have hMovL (p : ℂ) (hp : p ∈ (if sgn then ∅ else transitionLeft a w') ∪ leftBarnesString b) :
      ∃ q ∈ (if sgn then ∅ else transitionLeft a w) ∪ leftBarnesString b, dist p q ≤ dist w' w := by
    rcases hp with hp|hp
    · by_cases h : sgn = true
      · simp [h] at hp
      · simp only [ite_eq_right h] at hp ⊢
        obtain ⟨q,hq,hpq⟩ := move_transitionLeft a w w' hp
        exact ⟨q,Or.inl hq,hpq⟩
    · exact ⟨p,Or.inr hp,by rw [dist_self]; exact dist_nonneg⟩
  have hMovR (p : ℂ) (hp : p ∈ (if sgn then transitionRight a w' else ∅) ∪ rightBarnesString (-b)) :
      ∃ q ∈ (if sgn then transitionRight a w else ∅) ∪ rightBarnesString (-b), dist p q ≤ dist w' w := by
    rcases hp with hp|hp
    · by_cases h : sgn = true
      · simp only [ite_eq_left h] at hp ⊢
        obtain ⟨q,hq,hpq⟩ := move_transitionRight a w w' hp
        exact ⟨q,Or.inl hq,hpq⟩
      · simp [h] at hp
    · exact ⟨p,Or.inr hp,by rw [dist_self]; exact dist_nonneg⟩
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,hd⟩ := hMovL p hp
    exact (mem_bromwich_side_of_close hγ (fun t => hGap q (Or.inl hq) t) (hd.trans_lt hη)).1 (hL hq)
  · intro p hp
    obtain ⟨q,hq,hd⟩ := hMovR p hp
    exact (mem_bromwich_side_of_close hγ (fun t => hGap q (Or.inr hq) t) (hd.trans_lt hη)).2 (hR hq)
  · rintro p (hp|hp) t
    · obtain ⟨q,hq,hd⟩ := hMovL p hp
      linarith [hGap q (Or.inl hq) t,dist_triangle_left q (γ t) p]
    · obtain ⟨q,hq,hd⟩ := hMovR p hp
      linarith [hGap q (Or.inr hq) t,dist_triangle_left q (γ t) p]

theorem notMem_reflectedTransition_pole {a b w z : ℂ} {sgn : Bool}
    (hz : z ∉ (reflectedTransitionStrings a b w sgn).left ∪ (reflectedTransitionStrings a b w sgn).right)
    (u : Bool) : barnesSignedTransition a w z u (!sgn) ∉ nonpositiveIntegers := by
  cases sgn
  · apply notMem_nonpositiveIntegers_of_notMem_transitionLeft
    intro h
    apply hz
    rw [reflectedTransitionStrings_left]
    exact Or.inl (Or.inl h)
  · apply notMem_nonpositiveIntegers_of_notMem_transitionRight
    intro h
    apply hz
    rw [reflectedTransitionStrings_right]
    exact Or.inr (Or.inl h)

theorem reflectedTransition_argument_clearance {a b w z : ℂ} {sgn : Bool} {η : ℝ}
    (h : ∀ p ∈ (reflectedTransitionStrings a b w sgn).left ∪ (reflectedTransitionStrings a b w sgn).right,
      η ≤ dist p z) :
    ∀ (u : Bool) (n : ℕ), η/2 ≤ dist (barnesSignedTransition a w z u (!sgn)) (-(n : ℂ)) := by
  cases sgn
  · apply barnes_state_gamma_clearance a w z true
    intro p hp
    apply h
    rw [reflectedTransitionStrings_left]
    exact Or.inl (Or.inl hp)
  · apply barnes_state_gamma_clearance a w z false
    intro p hp
    apply h
    rw [reflectedTransitionStrings_right]
    exact Or.inr (Or.inl hp)

end KPZJT
