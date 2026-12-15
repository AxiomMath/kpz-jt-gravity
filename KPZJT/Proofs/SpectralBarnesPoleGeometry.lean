module

public import KPZJT.Proofs.SpectralBarnesSeparator
import Mathlib.Topology.MetricSpace.HausdorffDistance

public section

open Set Finset MeasureTheory
open scoped Topology ENNReal

namespace KPZJT

private theorem disjoint_strings_of_nonresonance (a b : ℂ)
    (h : (b-a)/2 ∉ nonpositiveIntegers) :
    Disjoint (leftBarnesString a) (rightBarnesString b) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨n,rfl⟩ ⟨m,hm⟩
  apply h
  refine ⟨n+m, ?_⟩
  push_cast
  linear_combination (-(1/2 : ℂ)) * hm

theorem barnesRawDisjoint_at_zero {d : ℕ} (q : BarnesParams (d+1)) (hq : q ∈ barnesDomain d) (z : ℂ) :
    Disjoint (barnesLeftPoles q 0 z) (barnesRightPoles q 0 z) := by
  let a := 2*q.1+q.2.2 0
  let b := 2*q.2.1-q.2.2 (Fin.last d)
  have ha : a ∉ nonpositiveIntegers := hq.1
  have hb : b ∉ nonpositiveIntegers := hq.2.1 _
  have hz0 : ¬0 < (0 : Fin (d+1)).val := Nat.not_lt_zero _
  have hAA : Disjoint (leftBarnesString (-a)) (rightBarnesString a) :=
    disjoint_strings_of_nonresonance _ _ (by convert ha using 1; ring)
  by_cases d0 : (0 : Fin (d+1)) = Fin.last d
  · have hb0 : q.2.2 (Fin.last d) = q.2.2 0 := congrArg _ d0.symm
    have hab : (a+b)/2 = q.1+q.2.1 := by dsimp [a,b]; rw [hb0]; ring
    have hAB : Disjoint (leftBarnesString (-a)) (rightBarnesString b) :=
      disjoint_strings_of_nonresonance _ _ (by rw [sub_neg_eq_add, add_comm b, hab]; exact hq.2.2.2)
    have hBA : Disjoint (leftBarnesString (-b)) (rightBarnesString a) :=
      disjoint_strings_of_nonresonance _ _ (by rw [sub_neg_eq_add, hab]; exact hq.2.2.2)
    have hBB : Disjoint (leftBarnesString (-b)) (rightBarnesString b) :=
      disjoint_strings_of_nonresonance _ _ (by convert hb using 1; ring)
    have hL : barnesLeftPoles q 0 z = leftBarnesString (-a) ∪ leftBarnesString (-b) := by
      rw [barnesLeftPoles, dite_eq_right hz0, ite_eq_left d0]
      rw [show -2*q.1-q.2.2 0 = -a by dsimp [a]; ring,
        show q.2.2 (Fin.last d)-2*q.2.1 = -b by dsimp [b]; ring]
    have hR : barnesRightPoles q 0 z = rightBarnesString a ∪ rightBarnesString b := by
      rw [barnesRightPoles, dite_eq_right hz0, ite_eq_left d0]
    rw [hL,hR, Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    exact ⟨⟨hAA,hAB⟩,⟨hBA,hBB⟩⟩
  · have hL : barnesLeftPoles q 0 z = leftBarnesString (-a) := by
      rw [barnesLeftPoles, dite_eq_right hz0, ite_eq_right d0, Set.union_empty]
      congr 1
      dsimp [a]
      ring
    have hR : barnesRightPoles q 0 z = rightBarnesString a := by
      rw [barnesRightPoles, dite_eq_right hz0, ite_eq_right d0, Set.union_empty]
    exact hL ▸ hR ▸ hAA

theorem barnesEffectiveDisjoint_of_raw {d : ℕ} (q : BarnesParams (d+1)) (i : Fin (d+1)) (z : ℂ)
    (h : Disjoint (barnesLeftPoles q i z) (barnesRightPoles q i z)) :
    Disjoint (barnesEffectiveLeft q i z) (barnesEffectiveRight q i z) := by
  apply Set.disjoint_left.mpr
  intro w hl hr
  change w ∈ barnesLeftPoles q i z ∨ w ∈ barnesPropagatedLeft q i \ barnesRightPoles q i z at hl
  change w ∈ barnesRightPoles q i z ∨
    w ∈ barnesPropagatedRight q i \ (barnesLeftPoles q i z ∪ barnesPropagatedLeft q i) at hr
  rcases hl with hl | hl <;> rcases hr with hr | hr
  · exact Set.disjoint_left.mp h hl hr
  · exact hr.2 (Or.inl hl)
  · exact hl.2 hr
  · exact hr.2 (Or.inr hl.1)

theorem barnesRawDisjoint_succ {d : ℕ} (q : BarnesParams (d+1)) (i : Fin d) (z : ℂ)
    (hz : z ∉ barnesCollision q i.castSucc) :
    Disjoint (barnesLeftPoles q i.succ z) (barnesRightPoles q i.succ z) := by
  have hh : i.castSucc.val < d := i.isLt
  unfold barnesCollision at hz
  rw [dite_eq_left hh, mem_ofPred_eq] at hz
  exact Set.disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hz)

theorem barnesPoles_with_propagation_disjoint_at_zero {d : ℕ} (q : BarnesParams (d+1))
    (hq : q ∈ barnesDomain d) (z : ℂ) :
    Disjoint (barnesLeftPoles q 0 z ∪ barnesPropagatedLeft q 0)
      (barnesRightPoles q 0 z ∪ barnesPropagatedRight q 0) := by
  let a := 2*q.1+q.2.2 0
  let b := 2*q.2.1-q.2.2 0
  have h0 : ¬0 < (0 : Fin (d+1)).val := Nat.not_lt_zero _
  have ha : (a - -a)/2 ∉ nonpositiveIntegers := by
    convert hq.1 using 1 <;> dsimp [a] <;> ring
  have hb : (b - -b)/2 ∉ nonpositiveIntegers := by
    convert hq.2.1 0 using 1 <;> dsimp [b] <;> ring
  have hab : (b - -a)/2 ∉ nonpositiveIntegers := by
    convert hq.2.2.2 using 1 <;> dsimp [a,b] <;> ring
  have hba : (a - -b)/2 ∉ nonpositiveIntegers := by
    convert hq.2.2.2 using 1 <;> dsimp [a,b] <;> ring
  have hL : barnesLeftPoles q 0 z ∪ barnesPropagatedLeft q 0 =
      leftBarnesString (-a) ∪ leftBarnesString (-b) := by
    unfold barnesLeftPoles barnesPropagatedLeft
    rw [dite_eq_right h0,
      show -2*q.1-q.2.2 0 = -a by dsimp [a]; ring,
      show q.2.2 0-2*q.2.1 = -b by dsimp [b]; ring]
    split_ifs with hh
    · rw [← hh, show q.2.2 0-2*q.2.1 = -b by dsimp [b]; ring,
        union_assoc, union_self]
    · rw [Set.union_empty]
  have hR : barnesRightPoles q 0 z ∪ barnesPropagatedRight q 0 =
      rightBarnesString a ∪ rightBarnesString b := by
    unfold barnesRightPoles barnesPropagatedRight
    rw [dite_eq_right h0]
    change (rightBarnesString a ∪ (if (0 : Fin (d+1)) = Fin.last d then _ else ∅)) ∪
      rightBarnesString b = _
    split_ifs with hh
    · rw [← hh, union_assoc, union_self]
    · rw [Set.union_empty]
  rw [hL,hR, Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
  exact ⟨⟨disjoint_strings_of_nonresonance _ _ ha, disjoint_strings_of_nonresonance _ _ hab⟩,
    ⟨disjoint_strings_of_nonresonance _ _ hba, disjoint_strings_of_nonresonance _ _ hb⟩⟩

theorem barnesPoles_with_propagation_disjoint_succ {d : ℕ} (q : BarnesParams (d+1))
    (hq : q ∈ barnesDomain d) (i : Fin d) (z : ℂ) (hz : z ∉ barnesAvoidance q i.castSucc) :
    Disjoint (barnesLeftPoles q i.succ z ∪ barnesPropagatedLeft q i.succ)
      (barnesRightPoles q i.succ z ∪ barnesPropagatedRight q i.succ) := by
  let a := barnesDelta q i
  let b := q.2.2 i.succ-2*q.2.1
  have hab : a+b = q.2.2 i.castSucc-2*q.2.1 := by dsimp [a,b,barnesDelta]; ring
  have hnL : z ∉ leftBarnesString (a+b) := by
    rw [hab]
    exact fun h => hz (Or.inl (Or.inr h))
  have hnR : z ∉ rightBarnesString (-(a+b)) := by
    rw [hab, neg_sub]
    exact fun h => hz (Or.inr h)
  have hbb : Disjoint (leftBarnesString b) (rightBarnesString (-b)) :=
    disjoint_strings_of_nonresonance _ _ (by
      convert hq.2.1 i.succ using 1 <;> dsimp [b] <;> ring)
  have hLR : Disjoint (leftBarnesString (a+z) ∪ leftBarnesString (a-z)) (rightBarnesString (-b)) := by
    apply Set.disjoint_left.mpr
    rintro w (⟨n,hn⟩|⟨n,hn⟩) ⟨m,hm⟩
    · exact hnR ⟨n+m, by push_cast; linear_combination hm - hn⟩
    · exact hnL ⟨n+m, by push_cast; linear_combination hn - hm⟩
  have hRL : Disjoint (leftBarnesString b) (rightBarnesString (-a+z) ∪ rightBarnesString (-a-z)) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨n,hn⟩ (⟨m,hm⟩|⟨m,hm⟩)
    · exact hnL ⟨n+m, by push_cast; linear_combination hn - hm⟩
    · exact hnR ⟨n+m, by push_cast; linear_combination hm - hn⟩
  have hs : 0 < i.succ.val := by simp
  have he : (⟨i.succ.val-1, by omega⟩ : Fin d) = i := by ext; simp
  rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
  refine ⟨⟨barnesRawDisjoint_succ q i z (fun h => hz (Or.inl (Or.inl h))), ?_⟩, ?_, ?_⟩
  · rw [barnesLeftPoles, dite_eq_left hs, he, Set.disjoint_union_left]
    refine ⟨?_, ?_⟩
    · simpa [b,barnesPropagatedRight, neg_sub] using hLR
    · split_ifs with hlast
      · simpa [b,barnesPropagatedRight, neg_sub, hlast] using hbb
      · simp
  · rw [barnesRightPoles, dite_eq_left hs, he, Set.disjoint_union_right]
    refine ⟨hRL, ?_⟩
    split_ifs with hlast
    · simpa [b,barnesPropagatedLeft, neg_sub, hlast] using hbb
    · simp
  · simpa [b,barnesPropagatedLeft,barnesPropagatedRight,neg_sub] using hbb

/-- A finite list of affine functions suffices for the heads of the two sets of strings. -/
theorem exists_barnes_affine_pole_heads {d : ℕ} (q : BarnesParams (d+1)) (i : Fin (d+1)) :
    ∃ left right : Finset (ℂ × ℂ),
      (∀ h ∈ left ∪ right, h.1 = 0 ∨ h.1 = 1 ∨ h.1 = -1) ∧
      (∀ z : ℂ, barnesLeftPoles q i z ∪ barnesPropagatedLeft q i =
        ⋃ h ∈ left, leftBarnesString (h.1*z+h.2)) ∧
      (∀ z : ℂ, barnesRightPoles q i z ∪ barnesPropagatedRight q i =
        ⋃ h ∈ right, rightBarnesString (h.1*z+h.2)) := by
  classical
  let b := 2*q.2.1-q.2.2 i
  have hbL : barnesPropagatedLeft q i = leftBarnesString (-b) := by
    rw [barnesPropagatedLeft]
    congr 1
    dsimp only [b]
    ring
  have hbR : barnesPropagatedRight q i = rightBarnesString b := rfl
  have hbL' : (if i = Fin.last d then leftBarnesString (q.2.2 (Fin.last d)-2*q.2.1) else ∅) ∪
      barnesPropagatedLeft q i = leftBarnesString (-b) := by
    rw [hbL]
    split_ifs with h
    · rw [show -b = q.2.2 (Fin.last d)-2*q.2.1 by dsimp only [b]; rw [h]; ring,union_self]
    · simp
  have hbR' : (if i = Fin.last d then rightBarnesString (2*q.2.1-q.2.2 (Fin.last d)) else ∅) ∪
      barnesPropagatedRight q i = rightBarnesString b := by
    rw [hbR]
    split_ifs with h
    · rw [show b = 2*q.2.1-q.2.2 (Fin.last d) by dsimp only [b]; rw [h],union_self]
    · simp
  by_cases hi : 0 < i.val
  · let a := barnesDelta q ⟨i.val-1, by omega⟩
    refine ⟨{(1,a),(-1,a),(0,-b)},{(1,-a),(-1,-a),(0,b)},?_,?_,?_⟩
    · intro h hh
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with ((rfl|rfl|rfl)|(rfl|rfl|rfl)) <;> simp
    · intro z
      rw [barnesLeftPoles,dite_eq_left hi,Set.union_assoc, hbL']
      simp only [Finset.set_biUnion_insert, Finset.set_biUnion_singleton, one_mul, neg_one_mul,
        zero_mul, zero_add, add_comm z, neg_add_eq_sub, Set.union_assoc, a]
    · intro z
      rw [barnesRightPoles,dite_eq_left hi,Set.union_assoc, hbR']
      simp only [Finset.set_biUnion_insert, Finset.set_biUnion_singleton, one_mul, neg_one_mul,
        zero_mul, zero_add, add_comm z, neg_add_eq_sub, Set.union_assoc, a]
  · let a := 2*q.1+q.2.2 0
    refine ⟨{(0,-a),(0,-b)},{(0,a),(0,b)},?_,?_,?_⟩
    · intro h hh
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hh
      rcases hh with ((rfl|rfl)|(rfl|rfl)) <;> simp
    · intro z
      rw [barnesLeftPoles,dite_eq_right hi,Set.union_assoc,hbL']
      simp only [Finset.set_biUnion_insert, Finset.set_biUnion_singleton, zero_mul, zero_add]
      rw [show -a = -2*q.1-q.2.2 0 by dsimp only [a]; ring]
    · intro z
      rw [barnesRightPoles,dite_eq_right hi,Set.union_assoc,hbR']
      simp only [Finset.set_biUnion_insert, Finset.set_biUnion_singleton, zero_mul, zero_add, a]

private theorem exists_barnesAffinePair_gap (p q : ℂ × ℂ) {S H : Set ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hSafe : ∀ z ∈ S, ∀ w ∈ H, δ ≤ dist z w)
    (hHit : ∀ z : ℂ, p.1*z+p.2 = q.1*z+q.2 → z ∈ H) :
    ∃ η : ℝ, 0 < η ∧ ∀ z ∈ S, η ≤ dist (p.1*z+p.2) (q.1*z+q.2) := by
  by_cases hEmpty : S.Nonempty
  · by_cases hSlope : p.1 = q.1
    · have hIntercept : p.2 ≠ q.2 := by
        intro hIntercept
        obtain ⟨z,hz⟩ := hEmpty
        have hc : p.1*z+p.2 = q.1*z+q.2 := by rw [hSlope,hIntercept]
        exact hδ.not_ge (by simpa only [dist_self] using hSafe z hz z (hHit z hc))
      refine ⟨dist p.2 q.2,dist_pos.mpr hIntercept,fun z _ => ?_⟩
      rw [hSlope,dist_add_left]
    · let w := (q.2-p.2)/(p.1-q.1)
      have hDiff : ∀ z : ℂ, (p.1*z+p.2)-(q.1*z+q.2) = (p.1-q.1)*(z-w) := by
        intro z
        dsimp only [w]
        rw [mul_sub, mul_div_cancel₀ _ (sub_ne_zero.mpr hSlope)]
        ring
      have hW : w ∈ H := hHit w (sub_eq_zero.mp (by rw [hDiff, sub_self, mul_zero]))
      refine ⟨‖p.1-q.1‖*δ, mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hSlope)) hδ,
        fun z hz => ?_⟩
      rw [dist_eq_norm, hDiff, norm_mul, ← dist_eq_norm z w]
      exact mul_le_mul_of_nonneg_left (hSafe z hz w hW) (norm_nonneg _)
  · exact ⟨1,zero_lt_one, fun z hz => (hEmpty ⟨z,hz⟩).elim⟩

theorem exists_barnesAffine_cross_gap (L R : Finset (ℂ × ℂ)) {S H : Set ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hSafe : ∀ z ∈ S, ∀ w ∈ H, δ ≤ dist z w)
    (hHit : ∀ p ∈ L, ∀ q ∈ R, ∀ z : ℂ, p.1*z+p.2 = q.1*z+q.2 → z ∈ H) :
    ∃ η : ℝ, 0 < η ∧ ∀ z ∈ S, ∀ p ∈ L, ∀ q ∈ R,
      η ≤ dist (p.1*z+p.2) (q.1*z+q.2) := by
  classical
  have hEach (v : (ℂ × ℂ) × (ℂ × ℂ)) (hv : v ∈ L ×ˢ R) :
      ∃ η : ℝ, 0 < η ∧ ∀ z ∈ S, η ≤ dist (v.1.1*z+v.1.2) (v.2.1*z+v.2.2) :=
    exists_barnesAffinePair_gap _ _ hδ hSafe (hHit _ (Finset.mem_product.mp hv).1 _
      (Finset.mem_product.mp hv).2)
  have aux (P : Finset ((ℂ × ℂ) × (ℂ × ℂ))) (hP : P ⊆ L ×ˢ R) :
      ∃ η : ℝ, 0 < η ∧ ∀ v ∈ P, ∀ z ∈ S, η ≤ dist (v.1.1*z+v.1.2) (v.2.1*z+v.2.2) := by
    induction P using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | insert v P hV ih =>
      obtain ⟨η,hη,hη'⟩ := ih (fun p hp => hP (Finset.mem_insert_of_mem hp))
      obtain ⟨c,hc,hc'⟩ := hEach v (hP (Finset.mem_insert_self _ _))
      refine ⟨min η c,lt_min hη hc,?_⟩
      intro p hp z hz
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact (min_le_right _ _).trans (hc' z hz)
      · exact (min_le_left _ _).trans (hη' p hp z hz)
  obtain ⟨η,hη,hη'⟩ := aux (L ×ˢ R) (Finset.Subset.refl _)
  exact ⟨η,hη,fun z hz p hp q hq =>
    hη' (p,q) (Finset.mem_product.mpr ⟨hp,hq⟩) z hz⟩

private def unitLeftString (a : ℂ) : Set ℂ := range (fun n : ℕ => a-(n : ℂ))
private def unitRightString (a : ℂ) : Set ℂ := range (fun n : ℕ => a+(n : ℂ))

private theorem transition_collision_subset {a z : ℂ} (ha : a ∉ nonnegativeIntegers) :
    ((leftBarnesString (a+z) ∪ leftBarnesString (a-z)) ∩
      (rightBarnesString (-a+z) ∪ rightBarnesString (-a-z))).Nonempty →
    z ∈ unitLeftString a ∪ unitRightString (-a) := by
  rintro ⟨w, hl, hr⟩
  rcases hl with ⟨n,hn⟩ | ⟨n,hn⟩ <;> rcases hr with ⟨m,hm⟩ | ⟨m,hm⟩
  · exact False.elim (ha ⟨n+m, by push_cast; linear_combination (hm-hn)/2⟩)
  · exact Or.inr ⟨n+m, by push_cast; linear_combination -(hn-hm)/2⟩
  · exact Or.inl ⟨n+m, by push_cast; linear_combination (hn-hm)/2⟩
  · exact False.elim (ha ⟨n+m, by push_cast; linear_combination (hm-hn)/2⟩)

private theorem terminal_collision_subset {a b z : ℂ}
    (ha : a ∉ nonnegativeIntegers) (hb : -b ∉ nonpositiveIntegers) :
    (((leftBarnesString (a+z) ∪ leftBarnesString (a-z)) ∪ leftBarnesString b) ∩
      ((rightBarnesString (-a+z) ∪ rightBarnesString (-a-z)) ∪ rightBarnesString (-b))).Nonempty →
    z ∈ (unitLeftString a ∪ unitRightString (-a)) ∪
      (leftBarnesString (a+b) ∪ rightBarnesString (-(a+b))) := by
  rintro ⟨w, hl, hr⟩
  rcases hl with hl | hl <;> rcases hr with hr | hr
  · exact Or.inl (transition_collision_subset ha ⟨w,hl,hr⟩)
  · rcases hl with ⟨n,hn⟩ | ⟨n,hn⟩
    · obtain ⟨m,hm⟩ := hr
      exact Or.inr (Or.inr ⟨n+m, by push_cast; linear_combination -(hn-hm)⟩)
    · obtain ⟨m,hm⟩ := hr
      exact Or.inr (Or.inl ⟨n+m, by push_cast; linear_combination hn-hm⟩)
  · obtain ⟨n,hn⟩ := hl
    rcases hr with ⟨m,hm⟩ | ⟨m,hm⟩
    · exact Or.inr (Or.inl ⟨n+m, by push_cast; linear_combination hn-hm⟩)
    · exact Or.inr (Or.inr ⟨n+m, by push_cast; linear_combination hm-hn⟩)
  · obtain ⟨n,hn⟩ := hl
    obtain ⟨m,hm⟩ := hr
    exact False.elim (hb ⟨n+m, by push_cast; linear_combination (hn-hm)/2⟩)

/-- At each level the future pinches lie on four one-sided arithmetic strings. -/
theorem barnesCollision_subset_strings {d : ℕ} (q : BarnesParams (d+1))
    (hq : q ∈ barnesDomain d) (i : Fin d) :
    barnesCollision q i.castSucc ⊆
      (range fun n : ℕ => barnesDelta q i - (n : ℂ)) ∪
      (range fun n : ℕ => -barnesDelta q i + (n : ℂ)) ∪
      (barnesPropagatedLeft q i.castSucc ∪ barnesPropagatedRight q i.castSucc) := by
  let a := barnesDelta q i
  let b := q.2.2 (Fin.last d)-2*q.2.1
  have hh : i.castSucc.val < d := i.isLt
  intro z hz
  unfold barnesCollision at hz
  rw [dite_eq_left hh, mem_ofPred_eq] at hz
  have hi : ⟨i.castSucc.val,hh⟩ = i := Fin.ext rfl
  rw [hi] at hz
  have hs : 0 < i.succ.val := by simp
  have ha : a ∉ nonnegativeIntegers := hq.2.2.1 i
  have hb : -b ∉ nonpositiveIntegers := by
    convert hq.2.1 (Fin.last d) using 1
    dsimp [b]
    ring
  have he : (⟨i.succ.val-1, by omega⟩ : Fin d) = i := by ext; simp
  by_cases hlast : i.succ = Fin.last d
  · have hab : a+b = q.2.2 i.castSucc-2*q.2.1 := by
      dsimp [a,b,barnesDelta]
      rw [hlast]
      ring
    rw [barnesLeftPoles, barnesRightPoles, dite_eq_left hs, dite_eq_left hs, ite_eq_left hlast, ite_eq_left hlast,
      he] at hz
    have hr : 2*q.2.1-q.2.2 (Fin.last d) = -b := by dsimp [b]; ring
    rw [hr] at hz
    have H := terminal_collision_subset ha hb hz
    change z ∈ unitLeftString a ∪ unitRightString (-a) ∪
      (leftBarnesString (q.2.2 i.castSucc-2*q.2.1) ∪
        rightBarnesString (2*q.2.1-q.2.2 i.castSucc))
    rw [hab, show -(q.2.2 i.castSucc-2*q.2.1) = 2*q.2.1-q.2.2 i.castSucc by ring] at H
    exact H
  · rw [barnesLeftPoles, barnesRightPoles, dite_eq_left hs, dite_eq_left hs, ite_eq_right hlast, ite_eq_right hlast,
      he, Set.union_empty, Set.union_empty] at hz
    exact Or.inl (transition_collision_subset ha hz)

theorem transition_strings_subset_barnesCollision {d : ℕ} (q : BarnesParams (d+1)) (i : Fin d) :
    (range fun n : ℕ => barnesDelta q i - (n : ℂ)) ∪
      (range fun n : ℕ => -barnesDelta q i + (n : ℂ)) ⊆ barnesCollision q i.castSucc := by
  intro z hz
  have hlt : i.castSucc.val < d := i.isLt
  have hs : 0 < i.succ.val := by simp
  have he : (⟨i.succ.val-1, by omega⟩ : Fin d) = i := by ext; simp
  rw [barnesCollision,dite_eq_left hlt,mem_ofPred_eq,show (⟨i.castSucc.val,hlt⟩ : Fin d) = i from Fin.ext rfl,
    barnesLeftPoles, barnesRightPoles, dite_eq_left hs, dite_eq_left hs, he]
  rcases hz with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · refine ⟨(n : ℂ), Or.inl (Or.inr ⟨0,by push_cast; ring⟩),
      Or.inl (Or.inl ⟨n,by ring⟩)⟩
  · refine ⟨-(n : ℂ), Or.inl (Or.inl ⟨n,by ring⟩),
      Or.inl (Or.inr ⟨0,by push_cast; ring⟩)⟩

theorem barnesAvoidance_castSucc_eq {d : ℕ} (q : BarnesParams (d+1))
    (hq : q ∈ barnesDomain d) (i : Fin d) :
    barnesAvoidance q i.castSucc =
      ((range fun n : ℕ => barnesDelta q i - (n : ℂ)) ∪
        (range fun n : ℕ => -barnesDelta q i + (n : ℂ))) ∪
      barnesPropagatedLeft q i.castSucc ∪ barnesPropagatedRight q i.castSucc := by
  rw [barnesAvoidance]
  apply Set.Subset.antisymm
  · rintro z ((hz|hz)|hz)
    · rcases barnesCollision_subset_strings q hq i hz with hz|(hz|hz)
      · exact Or.inl (Or.inl hz)
      · exact Or.inl (Or.inr hz)
      · exact Or.inr hz
    · exact Or.inl (Or.inr hz)
    · exact Or.inr hz
  · exact Set.union_subset_union_left _ (Set.union_subset_union_left _
      (transition_strings_subset_barnesCollision q i))

@[expose] def realStrip (B : ℝ) : Set ℂ := {z | |z.re| ≤ B}

private theorem arithmetic_string_finite_in_strip (a : ℂ) (s B : ℝ) (hs : s ≠ 0) :
    (range (fun n : ℕ => a+(s : ℂ)*(n : ℂ)) ∩ realStrip B).Finite := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((B+|a.re|)/|s|)
  refine ((Set.finite_lt_nat N).image (fun n : ℕ => a+(s : ℂ)*(n : ℂ))).subset ?_
  rintro z ⟨⟨n,rfl⟩,hn⟩
  change |(a+(s : ℂ)*(n : ℂ)).re| ≤ B at hn
  rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.natCast_re] at hn
  refine ⟨n, ?_, rfl⟩
  change n < N
  have hh₀ := abs_sub_le (a.re+s*(n : ℝ)) 0 (a.re)
  rw [sub_zero,zero_sub,abs_neg, add_sub_cancel_left, abs_mul s (n : ℝ), abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)] at hh₀
  have hh : (n : ℝ) ≤ (B+|a.re|)/|s| :=
    (le_div_iff₀ (abs_pos.mpr hs)).mpr (by linarith)
  exact_mod_cast hh.trans_lt hN

theorem leftString_finite_in_strip (a : ℂ) (B : ℝ) :
    (leftBarnesString a ∩ realStrip B).Finite := by
  convert arithmetic_string_finite_in_strip a (-2) B (by norm_num) using 2
  · ext z
    apply exists_congr
    intro n
    change a-2*(n : ℂ) = z ↔ a+(((-2 : ℝ) : ℂ))*(n : ℂ) = z
    have h : a-2*(n : ℂ) = a+(((-2 : ℝ) : ℂ))*(n : ℂ) := by push_cast; ring
    rw [h]

theorem rightString_finite_in_strip (a : ℂ) (B : ℝ) :
    (rightBarnesString a ∩ realStrip B).Finite := by
  convert arithmetic_string_finite_in_strip a 2 B (by norm_num) using 2
  simp [rightBarnesString]

private theorem unitLeftString_finite_in_strip (a : ℂ) (B : ℝ) :
    (unitLeftString a ∩ realStrip B).Finite := by
  convert arithmetic_string_finite_in_strip a (-1) B (by norm_num) using 2
  simp [unitLeftString, sub_eq_add_neg]

private theorem unitRightString_finite_in_strip (a : ℂ) (B : ℝ) :
    (unitRightString a ∩ realStrip B).Finite := by
  convert arithmetic_string_finite_in_strip a 1 B (by norm_num) using 2
  simp [unitRightString]

theorem finite_union_in_strip {S T : Set ℂ} {B : ℝ}
    (hS : (S ∩ realStrip B).Finite) (hT : (T ∩ realStrip B).Finite) :
    ((S ∪ T) ∩ realStrip B).Finite := by
  rw [Set.union_inter_distrib_right]
  exact hS.union hT

theorem barnesAvoidance_finite_in_strip {d : ℕ} (q : BarnesParams (d+1))
    (hq : q ∈ barnesDomain d) (i : Fin (d+1)) (B : ℝ) :
    (barnesAvoidance q i ∩ {z | |z.re| ≤ B}).Finite := by
  change (barnesAvoidance q i ∩ realStrip B).Finite
  unfold barnesAvoidance
  refine finite_union_in_strip
    (finite_union_in_strip ?_ (leftString_finite_in_strip _ _)) (rightString_finite_in_strip _ _)
  by_cases hi : i.val < d
  · let j : Fin d := ⟨i.val, hi⟩
    have hj : j.castSucc = i := Fin.ext rfl
    have H := barnesCollision_subset_strings q hq j
    rw [hj] at H
    exact (finite_union_in_strip
      (finite_union_in_strip (unitLeftString_finite_in_strip _ _) (unitRightString_finite_in_strip _ _))
      (finite_union_in_strip (leftString_finite_in_strip _ _) (rightString_finite_in_strip _ _))).subset
        (Set.inter_subset_inter_left _ H)
  · rw [barnesCollision, dite_eq_right hi, empty_inter]
    exact Set.finite_empty

private theorem leftRaw_finite_in_strip {d : ℕ} (q : BarnesParams (d+1))
    (i : Fin (d+1)) (z : ℂ) (B : ℝ) :
    (barnesLeftPoles q i z ∩ realStrip B).Finite := by
  unfold barnesLeftPoles
  apply finite_union_in_strip
  · split
    · exact finite_union_in_strip (leftString_finite_in_strip _ _) (leftString_finite_in_strip _ _)
    · exact leftString_finite_in_strip _ _
  · split
    · exact leftString_finite_in_strip _ _
    · rw [empty_inter]; exact Set.finite_empty

private theorem rightRaw_finite_in_strip {d : ℕ} (q : BarnesParams (d+1))
    (i : Fin (d+1)) (z : ℂ) (B : ℝ) :
    (barnesRightPoles q i z ∩ realStrip B).Finite := by
  unfold barnesRightPoles
  apply finite_union_in_strip
  · split
    · exact finite_union_in_strip (rightString_finite_in_strip _ _) (rightString_finite_in_strip _ _)
    · exact rightString_finite_in_strip _ _
  · split
    · exact rightString_finite_in_strip _ _
    · rw [empty_inter]; exact Set.finite_empty

private theorem finite_effectiveLeft_in_strip {d : ℕ} (q : BarnesParams (d+1))
    (i : Fin (d+1)) (z : ℂ) (B : ℝ) :
    (barnesEffectiveLeft q i z ∩ realStrip B).Finite := by
  apply (finite_union_in_strip (leftRaw_finite_in_strip q i z B) (leftString_finite_in_strip _ _)).subset
  intro w hw
  refine ⟨?_, hw.2⟩
  exact hw.1.elim Or.inl (fun h => Or.inr h.1)

private theorem finite_effectiveRight_in_strip {d : ℕ} (q : BarnesParams (d+1))
    (i : Fin (d+1)) (z : ℂ) (B : ℝ) :
    (barnesEffectiveRight q i z ∩ realStrip B).Finite := by
  apply (finite_union_in_strip (rightRaw_finite_in_strip q i z B) (rightString_finite_in_strip _ _)).subset
  intro w hw
  refine ⟨?_, hw.2⟩
  exact hw.1.elim Or.inl (fun h => Or.inr h.1)

theorem bddAbove_re_image_leftString (a : ℂ) : BddAbove (Complex.re '' leftBarnesString a) := by
  refine ⟨a.re, ?_⟩
  rintro _ ⟨w,⟨n,rfl⟩,rfl⟩
  norm_num [Complex.sub_re, Complex.mul_re, Complex.natCast_re]

theorem bddBelow_re_image_rightString (a : ℂ) : BddBelow (Complex.re '' rightBarnesString a) := by
  refine ⟨a.re, ?_⟩
  rintro _ ⟨w,⟨n,rfl⟩,rfl⟩
  norm_num [Complex.add_re, Complex.mul_re, Complex.natCast_re]

private theorem effectiveLeft_bddAbove {d : ℕ} (q : BarnesParams (d+1)) (i : Fin (d+1)) (z : ℂ) :
    BddAbove (Complex.re '' barnesEffectiveLeft q i z) := by
  have hl : BddAbove (Complex.re '' barnesLeftPoles q i z) := by
    rw [barnesLeftPoles, image_union]
    apply BddAbove.union
    · split
      · rw [image_union]
        exact (bddAbove_re_image_leftString _).union (bddAbove_re_image_leftString _)
      · exact bddAbove_re_image_leftString _
    · split
      · exact bddAbove_re_image_leftString _
      · simp
  rw [barnesEffectiveLeft, image_union]
  exact hl.union ((bddAbove_re_image_leftString _).mono (Set.image_mono diff_subset))

private theorem effectiveRight_bddBelow {d : ℕ} (q : BarnesParams (d+1)) (i : Fin (d+1)) (z : ℂ) :
    BddBelow (Complex.re '' barnesEffectiveRight q i z) := by
  have hr : BddBelow (Complex.re '' barnesRightPoles q i z) := by
    rw [barnesRightPoles, image_union]
    apply BddBelow.union
    · split
      · rw [image_union]
        exact (bddBelow_re_image_rightString _).union (bddBelow_re_image_rightString _)
      · exact bddBelow_re_image_rightString _
    · split
      · exact bddBelow_re_image_rightString _
      · simp
  rw [barnesEffectiveRight, image_union]
  exact hr.union ((bddBelow_re_image_rightString _).mono (Set.image_mono diff_subset))

/-- A separating contour exists for each fixed admissible prefix, with a smooth
parametrization and avoidance of the future collision locations. -/
theorem exists_barnesSlice_separator {d : ℕ} (q : BarnesParams (d+1)) (hq : q ∈ barnesDomain d)
    (i : Fin (d+1)) (z : ℂ) (hp : Disjoint (barnesLeftPoles q i z) (barnesRightPoles q i z)) :
    ∃ k : ℝ, ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧
      IsBromwichSeparator (barnesShearedGraph k f) (barnesShearedLeft k f) (barnesShearedRight k f) ∧
      barnesEffectiveLeft q i z ⊆ barnesShearedLeft k f ∧
      barnesEffectiveRight q i z ⊆ barnesShearedRight k f ∧
      Disjoint (range (barnesShearedGraph k f)) (barnesAvoidance q i) := by
  obtain ⟨A,hA⟩ := effectiveLeft_bddAbove q i z
  obtain ⟨B,hB⟩ := effectiveRight_bddBelow q i z
  let D := |A|+|B|+1
  refine exists_barnesShearedGraph_of_finite_strip _ _ _ D (by positivity) ?_ ?_
    (barnesEffectiveDisjoint_of_raw q i z hp) ?_
  · intro v hv
    have h := hA (mem_image_of_mem _ hv)
    dsimp [D]
    linarith [le_abs_self A, abs_nonneg B]
  · intro v hv
    have h := hB (mem_image_of_mem _ hv)
    dsimp [D]
    linarith [neg_le_abs B, abs_nonneg A]
  · exact finite_union_in_strip
      (finite_union_in_strip (finite_effectiveLeft_in_strip q i z D) (finite_effectiveRight_in_strip q i z D))
      (barnesAvoidance_finite_in_strip q hq i D)

@[expose] def imStripBounded (S : Set ℂ) : Prop := ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ S, |z.im| ≤ B

theorem imStripBounded_union {S T : Set ℂ} (hS : imStripBounded S) (hT : imStripBounded T) :
    imStripBounded (S ∪ T) := by
  obtain ⟨A,hA,hB⟩ := hS
  obtain ⟨B,hB₀,hB₁⟩ := hT
  exact ⟨max A B, hA.trans (le_max_left _ _), fun z hz => hz.elim
    (fun h => (hB z h).trans (le_max_left _ _)) (fun h => (hB₁ z h).trans (le_max_right _ _))⟩

theorem imStripBounded_mono {S T : Set ℂ} (h : imStripBounded T) (hst : S ⊆ T) :
    imStripBounded S := by
  obtain ⟨B,h₀,h₁⟩ := h
  exact ⟨B,h₀,fun z hz => h₁ z (hst hz)⟩

theorem imStripBounded_empty : imStripBounded ∅ :=
  ⟨0, le_rfl, by simp⟩

theorem imStripBounded_left (a : ℂ) : imStripBounded (leftBarnesString a) := by
  refine ⟨|a.im|, abs_nonneg _, ?_⟩
  rintro _ ⟨n,rfl⟩
  simp [Complex.sub_im, Complex.mul_im]

theorem imStripBounded_right (a : ℂ) : imStripBounded (rightBarnesString a) := by
  refine ⟨|a.im|, abs_nonneg _, ?_⟩
  rintro _ ⟨n,rfl⟩
  simp [Complex.add_im, Complex.mul_im]

private theorem imStripBounded_unitLeft (a : ℂ) : imStripBounded (unitLeftString a) := by
  refine ⟨|a.im|, abs_nonneg _, ?_⟩
  rintro _ ⟨n,rfl⟩
  simp

private theorem imStripBounded_unitRight (a : ℂ) : imStripBounded (unitRightString a) := by
  refine ⟨|a.im|, abs_nonneg _, ?_⟩
  rintro _ ⟨n,rfl⟩
  simp

private theorem imStripBounded_effective_left {d : ℕ} (q : BarnesParams (d+1))
    (i : Fin (d+1)) (z : ℂ) : imStripBounded (barnesEffectiveLeft q i z) := by
  unfold barnesEffectiveLeft barnesLeftPoles
  apply imStripBounded_union
  · apply imStripBounded_union
    · split
      · exact imStripBounded_union (imStripBounded_left _) (imStripBounded_left _)
      · exact imStripBounded_left _
    · split
      · exact imStripBounded_left _
      · exact imStripBounded_empty
  · exact imStripBounded_mono (imStripBounded_left _) Set.sdiff_subset

private theorem imStripBounded_effective_right {d : ℕ} (q : BarnesParams (d+1))
    (i : Fin (d+1)) (z : ℂ) : imStripBounded (barnesEffectiveRight q i z) := by
  unfold barnesEffectiveRight barnesRightPoles
  apply imStripBounded_union
  · apply imStripBounded_union
    · split
      · exact imStripBounded_union (imStripBounded_right _) (imStripBounded_right _)
      · exact imStripBounded_right _
    · split
      · exact imStripBounded_right _
      · exact imStripBounded_empty
  · exact imStripBounded_mono (imStripBounded_right _) Set.sdiff_subset

theorem imStripBounded_avoidance {d : ℕ} (q : BarnesParams (d+1)) (hq : q ∈ barnesDomain d)
    (i : Fin (d+1)) : imStripBounded (barnesAvoidance q i) := by
  unfold barnesAvoidance
  refine imStripBounded_union (imStripBounded_union ?_ (imStripBounded_left _)) (imStripBounded_right _)
  by_cases hi : i.val < d
  · let j : Fin d := ⟨i.val, hi⟩
    have hj : j.castSucc = i := Fin.ext rfl
    have H := barnesCollision_subset_strings q hq j
    rw [hj] at H
    exact imStripBounded_mono (imStripBounded_union
      (imStripBounded_union (imStripBounded_unitLeft _) (imStripBounded_unitRight _))
      (imStripBounded_union (imStripBounded_left _) (imStripBounded_right _))) H
  · rw [barnesCollision, dite_eq_right hi]
    exact imStripBounded_empty

theorem fixed_separator_clearance {γ : ℝ → ℂ} {l r S : Set ℂ}
    (hγ : IsBromwichSeparator γ l r) (hs : ∀ B, (S ∩ realStrip B).Finite)
    (hi : imStripBounded S) (hd : Disjoint S (range γ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ S, ∀ t : ℝ, δ ≤ dist z (γ t) := by
  obtain ⟨Y,hY,hi⟩ := hi
  obtain ⟨T,hT,xLeft,xRight,hLeft,hRight⟩ := hγ.verticalTails
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((Complex.continuous_re.comp hγ.continuous).continuousOn :
      ContinuousOn (fun t => (γ t).re) (Icc (-T) T))
  let A := max B (max |xLeft| |xRight|)
  have hA : ∀ t, |(γ t).re| ≤ A := by
    intro t
    by_cases ht : t ∈ Icc (-T) T
    · exact ((by simpa only [Real.norm_eq_abs, Function.comp_apply] using hB t ht : |(γ t).re| ≤ B)).trans (le_max_left _ _)
    · have ht' : t ≤ -T ∨ T ≤ t := by
        by_contra! h
        exact ht ⟨h.1.le,h.2.le⟩
      rcases ht' with h | h
      · rw [hLeft t h]
        simpa [Complex.add_re, Complex.mul_re, A] using
          (le_max_left |xLeft| |xRight|).trans (le_max_right B (max |xLeft| |xRight|))
      · rw [hRight t h]
        simpa [Complex.add_re, Complex.mul_re, A] using
          (le_max_right |xLeft| |xRight|).trans (le_max_right B (max |xLeft| |xRight|))
  let R := max T (Y+1)
  let K := γ '' Icc (-R) R
  have hK : IsCompact K := isCompact_Icc.image hγ.continuous
  have hdis : Disjoint (S ∩ realStrip (A+1)) K :=
    hd.mono inter_subset_left (image_subset_range _ _)
  obtain ⟨δ,hδ,hc⟩ := Metric.exists_pos_forall_lt_edist (hs (A+1)).isCompact hK.isClosed hdis
  refine ⟨min (δ : ℝ) 1, lt_min (by exact_mod_cast hδ) zero_lt_one, fun z hz t => ?_⟩
  by_cases hz' : z ∈ realStrip (A+1)
  · by_cases ht : t ∈ Icc (-R) R
    · have H := hc z ⟨hz,hz'⟩ (γ t) (mem_image_of_mem γ ht)
      have hi := ENNReal.toReal_mono (edist_ne_top z (γ t)) H.le
      exact (min_le_left _ _).trans (by simpa [edist_dist] using hi)
    · have hR : t ≤ -R ∨ R ≤ t := by
        by_contra! h
        exact ht ⟨h.1.le,h.2.le⟩
      have hy : (γ t).im = t := by
        rcases hR with h | h
        · rw [hLeft t (h.trans (neg_le_neg (le_max_left _ _)))]
          simp [Complex.add_im, Complex.mul_im]
        · rw [hRight t ((le_max_left _ _).trans h)]
          simp [Complex.add_im, Complex.mul_im]
      have hnorm : |z.im-t| ≤ dist z (γ t) := by
        rw [dist_eq_norm]
        simpa only [Complex.sub_im, hy] using Complex.abs_im_le_norm (z-γ t)
      have hbig : 1 ≤ |z.im-t| := by
        have H := abs_sub_le t z.im 0
        rw [sub_zero, sub_zero, abs_sub_comm t] at H
        have ht₀ : Y+1 ≤ |t| := by
          rcases hR with ht' | ht'
          · have H := le_max_right T (Y+1)
            linarith [neg_le_abs t]
          · exact (le_max_right _ _).trans (ht'.trans (le_abs_self _))
        linarith [hi z hz]
      exact (min_le_right _ _).trans (hbig.trans hnorm)
  · have hn : A+1 < |z.re| := not_le.mp hz'
    have H := abs_sub_le z.re (γ t).re 0
    rw [sub_zero, sub_zero] at H
    have hnorm : |z.re-(γ t).re| ≤ dist z (γ t) := by
      rw [dist_eq_norm]
      simpa only [Complex.sub_re] using Complex.abs_re_le_norm (z-γ t)
    exact (min_le_right _ _).trans ((by linarith [hA t] : 1 ≤ |z.re-(γ t).re|).trans hnorm)

/-- For a fixed prefix, the smooth slice can be chosen at positive distance
from all assigned poles and all possible next-level pinches. -/
theorem exists_barnesSlice_separator_clearance {d : ℕ} (q : BarnesParams (d+1)) (hq : q ∈ barnesDomain d)
    (i : Fin (d+1)) (z : ℂ) (hp : Disjoint (barnesLeftPoles q i z) (barnesRightPoles q i z)) :
    ∃ k : ℝ, ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧
      IsBromwichSeparator (barnesShearedGraph k f) (barnesShearedLeft k f) (barnesShearedRight k f) ∧
      barnesEffectiveLeft q i z ⊆ barnesShearedLeft k f ∧
      barnesEffectiveRight q i z ⊆ barnesShearedRight k f ∧ Disjoint (range (barnesShearedGraph k f)) (barnesAvoidance q i) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ barnesEffectiveLeft q i z ∪ barnesEffectiveRight q i z ∪ barnesAvoidance q i,
        ∀ r : ℝ, δ ≤ dist w (barnesShearedGraph k f r) := by
  obtain ⟨k,f,hf,hγ,hL,hR,hH⟩ := exists_barnesSlice_separator q hq i z hp
  refine ⟨k,f,hf,hγ,hL,hR,hH,?_⟩
  apply fixed_separator_clearance hγ
  · intro B
    exact finite_union_in_strip
      (finite_union_in_strip (finite_effectiveLeft_in_strip q i z B) (finite_effectiveRight_in_strip q i z B))
      (barnesAvoidance_finite_in_strip q hq i B)
  · exact imStripBounded_union
      (imStripBounded_union (imStripBounded_effective_left q i z) (imStripBounded_effective_right q i z))
      (imStripBounded_avoidance q hq i)
  · apply Set.disjoint_left.mpr
    intro w hw hγw
    rcases hw with (hw | hw) | hw
    · have H := hL hw
      rw [range_barnesShearedGraph, mem_ofPred_eq] at hγw
      exact (show w.re < f (barnesShearHeight k w) from H).ne hγw
    · have H := hR hw
      rw [range_barnesShearedGraph, mem_ofPred_eq] at hγw
      exact (show f (barnesShearHeight k w) < w.re from H).ne hγw.symm
    · exact Set.disjoint_left.mp hH hγw hw

private theorem barnesString_add_dist {z z' a : ℂ} {F : ℂ → ℕ → ℂ}
    (hF : ∀ b n, F b n = b + F 0 n) (h : a ∈ range (F z)) :
    ∃ b ∈ range (F z'), dist a b ≤ dist z z' := by
  rcases h with ⟨n,rfl⟩
  exact ⟨F z' n, mem_range_self _, by rw [hF z, hF z', dist_add_right]⟩

private theorem barnesString_pair_dist {a z z' w : ℂ} {F : ℂ → ℕ → ℂ}
    (hF : ∀ b n, F b n = b + F 0 n) (hw : w ∈ range (F (a+z)) ∪ range (F (a-z))) :
    ∃ v ∈ range (F (a+z')) ∪ range (F (a-z')), dist w v ≤ dist z z' := by
  rcases hw with hw | hw
  · obtain ⟨v,hv,h⟩ := barnesString_add_dist (z' := a+z') hF hw
    exact ⟨v,Or.inl hv,h.trans_eq (dist_add_left _ _ _)⟩
  · obtain ⟨v,hv,h⟩ := barnesString_add_dist (z' := a-z') hF hw
    refine ⟨v,Or.inr hv,h.trans_eq ?_⟩
    rw [sub_eq_add_neg, sub_eq_add_neg, dist_add_left, dist_neg_neg]

theorem barnesRaw_poles_stable {d : ℕ} (q : BarnesParams (d+1))
    (i : Fin (d+1)) (z z' : ℂ) :
    (∀ w ∈ barnesLeftPoles q i z, ∃ w' ∈ barnesLeftPoles q i z', dist w w' ≤ dist z z') ∧
    (∀ w ∈ barnesRightPoles q i z, ∃ w' ∈ barnesRightPoles q i z', dist w w' ≤ dist z z') := by
  constructor
  · unfold barnesLeftPoles
    by_cases hi : 0 < i.val
    · simp only [dite_eq_left hi]
      intro w hw
      rcases hw with hw | hw
      · obtain ⟨v,hv,h⟩ := barnesString_pair_dist (z' := z')
          (F := fun b n => b-2*(n : ℂ)) (fun b n => by rw [zero_sub, sub_eq_add_neg]) hw
        exact ⟨v,Or.inl hv,h⟩
      · exact ⟨w,Or.inr hw,by rw [dist_self]; exact dist_nonneg⟩
    · simp only [dite_eq_right hi]
      exact fun w hw => ⟨w,hw,by rw [dist_self]; exact dist_nonneg⟩
  · unfold barnesRightPoles
    by_cases hi : 0 < i.val
    · simp only [dite_eq_left hi]
      intro w hw
      rcases hw with hw | hw
      · obtain ⟨v,hv,h⟩ := barnesString_pair_dist (z' := z')
          (F := fun b n => b+2*(n : ℂ)) (fun b n => by rw [zero_add]) hw
        exact ⟨v,Or.inl hv,h⟩
      · exact ⟨w,Or.inr hw,by rw [dist_self]; exact dist_nonneg⟩
    · simp only [dite_eq_right hi]
      exact fun w hw => ⟨w,hw,by rw [dist_self]; exact dist_nonneg⟩

theorem mem_bromwich_side_of_close {γ : ℝ → ℂ} {l r : Set ℂ}
    (hγ : IsBromwichSeparator γ l r) {v w : ℂ} {δ : ℝ}
    (hv : ∀ t : ℝ, δ ≤ dist v (γ t)) (hw : dist w v < δ) :
    (v ∈ l → w ∈ l) ∧ (v ∈ r → w ∈ r) := by
  have hball : Metric.ball v δ ⊆ (range γ)ᶜ := by
    rintro _ hm ⟨t,rfl⟩
    exact (not_lt_of_ge (hv t)) (by simpa [dist_comm] using hm)
  have hδ : 0 < δ := dist_nonneg.trans_lt hw
  have hp : IsPreconnected (Metric.ball v δ) := (convex_ball v δ).isPreconnected
  have hv' := Metric.mem_ball_self hδ (x := v)
  have hW : w ∈ connectedComponentIn ((range γ)ᶜ) v :=
    hp.subset_connectedComponentIn hv' hball hw
  constructor
  · intro hl
    obtain ⟨u,_,hU⟩ := hγ.components.2.2.1
    rw [hU] at hl ⊢
    rw [connectedComponentIn_eq hl]
    exact hW
  · intro hr
    obtain ⟨u,_,hU⟩ := hγ.components.2.2.2
    rw [hU] at hr ⊢
    rw [connectedComponentIn_eq hr]
    exact hW

/-- A fixed separator continues to work on a neighborhood of its reference prefix. -/
theorem barnesSlice_separator_stable {d : ℕ} (q : BarnesParams (d+1)) (i : Fin (d+1))
    {γ : ℝ → ℂ} {l r : Set ℂ} (hγ : IsBromwichSeparator γ l r) {z z' : ℂ} {δ : ℝ}
    (hL : barnesLeftPoles q i z ∪ barnesPropagatedLeft q i ⊆ l)
    (hR : barnesRightPoles q i z ∪ barnesPropagatedRight q i ⊆ r)
    (hδ : ∀ w ∈ (barnesLeftPoles q i z ∪ barnesPropagatedLeft q i) ∪
      (barnesRightPoles q i z ∪ barnesPropagatedRight q i) ∪ barnesAvoidance q i,
      ∀ t : ℝ, δ ≤ dist w (γ t))
    (hz : dist z' z < δ) :
    (barnesLeftPoles q i z' ∪ barnesPropagatedLeft q i ⊆ l) ∧
    (barnesRightPoles q i z' ∪ barnesPropagatedRight q i ⊆ r) ∧
    (∀ w ∈ (barnesLeftPoles q i z' ∪ barnesPropagatedLeft q i) ∪
      (barnesRightPoles q i z' ∪ barnesPropagatedRight q i) ∪ barnesAvoidance q i,
      ∀ t : ℝ, δ - dist z' z ≤ dist w (γ t)) := by
  obtain ⟨hmoveL,hmoveR⟩ := barnesRaw_poles_stable q i z' z
  have hpL w (hw : w ∈ barnesLeftPoles q i z') :
      ∃ v ∈ l, dist w v ≤ dist z' z ∧ ∀ t, δ ≤ dist v (γ t) := by
    obtain ⟨v,hv,h⟩ := hmoveL w hw
    exact ⟨v,hL (Or.inl hv),h,hδ v (Or.inl (Or.inl (Or.inl hv)))⟩
  have hpR w (hw : w ∈ barnesRightPoles q i z') :
      ∃ v ∈ r, dist w v ≤ dist z' z ∧ ∀ t, δ ≤ dist v (γ t) := by
    obtain ⟨v,hv,h⟩ := hmoveR w hw
    exact ⟨v,hR (Or.inl hv),h,hδ v (Or.inl (Or.inr (Or.inl hv)))⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro w (hw|hw)
    · obtain ⟨v,hv,h,hv'⟩ := hpL w hw
      exact (mem_bromwich_side_of_close hγ hv' (h.trans_lt hz)).1 hv
    · exact hL (Or.inr hw)
  · rintro w (hw|hw)
    · obtain ⟨v,hv,h,hv'⟩ := hpR w hw
      exact (mem_bromwich_side_of_close hγ hv' (h.trans_lt hz)).2 hv
    · exact hR (Or.inr hw)
  · rintro w (((hw|hw)|(hw|hw))|hw) t
    · obtain ⟨v,_,h,hv'⟩ := hpL w hw
      linarith [hv' t, dist_triangle_left v (γ t) w]
    · linarith [dist_nonneg (x := z') (y := z), hδ w (Or.inl (Or.inl (Or.inr hw))) t]
    · obtain ⟨v,_,h,hv'⟩ := hpR w hw
      linarith [hv' t, dist_triangle_left v (γ t) w]
    · linarith [dist_nonneg (x := z') (y := z), hδ w (Or.inl (Or.inr (Or.inr hw))) t]
    · linarith [dist_nonneg (x := z') (y := z), hδ w (Or.inr hw) t]

/-- When the preceding point avoids the propagated strings, no pole needs to change sides. -/
theorem exists_barnesSlice_separator_with_propagation {d : ℕ} (q : BarnesParams (d+1))
    (hq : q ∈ barnesDomain d) (i : Fin (d+1)) (z : ℂ)
    (hp : Disjoint (barnesLeftPoles q i z ∪ barnesPropagatedLeft q i)
      (barnesRightPoles q i z ∪ barnesPropagatedRight q i)) :
    ∃ k : ℝ, ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧
      IsBromwichSeparator (barnesShearedGraph k f) (barnesShearedLeft k f) (barnesShearedRight k f) ∧
      (barnesLeftPoles q i z ∪ barnesPropagatedLeft q i) ⊆ barnesShearedLeft k f ∧
      (barnesRightPoles q i z ∪ barnesPropagatedRight q i) ⊆ barnesShearedRight k f ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ (barnesLeftPoles q i z ∪ barnesPropagatedLeft q i) ∪
        (barnesRightPoles q i z ∪ barnesPropagatedRight q i) ∪ barnesAvoidance q i,
        ∀ t : ℝ, δ ≤ dist w (barnesShearedGraph k f t) := by
  have hL : barnesEffectiveLeft q i z = barnesLeftPoles q i z ∪ barnesPropagatedLeft q i := by
    unfold barnesEffectiveLeft
    rw [sdiff_eq_left.mpr (hp.mono subset_union_right subset_union_left)]
  have hR : barnesEffectiveRight q i z = barnesRightPoles q i z ∪ barnesPropagatedRight q i := by
    unfold barnesEffectiveRight
    rw [sdiff_eq_left.mpr (hp.symm.mono subset_union_right subset_rfl)]
  obtain ⟨k,f,hf,hγ,hl,hr,_,δ,hδ,hgap⟩ := exists_barnesSlice_separator_clearance q hq i z
    (hp.mono subset_union_left subset_union_left)
  exact ⟨k,f,hf,hγ,hL ▸ hl,hR ▸ hr,δ,hδ,by simpa only [hL,hR] using hgap⟩

end KPZJT
