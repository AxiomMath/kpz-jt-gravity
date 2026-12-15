module

public import KPZJT.Proofs.SpectralBarnesPoleGeometry

public section

noncomputable section

open Set

namespace KPZJT

private def MovesWithin (S T : Set ℂ) (a : ℝ) : Prop :=
  ∀ z ∈ S, ∃ w ∈ T, dist z w ≤ a

private theorem MovesWithin.mono {S T : Set ℂ} {a b : ℝ} (h : MovesWithin S T a) (hab : a ≤ b) :
    MovesWithin S T b := by
  intro z hz
  obtain ⟨w,hw,hzw⟩ := h z hz
  exact ⟨w,hw,hzw.trans hab⟩

private theorem MovesWithin.union {S T U V : Set ℂ} {a : ℝ}
    (h : MovesWithin S T a) (h' : MovesWithin U V a) : MovesWithin (S ∪ U) (T ∪ V) a := by
  rintro z (hz|hz)
  · obtain ⟨w,hw,hzw⟩ := h z hz
    exact ⟨w,Or.inl hw,hzw⟩
  · obtain ⟨w,hw,hzw⟩ := h' z hz
    exact ⟨w,Or.inr hw,hzw⟩

private theorem movesWithin_empty (a : ℝ) : MovesWithin ∅ ∅ a := by simp [MovesWithin]

private theorem movesWithin_string (c c' : ℂ) (v : ℕ → ℂ) {a : ℝ} (h : dist c c' ≤ a) :
    MovesWithin (range fun n => c+v n) (range fun n => c'+v n) a := by
  rintro z ⟨n,rfl⟩
  exact ⟨_, mem_range_self n, by rwa [dist_add_right]⟩

private theorem movesWithin_left (c c' : ℂ) {a : ℝ} (h : dist c c' ≤ a) :
    MovesWithin (leftBarnesString c) (leftBarnesString c') a := by
  simpa only [leftBarnesString,sub_eq_add_neg] using movesWithin_string c c' (fun n => -(2*(n : ℂ))) h

private theorem movesWithin_right (c c' : ℂ) {a : ℝ} (h : dist c c' ≤ a) :
    MovesWithin (rightBarnesString c) (rightBarnesString c') a :=
  movesWithin_string c c' (fun n => 2*(n : ℂ)) h

private theorem dist_two_mul_le {z w : ℂ} {a : ℝ} (h : dist z w ≤ a) :
    dist (2*z) (2*w) ≤ 2*a := by
  rw [dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_two, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left h two_pos.le

private theorem barnesDelta_dist_le {d : ℕ} {q q' : BarnesParams (d+1)} {a : ℝ}
    (h : ∀ i, dist (q'.2.2 i) (q.2.2 i) ≤ a) (i : Fin d) :
    dist (barnesDelta q' i) (barnesDelta q i) ≤ 2*a := by
  unfold barnesDelta
  have hD := dist_sub_sub_le (q'.2.2 i.castSucc) (q'.2.2 i.succ) (q.2.2 i.castSucc) (q.2.2 i.succ)
  linarith [h i.castSucc,h i.succ]

private theorem moved_barnes_sets {d : ℕ} {q q' : BarnesParams (d+1)}
    {a : ℝ} (ha : 0 ≤ a)
    (hu : dist q'.1 q.1 ≤ a) (hv : dist q'.2.1 q.2.1 ≤ a)
    (hTilt : ∀ i, dist (q'.2.2 i) (q.2.2 i) ≤ a) (i : Fin (d+1)) (z : ℂ) :
    MovesWithin (barnesLeftPoles q' i z ∪ barnesPropagatedLeft q' i)
      (barnesLeftPoles q i z ∪ barnesPropagatedLeft q i) (3*a) ∧
    MovesWithin (barnesRightPoles q' i z ∪ barnesPropagatedRight q' i)
      (barnesRightPoles q i z ∪ barnesPropagatedRight q i) (3*a) := by
  have hBL (j : Fin (d+1)) : dist (q'.2.2 j-2*q'.2.1) (q.2.2 j-2*q.2.1) ≤ 3*a := by
    linarith [dist_sub_sub_le (q'.2.2 j) (2*q'.2.1) (q.2.2 j) (2*q.2.1),
      dist_two_mul_le hv,hTilt j]
  have hBR (j : Fin (d+1)) : dist (2*q'.2.1-q'.2.2 j) (2*q.2.1-q.2.2 j) ≤ 3*a := by
    linarith [dist_sub_sub_le (2*q'.2.1) (q'.2.2 j) (2*q.2.1) (q.2.2 j),
      dist_two_mul_le hv,hTilt j]
  have hAL : dist (-2*q'.1-q'.2.2 0) (-2*q.1-q.2.2 0) ≤ 3*a := by
    have h := dist_two_mul_le hu
    rw [← dist_neg_neg, ← neg_mul, ← neg_mul] at h
    linarith [dist_sub_sub_le (-2*q'.1) (q'.2.2 0) (-2*q.1) (q.2.2 0),h,hTilt 0]
  have hAR : dist (2*q'.1+q'.2.2 0) (2*q.1+q.2.2 0) ≤ 3*a := by
    linarith [dist_add_add_le (2*q'.1) (q'.2.2 0) (2*q.1) (q.2.2 0),dist_two_mul_le hu,hTilt 0]
  constructor
  · unfold barnesLeftPoles barnesPropagatedLeft
    refine MovesWithin.union (MovesWithin.union ?_ ?_) (movesWithin_left _ _ (hBL i))
    · split_ifs with hi
      · apply MovesWithin.union <;> apply movesWithin_left
        · rw [dist_add_right]
          exact (barnesDelta_dist_le hTilt _).trans (by linarith)
        · rw [dist_sub_right]
          exact (barnesDelta_dist_le hTilt _).trans (by linarith)
      · exact movesWithin_left _ _ hAL
    · split_ifs
      · exact movesWithin_left _ _ (hBL _)
      · exact movesWithin_empty _
  · unfold barnesRightPoles barnesPropagatedRight
    refine MovesWithin.union (MovesWithin.union ?_ ?_) (movesWithin_right _ _ (hBR i))
    · split_ifs with hi
      · apply MovesWithin.union <;> apply movesWithin_right
        · rw [dist_add_right,dist_neg_neg]
          exact (barnesDelta_dist_le hTilt _).trans (by linarith)
        · rw [dist_sub_right,dist_neg_neg]
          exact (barnesDelta_dist_le hTilt _).trans (by linarith)
      · exact movesWithin_right _ _ hAR
    · split_ifs
      · exact movesWithin_right _ _ (hBR _)
      · exact movesWithin_empty _

private theorem moved_barnesAvoidance {d : ℕ} {q q' : BarnesParams (d+1)}
    (hq : q ∈ barnesDomain d) (hq' : q' ∈ barnesDomain d) {a : ℝ} (ha : 0 ≤ a)
    (hu : dist q'.1 q.1 ≤ a) (hv : dist q'.2.1 q.2.1 ≤ a)
    (hTilt : ∀ i, dist (q'.2.2 i) (q.2.2 i) ≤ a) (i : Fin (d+1)) :
    MovesWithin (barnesAvoidance q' i) (barnesAvoidance q i) (3*a) := by
  have hL (j : Fin (d+1)) : MovesWithin (barnesPropagatedLeft q' j) (barnesPropagatedLeft q j) (3*a) :=
    movesWithin_left _ _ (by
      linarith [dist_sub_sub_le (q'.2.2 j) (2*q'.2.1) (q.2.2 j) (2*q.2.1),dist_two_mul_le hv,hTilt j])
  have hR (j : Fin (d+1)) : MovesWithin (barnesPropagatedRight q' j) (barnesPropagatedRight q j) (3*a) :=
    movesWithin_right _ _ (by
      linarith [dist_sub_sub_le (2*q'.2.1) (q'.2.2 j) (2*q.2.1) (q.2.2 j),dist_two_mul_le hv,hTilt j])
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have hNot : ¬(Fin.last d).val < d := by simp
    simp only [barnesAvoidance,barnesCollision,dite_eq_right hNot,empty_union]
    exact (hL _).union (hR _)
  · rw [barnesAvoidance_castSucc_eq q' hq',barnesAvoidance_castSucc_eq q hq]
    refine MovesWithin.union (MovesWithin.union (MovesWithin.union ?_ ?_) (hL _)) (hR _)
    · simp_rw [sub_eq_add_neg]
      exact movesWithin_string _ _ (fun n => -(n : ℂ)) ((barnesDelta_dist_le hTilt _).trans (by linarith))
    · exact movesWithin_string _ _ (fun n => (n : ℂ)) (by
        rw [dist_neg_neg]
        exact (barnesDelta_dist_le hTilt _).trans (by linarith))

/-- A fixed slice preserves its full left and right assignments and clearance under a
uniform perturbation of the Barnes parameters. -/
theorem barnesSlice_separator_stable_parameters {d : ℕ} {q q' : BarnesParams (d+1)}
    (hq : q ∈ barnesDomain d) (hq' : q' ∈ barnesDomain d)
    (i : Fin (d+1)) {γ : ℝ → ℂ} {l r : Set ℂ} (hγ : IsBromwichSeparator γ l r)
    {z : ℂ} {δ a : ℝ} (ha : 0 ≤ a) (hsmall : 3*a < δ)
    (hu : dist q'.1 q.1 ≤ a) (hv : dist q'.2.1 q.2.1 ≤ a)
    (hTilt : ∀ i, dist (q'.2.2 i) (q.2.2 i) ≤ a)
    (hL : barnesLeftPoles q i z ∪ barnesPropagatedLeft q i ⊆ l)
    (hR : barnesRightPoles q i z ∪ barnesPropagatedRight q i ⊆ r)
    (hδ : ∀ w ∈ (barnesLeftPoles q i z ∪ barnesPropagatedLeft q i) ∪
      (barnesRightPoles q i z ∪ barnesPropagatedRight q i) ∪ barnesAvoidance q i,
      ∀ t, δ ≤ dist w (γ t)) :
    (barnesLeftPoles q' i z ∪ barnesPropagatedLeft q' i ⊆ l) ∧
    (barnesRightPoles q' i z ∪ barnesPropagatedRight q' i ⊆ r) ∧
    (∀ w ∈ (barnesLeftPoles q' i z ∪ barnesPropagatedLeft q' i) ∪
      (barnesRightPoles q' i z ∪ barnesPropagatedRight q' i) ∪ barnesAvoidance q' i, ∀ t,
      δ-3*a ≤ dist w (γ t)) := by
  obtain ⟨hMoveL,hMoveR⟩ := moved_barnes_sets ha hu hv hTilt i z
  have hMove := (hMoveL.union hMoveR).union (moved_barnesAvoidance hq hq' ha hu hv hTilt i)
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨v,hv,hvw⟩ := hMoveL w hw
    exact (mem_bromwich_side_of_close hγ (fun t => hδ v (Or.inl (Or.inl hv)) t)
      (hvw.trans_lt hsmall)).1 (hL hv)
  · intro w hw
    obtain ⟨v,hv,hvw⟩ := hMoveR w hw
    exact (mem_bromwich_side_of_close hγ (fun t => hδ v (Or.inl (Or.inr hv)) t)
      (hvw.trans_lt hsmall)).2 (hR hv)
  · intro w hw t
    obtain ⟨v,hv,hvw⟩ := hMove w hw
    linarith [hδ v hv t,dist_triangle_left v (γ t) w]

end KPZJT
