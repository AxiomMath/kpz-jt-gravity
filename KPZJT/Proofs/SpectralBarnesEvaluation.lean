import KPZJT.Proofs.SpectralBarnesTransferStep
import KPZJT.Proofs.SpectralBarnesContinuation
import KPZJT.Proofs.SpectralBarnesExistence
import KPZJT.Proofs.BarnesDescentProof
import KPZJT.Proofs.BarnesReflectedBound

noncomputable section

open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace KPZJT

set_option maxHeartbeats 1500000

private theorem barnes_gaussian_differentiable {d : ℕ} (tau : Fin (d+1) → ℝ)
    (q : BarnesParams (d+1)) (i : Fin (d+1)) : Differentiable ℂ (barnesGaussianFactor tau q i) := by
  unfold barnesGaussianFactor
  exact ((show Differentiable ℂ (fun z : ℂ =>
    Complex.exp (((tau i/4 : ℝ) : ℂ)*((q.2.2 i)^2+z^2))) by fun_prop).mul
    Complex.differentiable_one_div_Gamma).mul (Complex.differentiable_one_div_Gamma.comp differentiable_neg)

private theorem barnesRightBoundary_differentiableOn {d : ℕ} (q : BarnesParams (d+1)) :
    DifferentiableOn ℂ (barnesRightBoundary q) (barnesPropagatedPoles q (Fin.last d))ᶜ := by
  intro z hz
  have hGood (a : Bool) (n : ℕ) :
      q.2.1-(q.2.2 (Fin.last d)+barnesSign a*z)/2 ≠ -(n : ℂ) := by
    intro h
    apply hz
    cases a
    · exact Or.inl ⟨n,by simp [barnesSign] at h; linear_combination -2*h⟩
    · exact Or.inr ⟨n,by simp [barnesSign] at h; linear_combination 2*h⟩
  unfold barnesRightBoundary
  refine (DifferentiableAt.fun_finsetProd (𝕜 := ℂ)
    (f := fun a w => Complex.Gamma (q.2.1-(q.2.2 (Fin.last d)+barnesSign a*w)/2)) ?_).differentiableWithinAt
  intro a _
  let A := fun w => q.2.1-(q.2.2 (Fin.last d)+barnesSign a*w)/2
  have hA : DifferentiableAt ℂ A z := by unfold A; fun_prop
  exact (Complex.differentiableAt_Gamma (A z) (hGood a)).comp z hA

private structure BarnesSuffix {d : ℕ} (q : BarnesParams (d+1)) (i : Fin (d+1)) where
  value : ℂ → ℂ
  tail : HasBoundedStripTails value
  holomorphic : DifferentiableOn ℂ value (barnesPropagatedPoles q i)ᶜ

private def barnesSuffix_last {d : ℕ} (q : BarnesParams (d+1)) : BarnesSuffix q (Fin.last d) :=
  ⟨barnesRightBoundary q,barnesRightBoundary_hasBoundedStripTails q,barnesRightBoundary_differentiableOn q⟩

private theorem barnesSuffix_step_exists {d : ℕ} (tau : Fin (d+1) → ℝ) (htau : ∀ i, 0 < tau i)
    (q : BarnesParams (d+1)) (hq : q ∈ barnesDomain d) (i : Fin d) (S : BarnesSuffix q i.succ) :
    ∃ H : BarnesSuffix q i.castSucc,
      ∀ w, w ∉ barnesAvoidance q i.castSucc →
        ∀ (γ : ℝ → ℂ) (l r : Set ℂ), IsBromwichSeparator γ l r →
          barnesEffectiveLeft q i.succ w ⊆ l → barnesEffectiveRight q i.succ w ⊆ r →
          H.value w = ∫ t, deriv γ t • (barnesTransitionKernel q i w (γ t) *
            (barnesGaussianFactor tau q i.succ (γ t) * S.value (γ t))) := by
  obtain ⟨J,hTail,hHol,hEq⟩ := exists_barnesTransfer_step barnesReflectedPart_bound tau htau q hq i S.tail S.holomorphic
  exact ⟨⟨J,hTail,hHol⟩,hEq⟩

private def barnesSuffix_all {d : ℕ} (tau : Fin (d+1) → ℝ) (htau : ∀ i, 0 < tau i)
    (q : BarnesParams (d+1)) (hq : q ∈ barnesDomain d) (i : Fin (d+1)) : BarnesSuffix q i :=
  Fin.reverseInduction (barnesSuffix_last q) (fun j S => (barnesSuffix_step_exists tau htau q hq j S).choose) i

private def firstBarnesStrings {d : ℕ} (q : BarnesParams (d+1)) : BromwichStrings where
  leftHeads := {-2*q.1-q.2.2 0,q.2.2 0-2*q.2.1}
  rightHeads := {2*q.1+q.2.2 0,2*q.2.1-q.2.2 0}

private theorem firstBarnesStrings_eq {d : ℕ} (q : BarnesParams (d+1)) :
    (firstBarnesStrings q).left = barnesLeftPoles q 0 0 ∪ barnesPropagatedLeft q 0 ∧
    (firstBarnesStrings q).right = barnesRightPoles q 0 0 ∪ barnesPropagatedRight q 0 := by
  have h0 : ¬0 < (0 : Fin (d+1)).val := Nat.not_lt_zero _
  constructor
  · unfold firstBarnesStrings BromwichStrings.left barnesLeftPoles barnesPropagatedLeft
    simp only [Finset.set_biUnion_insert,Finset.set_biUnion_singleton,dite_eq_right h0]
    split_ifs with h
    · rw [← h,Set.union_assoc,union_self]
    · rw [union_empty]
  · unfold firstBarnesStrings BromwichStrings.right barnesRightPoles barnesPropagatedRight
    simp only [Finset.set_biUnion_insert,Finset.set_biUnion_singleton,dite_eq_right h0]
    split_ifs with h
    · rw [← h,Set.union_assoc,union_self]
    · rw [union_empty]

private theorem firstBarnesIntegral_independent {d : ℕ} (tau : Fin (d+1) → ℝ) (htau : ∀ i, 0 < tau i)
    (q : BarnesParams (d+1)) (hq : q ∈ barnesDomain d) (H : BarnesSuffix q 0) :
    ∃ value : ℂ, ∀ (γ : ℝ → ℂ) (l r : Set ℂ), IsBromwichSeparator γ l r →
      barnesEffectiveLeft q 0 0 ⊆ l → barnesEffectiveRight q 0 0 ⊆ r →
      (∫ t, deriv γ t • (barnesLeftBoundary q (γ t) * (barnesGaussianFactor tau q 0 (γ t)*H.value (γ t)))) = value := by
  let S := firstBarnesStrings q
  obtain ⟨hL,hR⟩ := firstBarnesStrings_eq q
  have hDis : Disjoint S.left S.right := by
    dsimp only [S]
    rw [hL,hR]
    exact barnesPoles_with_propagation_disjoint_at_zero q hq 0
  obtain ⟨γ₀,l₀,r₀,hγ₀,_,hl₀,hr₀,_⟩ := S.exists_separator hDis
  let f := fun z => barnesLeftBoundary q z * (barnesGaussianFactor tau q 0 z * H.value z)
  have hDecay : HasGaussianStripDecay f :=
    ((barnesGaussianFactor_hasGaussianStripDecay tau q 0 (htau _)).mul_boundedStripTails H.tail).mul_boundedStripTails_left
      (barnesLeftBoundary_hasBoundedStripTails q)
  have hHol : DifferentiableOn ℂ f (S.left ∪ S.right)ᶜ := by
    have hHolH : DifferentiableOn ℂ H.value (S.left ∪ S.right)ᶜ := by
      apply H.holomorphic.mono
      intro z hz hp
      apply hz
      dsimp only [S]
      rw [hL,hR]
      exact hp.elim (fun h => Or.inl (Or.inr h)) (fun h => Or.inr (Or.inr h))
    refine DifferentiableOn.mul ?_ ((barnes_gaussian_differentiable tau q 0).differentiableOn.mul hHolH)
    intro z hz
    have hGood (a : Bool) (n : ℕ) : q.1+(q.2.2 0+barnesSign a*z)/2 ≠ -(n : ℂ) := by
      intro h
      apply hz
      cases a
      · apply Or.inr
        simp only [S,firstBarnesStrings,BromwichStrings.right,Finset.set_biUnion_insert,Finset.set_biUnion_singleton]
        exact Or.inl ⟨n,by simp [barnesSign] at h; linear_combination 2*h⟩
      · apply Or.inl
        simp only [S,firstBarnesStrings,BromwichStrings.left,Finset.set_biUnion_insert,Finset.set_biUnion_singleton]
        exact Or.inl ⟨n,by simp [barnesSign] at h; linear_combination -2*h⟩
    unfold barnesLeftBoundary
    refine (DifferentiableAt.fun_finsetProd (𝕜 := ℂ)
      (f := fun a w => Complex.Gamma (q.1+(q.2.2 0+barnesSign a*w)/2)) ?_).differentiableWithinAt
    intro a _
    let A := fun w => q.1+(q.2.2 0+barnesSign a*w)/2
    have hA : DifferentiableAt ℂ A z := by unfold A; fun_prop
    exact (Complex.differentiableAt_Gamma (A z) (hGood a)).comp z hA
  refine ⟨∫ t, deriv γ₀ t • f (γ₀ t),fun γ l r hγ hl hr => ?_⟩
  have hLfull : S.left ⊆ l := by
    dsimp only [S]
    rw [hL]
    unfold barnesEffectiveLeft at hl
    rwa [sdiff_eq_left.mpr ((barnesPoles_with_propagation_disjoint_at_zero q hq 0).mono subset_union_right subset_union_left)] at hl
  have hRfull : S.right ⊆ r := by
    dsimp only [S]
    rw [hR]
    unfold barnesEffectiveRight at hr
    rwa [sdiff_eq_left.mpr ((barnesPoles_with_propagation_disjoint_at_zero q hq 0).symm.mono subset_union_right subset_rfl)] at hr
  exact bromwich_compare_on_strings S.finite_in_strip S.imBounded hHol hDecay hγ hγ₀ hLfull hRfull hl₀ hr₀

theorem barnesContourValue_independent {d : ℕ} (tau : Fin (d+1) → ℝ) (htau : ∀ i, 0 < tau i)
    (q : BarnesParams (d+1)) (hq : q ∈ barnesDomain d) (C D : BarnesContourFamily (d+1))
    (hC : BarnesAdmissible tau q C) (hD : BarnesAdmissible tau q D) :
    barnesContourValue tau q C = barnesContourValue tau q D := by
  let H := barnesSuffix_all tau htau q hq
  let G := fun i z => barnesGaussianFactor tau q i z*(H i).value z
  obtain ⟨value,hV⟩ := firstBarnesIntegral_independent tau htau q hq (H 0)
  have descent : BarnesDescent tau q G value := by
    refine ⟨?_,?_,?_⟩
    · intro z
      simp only [G,H,barnesSuffix_all,Fin.reverseInduction_last]
      rfl
    · intro i w hw γ l r hγ hl hr _
      have h := (barnesSuffix_step_exists tau htau q hq i (H i.succ)).choose_spec w hw γ l r hγ hl hr
      dsimp only [G]
      rw [show H i.castSucc = (barnesSuffix_step_exists tau htau q hq i (H i.succ)).choose from by
        dsimp only [H,barnesSuffix_all]; rw [Fin.reverseInduction_castSucc]]
      rw [h]
    · intro γ l r hγ hl hr _
      exact hV γ l r hγ hl hr
  exact descent.independent hC hD

theorem barnesEvaluation : BarnesEvaluation := by
  intro L hL d p
  exact barnesEvaluation_of_independence hL p (barnesContourValue_independent p.width p.width_pos)

theorem barnesContourClaim : BarnesContourClaim :=
  barnesClaim_of_evaluation barnesExistence barnesEvaluation

end KPZJT
