import KPZJT.Proofs.SpectralBarnesReflectedIntegral
import KPZJT.Proofs.SpectralBarnesUniform

noncomputable section

open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace KPZJT

set_option maxHeartbeats 1800000

def barnesPropagatedPoles {d : ℕ} (q : BarnesParams (d+1)) (i : Fin (d+1)) : Set ℂ :=
  barnesPropagatedLeft q i ∪ barnesPropagatedRight q i

theorem barnesPropagatedPoles_eq {d : ℕ} (q : BarnesParams (d+1)) (i : Fin (d+1)) :
    barnesPropagatedPoles q i =
      leftBarnesString (q.2.2 i-2*q.2.1) ∪ rightBarnesString (-(q.2.2 i-2*q.2.1)) := by
  simp only [barnesPropagatedPoles,barnesPropagatedLeft,barnesPropagatedRight,neg_sub]

theorem barnesPropagatedPoles_closed {d : ℕ} (q : BarnesParams (d+1)) (i : Fin (d+1)) :
    IsClosed (barnesPropagatedPoles q i) := by
  rw [barnesPropagatedPoles_eq]
  apply isClosed_of_finite_in_vertical_strip
  exact fun R => finite_union_in_strip (leftString_finite_in_strip _ _) (rightString_finite_in_strip _ _)

private theorem barnes_transition_full_assignments {d : ℕ} (q : BarnesParams (d+1)) (hq : q ∈ barnesDomain d)
    (i : Fin d) {w : ℂ} (hw : w ∉ barnesAvoidance q i.castSucc)
    {l r : Set ℂ} (hl : barnesEffectiveLeft q i.succ w ⊆ l) (hr : barnesEffectiveRight q i.succ w ⊆ r) :
    let S := transitionStrings (barnesDelta q i) (q.2.2 i.succ-2*q.2.1) w
    S.left ⊆ l ∧ S.right ⊆ r := by
  dsimp only
  obtain ⟨hL,hR⟩ := transitionStrings_eq_barnesPoleData q i w
  rw [hL,hR]
  have hDis := barnesPoles_with_propagation_disjoint_succ q hq i w hw
  have hD₁ := hDis.mono subset_union_left subset_union_right
  have hD₂ := hDis.symm.mono subset_union_right subset_rfl
  unfold barnesEffectiveLeft at hl
  unfold barnesEffectiveRight at hr
  rw [sdiff_eq_left.mpr (hDis.mono subset_union_right subset_union_left)] at hl
  rw [sdiff_eq_left.mpr hD₂] at hr
  exact ⟨hl,hr⟩

theorem exists_barnesTransfer_step_holomorphic (hGrowth : BarnesReflectedBound)
    {d : ℕ} (tau : Fin (d+1) → ℝ) (htau : ∀ i, 0 < tau i)
    (q : BarnesParams (d+1)) (hq : q ∈ barnesDomain d) (i : Fin d) {H : ℂ → ℂ}
    (hH : HasBoundedStripTails H)
    (hHol : DifferentiableOn ℂ H (barnesPropagatedPoles q i.succ)ᶜ) :
    ∃ J : ℂ → ℂ, DifferentiableOn ℂ J (barnesPropagatedPoles q i.castSucc)ᶜ ∧
      ∀ (w : ℂ), w ∉ barnesAvoidance q i.castSucc →
        ∀ (γ : ℝ → ℂ) (l r : Set ℂ), IsBromwichSeparator γ l r →
          barnesEffectiveLeft q i.succ w ⊆ l → barnesEffectiveRight q i.succ w ⊆ r →
          J w = ∫ t, deriv γ t • (barnesTransitionKernel q i w (γ t) *
            (barnesGaussianFactor tau q i.succ (γ t) * H (γ t))) := by
  let a := tau i.succ/4
  let b := q.2.2 i.succ
  let δ := barnesDelta q i
  let β := q.2.2 i.succ-2*q.2.1
  have ha : 0 < a := div_pos (htau _) (by norm_num)
  have hQ : barnesPropagatedPoles q i.succ = leftBarnesString β ∪ rightBarnesString (-β) :=
    barnesPropagatedPoles_eq q i.succ
  have hP : barnesPropagatedPoles q i.castSucc =
      leftBarnesString (δ+β) ∪ rightBarnesString (-(δ+β)) := by
    rw [barnesPropagatedPoles_eq]
    rw [show δ+β = q.2.2 i.castSucc-2*q.2.1 by dsimp [δ,β,barnesDelta]; ring]
  have hβ : Disjoint (leftBarnesString β) (rightBarnesString (-β)) := by
    have H := barnesPoles_with_propagation_disjoint_at_zero q hq 0
    apply Set.disjoint_left.mpr
    rintro z ⟨n,hn⟩ ⟨m,hm⟩
    apply hq.2.1 i.succ
    refine ⟨n+m,?_⟩
    dsimp [β] at hn hm
    push_cast
    linear_combination (hn-hm)/2
  have hHol' : DifferentiableOn ℂ H (leftBarnesString β ∪ rightBarnesString (-β))ᶜ := hQ ▸ hHol
  obtain ⟨J₀,hJ₀,hEq₀⟩ := exists_reflectedTransfer hGrowth a b δ β false ha hH hHol' hβ
  obtain ⟨J₁,hJ₁,hEq₁⟩ := exists_reflectedTransfer hGrowth a b δ β true ha hH hHol' hβ
  refine ⟨fun w => J₀ w-J₁ w, by rw [hP]; exact hJ₀.sub hJ₁,?_⟩
  intro w hw γ l r hγ hL hR
  have hw' : w ∉ leftBarnesString (δ+β) ∪ rightBarnesString (-(δ+β)) := by
    rw [← hP]
    exact fun h => hw (h.elim (fun h => Or.inl (Or.inr h)) Or.inr)
  obtain ⟨hl,hr⟩ := barnes_transition_full_assignments q hq i hw hL hR
  have hRef (sgn : Bool) := reflectedTransitionStrings_subset δ β w sgn
  have hRefL (sgn : Bool) : (reflectedTransitionStrings δ β w sgn).left ⊆ l := (hRef sgn).1.trans hl
  have hRefR (sgn : Bool) : (reflectedTransitionStrings δ β w sgn).right ⊆ r := (hRef sgn).2.trans hr
  have hInt (sgn : Bool) : Integrable (fun t => deriv γ t • barnesReflectedIntegrand a b δ H sgn w (γ t)) := by
    let S := reflectedTransitionStrings δ β w sgn
    exact integrable_bromwich_of_poles (isClosed_of_finite_in_vertical_strip S.finite_in_strip)
      (reflectedKernel_differentiableOn a b δ β w sgn hHol') (reflectedKernel_decay hGrowth a b δ β sgn ha hH w)
      hγ (Set.union_subset_union (hRefL sgn) (hRefR sgn))
  change J₀ w-J₁ w = _
  rw [hEq₀ w hw' γ l r hγ (hRefL false) (hRefR false),hEq₁ w hw' γ l r hγ (hRefL true) (hRefR true),
    ← integral_sub (hInt false) (hInt true)]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  dsimp only
  rw [← smul_sub]
  congr 1
  let z := γ t
  have hLeft : z ∉ transitionLeft δ w := by
    intro hh
    have hF := hl (by rw [transitionStrings_left]; exact Or.inl hh)
    exact (show z ∈ (range γ)ᶜ from hγ.components.1 ▸ (Or.inl hF : z ∈ l ∪ r)) (mem_range_self _)
  have hRight : z ∉ transitionRight δ w := by
    intro hh
    have hF := hr (by rw [transitionStrings_right]; exact Or.inl hh)
    exact (show z ∈ (range γ)ᶜ from hγ.components.1 ▸ (Or.inr hF : z ∈ l ∪ r)) (mem_range_self _)
  have hG (u v : Bool) : barnesSignedTransition δ w z u v ∉ nonpositiveIntegers := by
    cases v
    · exact notMem_nonpositiveIntegers_of_notMem_transitionRight hRight u
    · exact notMem_nonpositiveIntegers_of_notMem_transitionLeft hLeft u
  have hSplit := barnes_transition_part_split δ w z hG
  have hK : barnesTransitionKernel q i w z =
      ∏ u : Bool, ∏ v : Bool, Complex.Gamma (barnesSignedTransition δ w z u v) := rfl
  change barnesReflectedIntegrand a b δ H false w z-barnesReflectedIntegrand a b δ H true w z =
    barnesTransitionKernel q i w z*(barnesGaussianFactor tau q i.succ z*H z)
  rw [hK,barnesGaussianFactor]
  unfold barnesReflectedIntegrand
  linear_combination -(Complex.exp ((a : ℂ)*(b^2+z^2))*H z)*hSplit

private theorem transitionGamma_uniform_bound (δ : ℂ) {B η : ℝ} (hB : 0 ≤ B) (hη : 0 < η) :
    ∃ C ≥ (0 : ℝ), ∀ w z : ℂ, |w.re| ≤ B → |z.re| ≤ B →
      (∀ v ∈ transitionLeft δ w ∪ transitionRight δ w, η ≤ dist v z) →
      ‖∏ u : Bool, ∏ v : Bool, Complex.Gamma (barnesSignedTransition δ w z u v)‖ ≤ C := by
  obtain ⟨D,hD,hD'⟩ := norm_Gamma_bdd_on_strip (B := (|δ.re|+B+B)/2) (δ := η/2) (by positivity) (half_pos hη)
  let C := ∏ _ : Bool, ∏ _ : Bool, D
  refine ⟨C,Finset.prod_nonneg (fun _ _ => Finset.prod_nonneg fun _ _ => hD),fun w z hw hz hGap => ?_⟩
  simp only [norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _) (fun u _ => ?_)
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => hD' _ ?_ ?_
  · unfold barnesSignedTransition
    rw [Complex.div_ofNat_re,abs_div,abs_of_pos (by norm_num : 0 < (2 : ℝ))]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have hSign (s : Bool) (x : ℂ) : |(barnesSign s*x).re| = |x.re| := by cases s <;> simp [barnesSign]
    simp only [Complex.add_re,Complex.neg_re]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (by rw [abs_neg,hSign]; exact add_le_add_right hw _))
      (by rw [hSign]; exact hz))
  · exact barnes_state_gamma_clearance δ w z v (fun p hp => hGap p (by cases v; exact Or.inr hp; exact Or.inl hp)) u

private theorem barnesTransfer_step_hasBoundedStripTails {d : ℕ}
    (tau : Fin (d+1) → ℝ) (htau : ∀ i, 0 < tau i) (q : BarnesParams (d+1)) (hq : q ∈ barnesDomain d)
    (i : Fin d) {H J : ℂ → ℂ} (hH : HasBoundedStripTails H)
    (hHol : DifferentiableOn ℂ H (barnesPropagatedPoles q i.succ)ᶜ)
    (hJ : ∀ (w : ℂ), w ∉ barnesAvoidance q i.castSucc →
      ∀ (γ : ℝ → ℂ) (l r : Set ℂ), IsBromwichSeparator γ l r →
        barnesEffectiveLeft q i.succ w ⊆ l → barnesEffectiveRight q i.succ w ⊆ r →
        J w = ∫ t, deriv γ t • (barnesTransitionKernel q i w (γ t) *
          (barnesGaussianFactor tau q i.succ (γ t) * H (γ t)))) :
    HasBoundedStripTails J := by
  intro B hB
  obtain ⟨Y,_,hY⟩ := imStripBounded_avoidance q hq i.castSucc
  let S := {w : ℂ | |w.re| ≤ B ∧ Y+1 ≤ |w.im|}
  have hSafe (w : ℂ) (hw : w ∈ S) (z : ℂ) (hz : z ∈ barnesAvoidance q i.castSucc) :
      1 ≤ dist w z := by
    have hDist := Complex.abs_im_le_norm (w-z)
    rw [Complex.sub_im,← dist_eq_norm] at hDist
    exact (show 1 ≤ |w.im-z.im| by
      have hAbs := abs_sub_le w.im z.im 0
      rw [sub_zero,sub_zero] at hAbs
      exact (by linarith [hY z hz,hw.2])).trans hDist
  obtain ⟨η,B',D,hη,hB',hD,hUniform⟩ := exists_uniform_barnes_slices q hq i.succ
    (S := S) (H := barnesAvoidance q i.castSucc) hB zero_lt_one
    (fun w hw => hw.1) hSafe (fun w h => by
      by_contra! hw
      exact h (barnesPoles_with_propagation_disjoint_succ q hq i w hw))
  let G := fun z => barnesGaussianFactor tau q i.succ z * H z
  have hG : HasGaussianStripDecay G :=
    (barnesGaussianFactor_hasGaussianStripDecay tau q i.succ (htau _)).mul_boundedStripTails hH
  have hC : ContinuousOn G (barnesPropagatedPoles q i.succ)ᶜ := by
    have hW : Continuous (barnesGaussianFactor tau q i.succ) := by
      unfold barnesGaussianFactor
      have hR : Continuous reciprocalGamma := Complex.differentiable_one_div_Gamma.continuous
      have hExp : Continuous (fun z : ℂ => Complex.exp (((tau i.succ/4 : ℝ) : ℂ) * ((q.2.2 i.succ)^2+z^2))) := by fun_prop
      exact (hExp.mul hR).mul (hR.comp continuous_neg)
    exact hW.continuousOn.mul hHol.continuousOn
  obtain ⟨C,hC₀,a,ha,hGB⟩ := gaussianStripBound_of_clearance hC hG hB' hη
  obtain ⟨E,hE,hEB⟩ := transitionGamma_uniform_bound (barnesDelta q i)
    (B := max B B') (hB.trans (le_max_left _ _)) hη
  let g := fun t : ℝ => (D*E*C*Real.exp (a*B'^2))*Real.exp (-(a/2)*t^2)
  have hg : Integrable g := (integrable_exp_neg_mul_sq (half_pos ha)).const_mul _
  refine ⟨∫ t, g t, integral_nonneg (fun t => by dsimp [g]; positivity),Y+1,fun w hw hi => ?_⟩
  have hwS : w ∈ S := ⟨hw,hi⟩
  obtain ⟨γ,hγ⟩ := hUniform w hwS
  obtain ⟨l,r,hγ',hl,hr⟩ := hγ.separation
  have hWA : w ∉ barnesAvoidance q i.castSucc := fun h => by
    have he := hSafe w hwS w h
    rw [dist_self] at he
    exact one_pos.not_ge he
  rw [hJ w hWA γ l r hγ' ((Set.union_subset_union_right _ Set.sdiff_subset).trans hl)
    ((Set.union_subset_union_right _ Set.sdiff_subset).trans hr)]
  apply norm_integral_le_of_norm_le hg
  apply ae_of_all
  intro t
  have hTrans : ‖barnesTransitionKernel q i w (γ t)‖ ≤ E := by
    refine hEB w (γ t) (hw.trans (le_max_left _ _)) ((hγ.coordinates t).1.trans (le_max_right _ _)) ?_
    obtain ⟨hL,hR⟩ := transitionStrings_eq_barnesPoleData q i w
    rintro v (hv|hv)
    · apply hγ.clearance v _ t
      apply Or.inl ∘ Or.inl
      rw [← hL,transitionStrings_left]
      exact Or.inl hv
    · apply hγ.clearance v _ t
      apply Or.inl ∘ Or.inr
      rw [← hR,transitionStrings_right]
      exact Or.inl hv
  have hG' : ‖G (γ t)‖ ≤ C*Real.exp (-a*(γ t).im^2) := by
    refine hGB (γ t) (hγ.coordinates t).1 ?_
    rintro z (hz|hz)
    · exact hγ.clearance z (Or.inl (Or.inl (Or.inr hz))) t
    · exact hγ.clearance z (Or.inl (Or.inr (Or.inr hz))) t
  have hRel : t^2/2-B'^2 ≤ (γ t).im^2 := by
    have hS' := pow_le_pow_left₀ (abs_nonneg _) (hγ.coordinates t).2 2
    rw [sq_abs] at hS'
    nlinarith only [hS',sq_nonneg (2*(γ t).im-t)]
  have hGauss : Real.exp (-a*(γ t).im^2) ≤ Real.exp (a*B'^2)*Real.exp (-(a/2)*t^2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hRel ha.le])
  change ‖deriv γ t • (barnesTransitionKernel q i w (γ t) * G (γ t))‖ ≤ g t
  rw [norm_smul,norm_mul]
  exact (mul_le_mul (hγ.jacobian t) (mul_le_mul hTrans
    (hG'.trans (mul_le_mul_of_nonneg_left hGauss hC₀)) (norm_nonneg _) hE)
    (by positivity) hD).trans_eq (by dsimp [g]; ring)

theorem exists_barnesTransfer_step (hGrowth : BarnesReflectedBound)
    {d : ℕ} (tau : Fin (d+1) → ℝ) (htau : ∀ i, 0 < tau i)
    (q : BarnesParams (d+1)) (hq : q ∈ barnesDomain d) (i : Fin d) {H : ℂ → ℂ}
    (hH : HasBoundedStripTails H)
    (hHol : DifferentiableOn ℂ H (barnesPropagatedPoles q i.succ)ᶜ) :
    ∃ J : ℂ → ℂ, HasBoundedStripTails J ∧
      DifferentiableOn ℂ J (barnesPropagatedPoles q i.castSucc)ᶜ ∧
      ∀ (w : ℂ), w ∉ barnesAvoidance q i.castSucc →
        ∀ (γ : ℝ → ℂ) (l r : Set ℂ), IsBromwichSeparator γ l r →
          barnesEffectiveLeft q i.succ w ⊆ l → barnesEffectiveRight q i.succ w ⊆ r →
          J w = ∫ t, deriv γ t • (barnesTransitionKernel q i w (γ t) *
            (barnesGaussianFactor tau q i.succ (γ t) * H (γ t))) := by
  obtain ⟨J,hJ,hEq⟩ := exists_barnesTransfer_step_holomorphic hGrowth tau htau q hq i hH hHol
  exact ⟨J,barnesTransfer_step_hasBoundedStripTails tau htau q hq i hH hHol hEq,hJ,hEq⟩

end KPZJT
