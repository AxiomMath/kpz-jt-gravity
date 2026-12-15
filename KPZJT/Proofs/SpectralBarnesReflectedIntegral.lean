import KPZJT.Proofs.SpectralBarnesTransitionPoles
import KPZJT.Proofs.SpectralBromwichParameter
import KPZJT.Proofs.SpectralBarnesTails
import KPZJT.Proofs.BarnesReflectedPart

noncomputable section

open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace KPZJT

set_option maxHeartbeats 2500000

def BarnesReflectedBound : Prop :=
  ∀ (δ : ℂ) {B η : ℝ}, 0 ≤ B → 0 < η →
    ∃ C ≥ (0 : ℝ), ∀ (w z : ℂ) (b : Bool), |w.re| ≤ B → |z.re| ≤ B →
      (∀ a (n : ℕ), η ≤ dist (barnesSignedTransition δ w z a (!b)) (-(n : ℂ))) →
      ‖barnesReflectedPart δ w z b‖ ≤ C * Real.exp (Real.pi*(|w.im|+|z.im|))

def barnesReflectedIntegrand (a b δ : ℂ) (H : ℂ → ℂ) (sign : Bool) (w z : ℂ) : ℂ :=
  (-z)/(Real.pi : ℂ) * Complex.exp (a*(b^2+z^2)) * (barnesReflectedPart δ w z sign * H z)

private theorem reflectedKernel_uniform_tail (hGrowth : BarnesReflectedBound) (a : ℝ) (b δ β : ℂ) (sign : Bool)
    (ha : 0 < a) {H : ℂ → ℂ} (hH : HasBoundedStripTails H) {B M η : ℝ} (hB : 0 ≤ B) (hη : 0 < η) :
    ∃ C ≥ (0 : ℝ), ∃ R, ∀ w z : ℂ, |w.re| ≤ B → |w.im| ≤ M → |z.re| ≤ B → R ≤ |z.im| →
      (∀ p ∈ (reflectedTransitionStrings δ β w sign).left ∪ (reflectedTransitionStrings δ β w sign).right,
        η ≤ dist p z) → ‖barnesReflectedIntegrand a b δ H sign w z‖ ≤ C*Real.exp (-(a/2)*z.im^2) := by
  obtain ⟨K,hK,R,hTail⟩ := hH B hB
  obtain ⟨D,hD,hD'⟩ := hGrowth δ hB (half_pos hη)
  let C := (D*K/Real.pi)*Real.exp (a*(b^2).re+a*B^2+B+Real.pi*M+(1+Real.pi)^2/(2*a))
  refine ⟨C,by dsimp [C]; positivity,R,fun w z hw hwi hz hzi hGap => ?_⟩
  have hX : ‖barnesReflectedPart δ w z sign * H z‖ ≤ (D*K)*Real.exp (Real.pi*(M+|z.im|)) := by
    rw [norm_mul]
    have hpart := hD' w z sign hw hz (reflectedTransition_argument_clearance hGap)
    have he : Real.exp (Real.pi*(|w.im|+|z.im|)) ≤ Real.exp (Real.pi*(M+|z.im|)) :=
      Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hwi Real.pi_pos.le])
    have hpart' := hpart.trans (mul_le_mul_of_nonneg_left he hD)
    exact (mul_le_mul hpart' (hTail z hz hzi) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  exact norm_barnes_reflected_weight_le ha hB (mul_nonneg hD hK) b z hz hX

theorem reflectedKernel_decay (hGrowth : BarnesReflectedBound) (a : ℝ) (b δ β : ℂ) (sign : Bool)
    (ha : 0 < a) {H : ℂ → ℂ} (hH : HasBoundedStripTails H) (w : ℂ) :
    HasGaussianStripDecay (barnesReflectedIntegrand a b δ H sign w) := by
  intro B hB
  let B' := max B |w.re|
  let S := reflectedTransitionStrings δ β w sign
  obtain ⟨Y,_,hY⟩ := S.imBounded
  obtain ⟨C,hC,R,hTail⟩ := reflectedKernel_uniform_tail hGrowth a b δ β sign ha hH
    (B := B') (M := |w.im|) (η := 1) (hB.trans (le_max_left _ _)) zero_lt_one
  refine ⟨C,hC,a/2,half_pos ha,max R (Y+1),fun z hz hi => ?_⟩
  refine hTail w z (le_max_right _ _) le_rfl (hz.trans (le_max_left _ _)) ((le_max_left _ _).trans hi) ?_
  intro p hp
  have hA := abs_sub_le z.im p.im 0
  rw [sub_zero,sub_zero,abs_sub_comm] at hA
  have hDist : |p.im-z.im| ≤ dist p z := by
    rw [dist_eq_norm,← Complex.sub_im]
    exact Complex.abs_im_le_norm _
  exact (show 1 ≤ |p.im-z.im| by linarith [hY p hp,(le_max_right R (Y+1)).trans hi]).trans hDist

theorem reflectedKernel_differentiableOn (a b δ β w : ℂ) (sign : Bool) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H (leftBarnesString β ∪ rightBarnesString (-β))ᶜ) :
    DifferentiableOn ℂ (barnesReflectedIntegrand a b δ H sign w)
      ((reflectedTransitionStrings δ β w sign).left ∪ (reflectedTransitionStrings δ β w sign).right)ᶜ := by
  intro z hz
  have hNot : z ∈ (leftBarnesString β ∪ rightBarnesString (-β))ᶜ := by
    intro h
    apply hz
    rw [reflectedTransitionStrings_left,reflectedTransitionStrings_right]
    exact h.elim (fun h => Or.inl (Or.inr h)) (fun h => Or.inr (Or.inr h))
  have hOpen : IsOpen (leftBarnesString β ∪ rightBarnesString (-β))ᶜ :=
    (isClosed_of_finite_in_vertical_strip fun B =>
      finite_union_in_strip (leftString_finite_in_strip _ _) (rightString_finite_in_strip _ _)).isOpen_compl
  have hP := (analyticAt_barnesReflectedPart δ w z sign (notMem_reflectedTransition_pole hz)).differentiableAt.comp z
    (show DifferentiableAt ℂ (fun z' => (w,z')) z by fun_prop)
  exact ((show DifferentiableAt ℂ (fun z => (-z)/(Real.pi : ℂ) * Complex.exp (a*(b^2+z^2))) z by fun_prop).mul
    (hP.mul (hH.differentiableAt (hOpen.mem_nhds hNot)))).differentiableWithinAt

private theorem reflectedKernel_continuousOn (a b δ β : ℂ) (sign : Bool)
    {H : ℂ → ℂ} (hHol : DifferentiableOn ℂ H (leftBarnesString β ∪ rightBarnesString (-β))ᶜ)
    {γ : ℝ → ℂ} (hγ : Continuous γ) {U : Set ℂ}
    (hAvoid : ∀ w' ∈ U, ∀ t, γ t ∉
      (reflectedTransitionStrings δ β w' sign).left ∪ (reflectedTransitionStrings δ β w' sign).right) :
    ContinuousOn (fun p : ℂ × ℝ => barnesReflectedIntegrand a b δ H sign p.1 (γ p.2))
      (U ×ˢ (univ : Set ℝ)) := by
  intro p hp
  have hAna := analyticAt_barnesReflectedPart δ p.1 (γ p.2) sign (notMem_reflectedTransition_pole (hAvoid p.1 hp.1 p.2))
  have hC : ContinuousAt (fun p : ℂ × ℝ => barnesReflectedPart δ p.1 (γ p.2) sign) p :=
    hAna.continuousAt.comp' (f := fun p : ℂ × ℝ => (p.1,γ p.2))
      (continuous_fst.prodMk (hγ.comp continuous_snd)).continuousAt
  have hZ : γ p.2 ∈ (leftBarnesString β ∪ rightBarnesString (-β))ᶜ := by
    intro h
    apply hAvoid p.1 hp.1 p.2
    rw [reflectedTransitionStrings_left,reflectedTransitionStrings_right]
    exact h.elim (fun h => Or.inl (Or.inr h)) (fun h => Or.inr (Or.inr h))
  have hOpen : IsOpen (leftBarnesString β ∪ rightBarnesString (-β))ᶜ :=
    (isClosed_of_finite_in_vertical_strip fun B =>
      finite_union_in_strip (leftString_finite_in_strip _ _) (rightString_finite_in_strip _ _)).isOpen_compl
  have hH' : ContinuousAt (fun p : ℂ × ℝ => H (γ p.2)) p :=
    (hHol.differentiableAt (hOpen.mem_nhds hZ)).continuousAt.comp'
      (f := fun p : ℂ × ℝ => γ p.2) (hγ.comp continuous_snd).continuousAt
  have hW : Continuous (fun p : ℂ × ℝ => (-γ p.2)/(Real.pi : ℂ) * Complex.exp ((a : ℂ)*(b^2+(γ p.2)^2))) := by
    have hG := hγ
    fun_prop
  exact hW.continuousAt.continuousWithinAt.mul (hC.continuousWithinAt.mul hH'.continuousWithinAt)

private theorem reflectedKernel_integral_differentiableAt (hGrowth : BarnesReflectedBound) (a : ℝ) (b δ β w : ℂ) (sign : Bool)
    (ha : 0 < a) {H : ℂ → ℂ} (hH : HasBoundedStripTails H)
    (hHol : DifferentiableOn ℂ H (leftBarnesString β ∪ rightBarnesString (-β))ᶜ)
    {γ : ℝ → ℂ} {l r : Set ℂ} (hγ : IsBromwichSeparator γ l r) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hGap : ∀ w' ∈ Metric.ball w ε,
      ∀ p ∈ (reflectedTransitionStrings δ β w' sign).left ∪ (reflectedTransitionStrings δ β w' sign).right,
      ∀ t, η ≤ dist p (γ t)) :
    DifferentiableAt ℂ (fun w' => ∫ t : ℝ, deriv γ t • barnesReflectedIntegrand a b δ H sign w' (γ t)) w := by
  have hAvoid (w' : ℂ) (hw' : w' ∈ Metric.ball w ε) (t : ℝ) :
      γ t ∉ (reflectedTransitionStrings δ β w' sign).left ∪ (reflectedTransitionStrings δ β w' sign).right :=
    fun h => hη.not_ge (by simpa only [dist_self] using hGap w' hw' _ h t)
  have hCont := reflectedKernel_continuousOn (a : ℂ) b δ β sign hHol hγ.continuous hAvoid
  have hD (t : ℝ) : DifferentiableOn ℂ (fun w' => barnesReflectedIntegrand a b δ H sign w' (γ t)) (Metric.ball w ε) := by
    intro v hv
    have hPair : DifferentiableAt ℂ (fun u : ℂ => (u,γ t)) v := by fun_prop
    have hPart : DifferentiableAt ℂ (fun u : ℂ × ℂ => barnesReflectedPart δ u.1 u.2 sign) (v,γ t) :=
      (analyticAt_barnesReflectedPart δ v (γ t) sign
        (notMem_reflectedTransition_pole (hAvoid v hv t))).differentiableAt
    have h : DifferentiableAt ℂ (fun u => barnesReflectedPart δ u (γ t) sign) v :=
      hPart.comp (f := fun u : ℂ => (u,γ t)) v hPair
    unfold barnesReflectedIntegrand
    exact ((h.mul_const (H (γ t))).const_mul ((-(γ t))/(Real.pi : ℂ) *
      Complex.exp ((a : ℂ)*(b^2+(γ t)^2)))).differentiableWithinAt
  obtain ⟨B,hB,hγB⟩ := isBromwichSeparator_coordinate_bounds hγ
  let B' := max B (|w.re|+ε)
  let M := |w.im|+ε
  have hBound (w' : ℂ) (hW : w' ∈ Metric.ball w ε) : |w'.re| ≤ B' ∧ |w'.im| ≤ M := by
    have hDist := Metric.mem_ball.mp hW
    rw [dist_eq_norm] at hDist
    have hr := (Complex.abs_re_le_norm (w'-w)).trans hDist.le
    have hi := (Complex.abs_im_le_norm (w'-w)).trans hDist.le
    rw [Complex.sub_re] at hr
    rw [Complex.sub_im] at hi
    exact ⟨(show |w'.re| ≤ |w.re|+ε by linarith [abs_sub_abs_le_abs_sub w'.re w.re]).trans (le_max_right _ _),
      by dsimp [M]; linarith [abs_sub_abs_le_abs_sub w'.im w.im]⟩
  obtain ⟨C,hC,R,hTail⟩ := reflectedKernel_uniform_tail hGrowth a b δ β sign ha hH
    (B := B') (M := M) (hB.trans (le_max_left _ _)) hη
  obtain ⟨T,hT,xL,xR,hL,hR⟩ := hγ.verticalTails
  refine differentiableAt_bromwichParameter_of_gaussian hγ (f := barnesReflectedIntegrand a b δ H sign)
    (w := w) (δ := ε) hε hCont hD hC (half_pos ha) (R := max R T) ?_
  intro w' hw' t ht
  have hIm : (γ t).im = t := by
    have hT' := (le_max_right R T).trans ht
    rcases le_total 0 t with h|h
    · rw [hR t (by rwa [abs_of_nonneg h] at hT')]
      simp [Complex.mul_im]
    · rw [hL t (by rw [abs_of_nonpos h] at hT'; linarith)]
      simp [Complex.mul_im]
  have hT' : R ≤ |(γ t).im| := by rw [hIm]; exact (le_max_left _ _).trans ht
  have hEnd := hTail w' (γ t) (hBound w' hw').1 (hBound w' hw').2 ((hγB t).1.trans (le_max_left _ _))
    hT' (fun p hp => hGap w' hw' p hp t)
  simpa only [hIm] using hEnd

theorem exists_reflectedTransfer (hGrowth : BarnesReflectedBound) (a : ℝ) (b δ β : ℂ) (sign : Bool)
    (ha : 0 < a) {H : ℂ → ℂ} (hTail : HasBoundedStripTails H)
    (hHol : DifferentiableOn ℂ H (leftBarnesString β ∪ rightBarnesString (-β))ᶜ)
    (hβ : Disjoint (leftBarnesString β) (rightBarnesString (-β))) :
    ∃ J : ℂ → ℂ, DifferentiableOn ℂ J (leftBarnesString (δ+β) ∪ rightBarnesString (-(δ+β)))ᶜ ∧
      ∀ w ∉ leftBarnesString (δ+β) ∪ rightBarnesString (-(δ+β)),
        ∀ (γ : ℝ → ℂ) (l r : Set ℂ), IsBromwichSeparator γ l r →
          (reflectedTransitionStrings δ β w sign).left ⊆ l →
          (reflectedTransitionStrings δ β w sign).right ⊆ r →
          J w = ∫ t, deriv γ t • barnesReflectedIntegrand a b δ H sign w (γ t) := by
  classical
  let S := leftBarnesString (δ+β) ∪ rightBarnesString (-(δ+β))
  have hOpen : IsOpen Sᶜ :=
    (isClosed_of_finite_in_vertical_strip fun B =>
      finite_union_in_strip (leftString_finite_in_strip _ _) (rightString_finite_in_strip _ _)).isOpen_compl
  have hGood (w : ℂ) (hw : w ∉ S) := (reflectedTransitionStrings δ β w sign).exists_separator
    (reflectedTransitionStrings_disjoint hβ (fun h => hw (Or.inl h)) (fun h => hw (Or.inr h)))
  let J := fun w => if h : w ∉ S then
    ∫ t, deriv (hGood w h).choose t • barnesReflectedIntegrand a b δ H sign w ((hGood w h).choose t)
    else 0
  have hJ (w : ℂ) (hw : w ∉ S) (γ : ℝ → ℂ) (l r : Set ℂ) (hγ : IsBromwichSeparator γ l r)
      (hl : (reflectedTransitionStrings δ β w sign).left ⊆ l)
      (hr : (reflectedTransitionStrings δ β w sign).right ⊆ r) :
      J w = ∫ t, deriv γ t • barnesReflectedIntegrand a b δ H sign w (γ t) := by
    rw [show J w = _ from dite_eq_left hw]
    obtain ⟨l',r',hγ',_,hl',hr',_⟩ := (hGood w hw).choose_spec
    exact bromwich_compare_on_strings (reflectedTransitionStrings δ β w sign).finite_in_strip
      (reflectedTransitionStrings δ β w sign).imBounded (reflectedKernel_differentiableOn _ _ _ _ _ _ hHol)
      (reflectedKernel_decay hGrowth a b δ β sign ha hTail w) hγ' hγ hl' hr' hl hr
  refine ⟨J,?_,hJ⟩
  intro w hw
  obtain ⟨γ,l,r,hγ,_,hl,hr,η,hη,hGap⟩ := hGood w hw
  obtain ⟨ε,hε,hSubset⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hw)
  let σ := min (η/2) ε
  have hσ : 0 < σ := lt_min (half_pos hη) hε
  have hStable (w' : ℂ) (hw' : w' ∈ Metric.ball w σ) :=
    reflectedTransitionStrings_stable δ β w w' sign hγ (lt_of_lt_of_le (Metric.mem_ball.mp hw')
      ((min_le_left _ _).trans (half_le_self hη.le))) hl hr hGap
  have hDiff := reflectedKernel_integral_differentiableAt hGrowth a b δ β w sign ha hTail hHol hγ hσ (half_pos hη)
    (fun w' hw' p hp t => (show η/2 ≤ η-dist w' w by
      linarith only [((Metric.mem_ball.mp hw').le.trans (min_le_left (η/2) ε))]).trans ((hStable w' hw').2.2 p hp t))
  refine (hDiff.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [Metric.ball_mem_nhds w hσ] with w' hw'
  exact hJ w' (hSubset (Metric.ball_subset_ball (min_le_right _ _) hw')) γ l r hγ
    (hStable w' hw').1 (hStable w' hw').2.1

end KPZJT
