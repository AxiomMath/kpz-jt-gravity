import KPZJT.Proofs.SpectralBromwichWinding
import TauCeti.Analysis.Contour.Dixon.H1Diff
import TauCeti.Analysis.Contour.Dixon.H2.Diff
import TauCeti.Analysis.Contour.Dixon.H2.Bound
import TauCeti.Analysis.Contour.Dixon.FunctionDiff
import TauCeti.Analysis.Contour.Winding.Vanishing
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Module.Cardinality

noncomputable section

open Set MeasureTheory Filter TauCeti TauCeti.Contour
open scoped Topology Interval

namespace KPZJT

set_option maxHeartbeats 3000000

private theorem twoCurve_integral_eq_of_winding {f : ℂ → ℂ} {S : Set ℂ}
    (hS : IsClosed S) (hf : DifferentiableOn ℂ f Sᶜ)
    {g h : ℝ → ℂ} {a b : ℝ}
    (hg : IsPiecewiseC1On g a b) (hh : IsPiecewiseC1On h a b)
    (hcg : g a = g b) (hch : h a = h b)
    (hAvoidg : ∀ t ∈ uIcc a b, g t ∉ S) (hAvoidh : ∀ t ∈ uIcc a b, h t ∉ S)
    (hW : ∀ z ∈ S, windingNumber g a b z = windingNumber h a b z) :
    (∫ t in a..b, deriv g t • f (g t)) = ∫ t in a..b, deriv h t • f (h t) := by
  classical
  let T : Set ℂ := g '' uIcc a b ∪ h '' uIcc a b
  have hTcpt : IsCompact T :=
    (isCompact_uIcc.image_of_continuousOn hg.continuousOn).union
      (isCompact_uIcc.image_of_continuousOn hh.continuousOn)
  have hTU : T ⊆ Sᶜ := by
    rintro z (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact hAvoidg t ht
    · exact hAvoidh t ht
  have hex : ∃ w ∈ Sᶜ, w ∉ T := by
    by_contra hall
    push Not at hall
    have heq : T = Sᶜ := hTU.antisymm hall
    have hcptU : IsCompact Sᶜ := heq ▸ hTcpt
    have hne : Sᶜ.Nonempty := ⟨g a, hAvoidg a left_mem_uIcc⟩
    have huniv : Sᶜ = univ := IsClopen.eq_univ ⟨hcptU.isClosed, hS.isOpen_compl⟩ hne
    exact noncompact_univ ℂ (huniv ▸ hcptU)
  obtain ⟨w₀, hw₀U, hw₀T⟩ := hex
  let F : ℂ → ℂ := fun z => (z - w₀) * f z
  have hF : DifferentiableOn ℂ F Sᶜ :=
    (differentiableOn_id.sub (differentiableOn_const w₀)).mul hf
  let H1 : ℂ → ℂ := fun w => dixonH1 F g a b w - dixonH1 F h a b w
  let H2 : ℂ → ℂ := fun w => dixonH2 F g a b w - dixonH2 F h a b w
  let D : ℂ → ℂ := fun w => if w ∈ Sᶜ then H1 w else H2 w
  have hH1_eq : ∀ {w : ℂ}, w ∉ T →
      H1 w = H2 w - 2 * (Real.pi : ℂ) * Complex.I *
        (windingNumber g a b w - windingNumber h a b w) * F w := by
    intro w hw
    have hoffg : ∀ t ∈ uIcc a b, g t ≠ w := fun t ht he => hw (Or.inl ⟨t, ht, he⟩)
    have hoffh : ∀ t ∈ uIcc a b, h t ≠ w := fun t ht he => hw (Or.inr ⟨t, ht, he⟩)
    have h1g := dixonH1_eq_dixonH2_sub_windingNumber_mul_f hg.continuousOn hoffg
      (cauchy_integrand_intervalIntegrable hF.continuousOn hg.continuousOn hAvoidg
        hg.intervalIntegrable_deriv hoffg)
      (intervalIntegrable_inv_sub_mul_deriv hg.continuousOn hoffg hg.intervalIntegrable_deriv)
    have h1h := dixonH1_eq_dixonH2_sub_windingNumber_mul_f hh.continuousOn hoffh
      (cauchy_integrand_intervalIntegrable hF.continuousOn hh.continuousOn hAvoidh
        hh.intervalIntegrable_deriv hoffh)
      (intervalIntegrable_inv_sub_mul_deriv hh.continuousOn hoffh hh.intervalIntegrable_deriv)
    dsimp only [H1, H2]
    rw [h1g, h1h]
    ring
  have hD_eq_H2 : ∀ {w : ℂ}, w ∉ T →
      windingNumber g a b w = windingNumber h a b w → D w = H2 w := by
    intro w hw hweq
    by_cases hwU : w ∈ Sᶜ
    · simp only [D, ite_eq_left hwU, hH1_eq hw, hweq, sub_self, mul_zero, zero_mul, sub_zero]
    · simp only [D, ite_eq_right hwU]
  have hD_diff : Differentiable ℂ D := by
    have hH1_diff : DifferentiableOn ℂ H1 Sᶜ :=
      (differentiableOn_dixonH1 hS.isOpen_compl hF hg.continuousOn hAvoidg
        hg.intervalIntegrable_deriv).sub
        (differentiableOn_dixonH1 hS.isOpen_compl hF hh.continuousOn hAvoidh
          hh.intervalIntegrable_deriv)
    intro w
    by_cases hwU : w ∈ Sᶜ
    · refine (hH1_diff.differentiableAt (hS.isOpen_compl.mem_nhds hwU)).congr_of_eventuallyEq ?_
      filter_upwards [hS.isOpen_compl.mem_nhds hwU] with w' hw'U
      simp only [D, ite_eq_left hw'U]
    · have hwT : w ∉ T := fun hw => hwU (hTU hw)
      have hoffg : ∀ t ∈ uIcc a b, g t ≠ w := fun t ht he => hwT (Or.inl ⟨t, ht, he⟩)
      have hoffh : ∀ t ∈ uIcc a b, h t ≠ w := fun t ht he => hwT (Or.inr ⟨t, ht, he⟩)
      have hH2_diff : DifferentiableAt ℂ H2 w :=
        (hasDerivAt_dixonH2 (f := F) hg.continuousOn hoffg).differentiableAt.sub
          (hasDerivAt_dixonH2 (f := F) hh.continuousOn hoffh).differentiableAt
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hTcpt.isClosed.isOpen_compl w hwT
      refine hH2_diff.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds w hε] with w' hw'
      have hw'T : w' ∉ T := hball hw'
      have hsubg : Metric.ball w ε ⊆ (g '' uIcc a b)ᶜ := fun z hz hzg => hball hz (Or.inl hzg)
      have hsubh : Metric.ball w ε ⊆ (h '' uIcc a b)ᶜ := fun z hz hzh => hball hz (Or.inr hzh)
      have hcg' : w' ∈ connectedComponentIn (g '' uIcc a b)ᶜ w :=
        (convex_ball w ε).isPreconnected.subset_connectedComponentIn
          (Metric.mem_ball_self hε) hsubg hw'
      have hch' : w' ∈ connectedComponentIn (h '' uIcc a b)ᶜ w :=
        (convex_ball w ε).isPreconnected.subset_connectedComponentIn
          (Metric.mem_ball_self hε) hsubh hw'
      have hweq : windingNumber g a b w' = windingNumber h a b w' := by
        rw [hg.windingNumber_eq_of_mem_connectedComponentIn hcg hcg',
          hh.windingNumber_eq_of_mem_connectedComponentIn hch hch']
        exact hW w (not_not.mp hwU)
      exact hD_eq_H2 hw'T hweq
  have hH2_zero : Tendsto H2 (cocompact ℂ) (𝓝 0) := by
    obtain ⟨Rg, hRg⟩ := isCompact_uIcc.exists_bound_of_continuousOn hg.continuousOn
    obtain ⟨Rh, hRh⟩ := isCompact_uIcc.exists_bound_of_continuousOn hh.continuousOn
    have hintg : IntervalIntegrable (fun t => F (g t) * deriv g t) volume a b :=
      hg.intervalIntegrable_deriv.continuousOn_mul (hF.continuousOn.comp hg.continuousOn hAvoidg)
    have hinth : IntervalIntegrable (fun t => F (h t) * deriv h t) volume a b :=
      hh.intervalIntegrable_deriv.continuousOn_mul (hF.continuousOn.comp hh.continuousOn hAvoidh)
    simpa only [sub_zero] using
      (dixonH2_tendsto_zero_of_integrable (fun t ht => hRg t (uIoc_subset_uIcc ht)) hintg).sub
        (dixonH2_tendsto_zero_of_integrable (fun t ht => hRh t (uIoc_subset_uIcc ht)) hinth)
  have hfar : ∀ᶠ w in cocompact ℂ, D w = H2 w := by
    obtain ⟨Pg, hPg, hdiffg⟩ := hg.exists_countable_differentiableAt
    obtain ⟨Ph, hPh, hdiffh⟩ := hh.exists_countable_differentiableAt
    filter_upwards
      [windingNumber_eventually_zero_cocompact hcg hPg hg.continuousOn hdiffg hg.intervalIntegrable_deriv,
       windingNumber_eventually_zero_cocompact hch hPh hh.continuousOn hdiffh hh.intervalIntegrable_deriv]
      with w hwg hwh
    have hwT : w ∉ T := by
      rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact hwg.1 t ht rfl
      · exact hwh.1 t ht rfl
    exact hD_eq_H2 hwT (hwg.2.trans hwh.2.symm)
  have hD_zero : D w₀ = 0 :=
    hD_diff.apply_eq_of_tendsto_cocompact w₀ (hH2_zero.congr' (Filter.EventuallyEq.symm hfar))
  have hH2_eq_sub : H2 w₀ =
      (∫ t in a..b, deriv g t • f (g t)) - ∫ t in a..b, deriv h t • f (h t) := by
    have hoffg : ∀ t ∈ uIcc a b, g t ≠ w₀ := fun t ht he => hw₀T (Or.inl ⟨t, ht, he⟩)
    have hoffh : ∀ t ∈ uIcc a b, h t ≠ w₀ := fun t ht he => hw₀T (Or.inr ⟨t, ht, he⟩)
    dsimp only [H2]
    rw [dixonH2_def, dixonH2_def]
    congr 1
    · refine intervalIntegral.integral_congr fun t ht => ?_
      dsimp only [F]
      rw [mul_div_cancel_left₀ _ (sub_ne_zero.mpr (hoffg t ht)), smul_eq_mul, mul_comm]
    · refine intervalIntegral.integral_congr fun t ht => ?_
      dsimp only [F]
      rw [mul_div_cancel_left₀ _ (sub_ne_zero.mpr (hoffh t ht)), smul_eq_mul, mul_comm]
  have hF0 : F w₀ = 0 := by simp [F]
  rw [show D w₀ = H1 w₀ from ite_eq_left hw₀U, hH1_eq hw₀T, hF0, mul_zero, sub_zero, hH2_eq_sub] at hD_zero
  exact sub_eq_zero.mp hD_zero

private theorem rightClosedBromwich_integrals_eq_of_winding {f : ℂ → ℂ} {S : Set ℂ}
    (hS : IsClosed S) (hf : DifferentiableOn ℂ f Sᶜ) {γ₀ γ₁ : ℝ → ℂ} {l₀ r₀ l₁ r₁ : Set ℂ}
    (hγ₀ : IsBromwichSeparator γ₀ l₀ r₀) (hγ₁ : IsBromwichSeparator γ₁ l₁ r₁) {T R : ℝ}
    (hT : 0 < T) (hAvoid₀ : ∀ t ∈ uIcc (-T) (T+3), rightClosedBromwich γ₀ T R t ∉ S)
    (hAvoid₁ : ∀ t ∈ uIcc (-T) (T+3), rightClosedBromwich γ₁ T R t ∉ S)
    (hW : ∀ z ∈ S, windingNumber (rightClosedBromwich γ₀ T R) (-T) (T+3) z =
      windingNumber (rightClosedBromwich γ₁ T R) (-T) (T+3) z) :
    (∫ t in -T..T+3, deriv (rightClosedBromwich γ₀ T R) t • f (rightClosedBromwich γ₀ T R t)) =
      ∫ t in -T..T+3, deriv (rightClosedBromwich γ₁ T R) t • f (rightClosedBromwich γ₁ T R t) :=
  twoCurve_integral_eq_of_winding hS hf
    (rightClosedBromwich_isPiecewiseC1On hγ₀ hT R)
    (rightClosedBromwich_isPiecewiseC1On hγ₁ hT R)
    (rightClosedBromwich_closed γ₀ hT R)
    (rightClosedBromwich_closed γ₁ hT R)
    hAvoid₀ hAvoid₁ hW

/-- Two admissible slice contours have the same integral when the relevant pole
strings lie on the same prescribed sides. The closing horizontal integrals
vanish by the given decay on bounded vertical strips. -/
theorem bromwichIntegral_eq {f : ℂ → ℂ} {S : Set ℂ}
    (hS : IsClosed S) (hf : DifferentiableOn ℂ f Sᶜ) {γ₀ γ₁ : ℝ → ℂ} {l₀ r₀ l₁ r₁ : Set ℂ}
    (hγ₀ : IsBromwichSeparator γ₀ l₀ r₀) (hγ₁ : IsBromwichSeparator γ₁ l₁ r₁)
    (hI₀ : Integrable (fun t => deriv γ₀ t • f (γ₀ t))) (hI₁ : Integrable (fun t => deriv γ₁ t • f (γ₁ t)))
    {B A : ℝ} (h₀ : ∀ s, |(γ₀ s).re| ≤ B) (h₁ : ∀ s, |(γ₁ s).re| ≤ B)
    (hIm : ∀ z ∈ S, |z.im| ≤ A) (hFinite : ∀ R : ℝ, (S ∩ {z | |z.re| ≤ R}).Finite)
    (hSides : ∀ z ∈ S, (z ∈ l₀ ∧ z ∈ l₁) ∨ (z ∈ r₀ ∧ z ∈ r₁))
    (hDecay : ∀ R > 0, ∀ ε > 0, ∀ᶠ T : ℝ in atTop, ∀ z, |z.re| ≤ R → |z.im| = T → ‖f z‖ ≤ ε) :
    (∫ t, deriv γ₀ t • f (γ₀ t)) = ∫ t, deriv γ₁ t • f (γ₁ t) := by
  obtain ⟨R₀,hRB,hW⟩ := eventually_windingNumber_rightClosedBromwich_eq_on hγ₀ hγ₁ h₀ h₁ hIm
    (hFinite B) hSides
  have hCountable : S.Countable := by
    refine (countable_iUnion fun n : ℕ => (hFinite n).countable).mono ?_
    intro z hz
    obtain ⟨n,hn⟩ := exists_nat_gt |z.re|
    exact mem_iUnion.mpr ⟨n,hz,hn.le⟩
  obtain ⟨R,hRnone,hR⟩ := ((hCountable.image Complex.re).dense_compl ℝ).exists_mem_open
    (U := Ioi R₀) isOpen_Ioi (nonempty_Ioi : (Ioi R₀).Nonempty)
  have hR' : ∀ z ∈ S, z.re ≠ R := fun z hz he => hRnone ⟨z,hz,he⟩
  have hBR : B ≤ R := hRB.trans hR.le
  have hRpos : 0 < R := ((abs_nonneg _).trans (h₀ 0)).trans_lt (hRB.trans_lt hR)
  have hDis₀ : Disjoint (range γ₀) S := by
    refine Set.disjoint_left.mpr fun z hz hSz => ?_
    have h := (hSides z hSz).elim (fun h => (Or.inl h.1 : z ∈ l₀ ∪ r₀)) (fun h => Or.inr h.1)
    exact (hγ₀.components.1 ▸ h : z ∈ (range γ₀)ᶜ) hz
  have hDis₁ : Disjoint (range γ₁) S := by
    refine Set.disjoint_left.mpr fun z hz hSz => ?_
    have h := (hSides z hSz).elim (fun h => (Or.inl h.2 : z ∈ l₁ ∪ r₁)) (fun h => Or.inr h.2)
    exact (hγ₁.components.1 ▸ h : z ∈ (range γ₁)ᶜ) hz
  have hEq : ∀ᶠ T : ℝ in atTop,
      (∫ t in -T..T, deriv γ₀ t • f (γ₀ t)) + rightClosingHorizontalIntegral f γ₀ T R =
        (∫ t in -T..T, deriv γ₁ t • f (γ₁ t)) + rightClosingHorizontalIntegral f γ₁ T R := by
    filter_upwards [hW R hR hR',eventually_gt_atTop A,eventually_separator_end_heights hγ₀,
      eventually_separator_end_heights hγ₁] with T hWT hTA hT₀ hT₁
    have hav₀ := rightClosedBromwich_avoids hT₀.1 hT₀.2 hDis₀ (fun z hz => (hIm z hz).trans_lt hTA) hR'
    have hav₁ := rightClosedBromwich_avoids hT₁.1 hT₁.2 hDis₁ (fun z hz => (hIm z hz).trans_lt hTA) hR'
    have hInt₀ := (rightClosedBromwich_isPiecewiseC1On hγ₀ hWT.1 R).intervalIntegrable_deriv_smul_comp_of_mapsTo
      hf.continuousOn hav₀
    have hInt₁ := (rightClosedBromwich_isPiecewiseC1On hγ₁ hWT.1 R).intervalIntegrable_deriv_smul_comp_of_mapsTo
      hf.continuousOn hav₁
    exact intervalIntegral_eq_of_rightClosedBromwich_integral_eq hWT.1 hInt₀ hInt₁
      (rightClosedBromwich_integrals_eq_of_winding hS hf hγ₀ hγ₁ hWT.1 hav₀ hav₁ hWT.2)
  have hlim₀ := (intervalIntegral_tendsto_integral hI₀ tendsto_neg_atTop_atBot tendsto_id).add
    (tendsto_rightClosingHorizontalIntegral hγ₀ hBR h₀ (hDecay R hRpos))
  have hlim₁ := (intervalIntegral_tendsto_integral hI₁ tendsto_neg_atTop_atBot tendsto_id).add
    (tendsto_rightClosingHorizontalIntegral hγ₁ hBR h₁ (hDecay R hRpos))
  simpa only [add_zero] using tendsto_nhds_unique (hlim₀.congr' hEq) hlim₁

end KPZJT
