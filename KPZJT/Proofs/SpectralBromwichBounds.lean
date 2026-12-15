import KPZJT.Proofs.SpectralBromwichIntegral
import KPZJT.Proofs.SpectralBarnesGrowth

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace KPZJT

theorem IsBromwichSeparator.ae_differentiableAt {γ : ℝ → ℂ} {l r : Set ℂ}
    (hγ : IsBromwichSeparator γ l r) : ∀ᵐ t : ℝ, DifferentiableAt ℝ γ t := by
  have h (N : ℕ) : ∃ P : Set ℝ, P.Countable ∧
      ∀ t ∈ Ioo (-(N+1 : ℝ)) (N+1) \ P, DifferentiableAt ℝ γ t := by
    have hN : -(N+1 : ℝ) < N+1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    simpa only [min_eq_left hN.le,max_eq_right hN.le] using
      (hγ.isPiecewiseC1On hN).exists_countable_differentiableAt
  choose P hP hd using h
  have hAll : (⋃ n, P n).Countable := countable_iUnion hP
  have hAE : ∀ᵐ t : ℝ, t ∉ ⋃ n, P n := ae_iff.mpr
    (by simpa only [not_not, Set.ofPred_mem_eq] using hAll.measure_zero volume)
  filter_upwards [hAE] with t ht
  obtain ⟨n,hn⟩ := exists_nat_gt |t|
  have hN : |t| < (n : ℝ)+1 := by linarith
  have hMem : t ∈ Ioo (-(n+1 : ℝ)) (n+1) :=
    ⟨(neg_lt_of_abs_lt hN), (lt_of_abs_lt hN)⟩
  exact hd n t ⟨hMem,fun h => ht (mem_iUnion.mpr ⟨n,h⟩)⟩

theorem IsBromwichSeparator.deriv_bounded {γ : ℝ → ℂ} {l r : Set ℂ}
    (hγ : IsBromwichSeparator γ l r) : ∃ D : ℝ, 0 ≤ D ∧ ∀ t, ‖deriv γ t‖ ≤ D := by
  obtain ⟨T,hT,xLeft,xRight,hLeft,hRight⟩ := hγ.verticalTails
  have hI : -(T+1) < T+1 := by linarith
  have hBound := (hγ.isPiecewiseC1On hI).isBounded_image_deriv
  obtain ⟨B,hB⟩ := (isBounded_iff_forall_norm_le.mp hBound)
  refine ⟨max B 1, zero_le_one.trans (le_max_right _ _), fun t => ?_⟩
  have hline (x : ℝ) : HasDerivAt (fun s : ℝ => (x : ℂ)+Complex.I*(s : ℂ)) Complex.I t := by
    have h : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
      simpa using! Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := t)
    simpa using (h.const_mul Complex.I).const_add (x : ℂ)
  by_cases ht : t ∈ Icc (-(T+1)) (T+1)
  · exact (hB _ ⟨t,by rwa [uIcc_of_le hI.le],rfl⟩).trans (le_max_left _ _)
  · have hs : t < -T ∨ T < t := by
      by_contra! h
      apply ht
      exact ⟨by linarith [h.1],by linarith [h.2]⟩
    rcases hs with ht' | ht'
    · have hd := (hline xLeft).congr_of_eventuallyEq
        (Filter.Eventually.mono (Iio_mem_nhds ht' : ∀ᶠ s in 𝓝 t, s ∈ Iio (-T))
          fun s hs => hLeft s hs.le)
      rw [hd.deriv, Complex.norm_I]
      exact le_max_right _ _
    · have hd := (hline xRight).congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioi_mem_nhds ht' : ∀ᶠ s in 𝓝 t, s ∈ Ioi T)
          fun s hs => hRight s hs.le)
      rw [hd.deriv, Complex.norm_I]
      exact le_max_right _ _

/-- A bound used for the suffix integrals away from bounded parts of a vertical strip. -/
def HasGaussianStripDecay (f : ℂ → ℂ) : Prop :=
  ∀ B ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ a > (0 : ℝ), ∃ R : ℝ,
    ∀ z, |z.re| ≤ B → R ≤ |z.im| → ‖f z‖ ≤ C * Real.exp (-a * z.im^2)

theorem HasGaussianStripDecay.bromwich_decay {f : ℂ → ℂ} (hf : HasGaussianStripDecay f)
    (B : ℝ) (hB : 0 < B) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ z, |z.re| ≤ B → |z.im| = T → ‖f z‖ ≤ ε := by
  obtain ⟨C,hC,a,ha,R,h⟩ := hf B hB.le
  have ht : Tendsto (fun T : ℝ => C * Real.exp (-a*T^2)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.mpr ha))).const_mul C
  filter_upwards [eventually_ge_atTop R,ht.eventually (eventually_lt_nhds hε)] with T hR hT z hz ht
  exact (h z hz (ht ▸ hR)).trans (by rw [← sq_abs z.im,ht]; exact hT.le)

theorem HasGaussianStripDecay.integrable_bromwich {f : ℂ → ℂ} (hf : HasGaussianStripDecay f)
    {γ : ℝ → ℂ} {l r : Set ℂ} (hγ : IsBromwichSeparator γ l r) (hc : Continuous (f ∘ γ)) :
    Integrable (fun t => deriv γ t • f (γ t)) := by
  obtain ⟨B,hB,hγB⟩ := isBromwichSeparator_coordinate_bounds hγ
  obtain ⟨C,hC,a,ha,R,h⟩ := hf B hB
  obtain ⟨D,hD,hγD⟩ := hγ.deriv_bounded
  obtain ⟨T,hT,xL,xR,hL,hR⟩ := hγ.verticalTails
  let U := max R (T+1)
  have hU : 0 < U := by dsimp only [U]; linarith [le_max_right R (T+1)]
  have hTail (t : ℝ) (ht : t ∉ Icc (-U) U) : (γ t).im = t := by
    have hCases : t < -U ∨ U < t := by
      by_contra! hh
      exact ht ⟨hh.1,hh.2⟩
    rcases hCases with hlt | hrt
    · simp [hL t (by linarith [le_max_right R (T+1)]),Complex.mul_im]
    · simp [hR t (by linarith [le_max_right R (T+1)]),Complex.mul_im]
  have hTailB (t : ℝ) (ht : t ∉ Icc (-U) U) :
      ‖deriv γ t • f (γ t)‖ ≤ (D*C) * Real.exp (-a*t^2) := by
    have hRu : R ≤ |t| := by
      refine (le_max_left R (T+1)).trans ?_
      by_contra! hh
      exact ht ⟨(neg_lt_of_abs_lt hh).le,(lt_of_abs_lt hh).le⟩
    rw [norm_smul,mul_assoc]
    refine mul_le_mul (hγD _) ?_ (norm_nonneg _) hD
    simpa only [hTail t ht] using h (γ t) (hγB t).1 (by rwa [hTail t ht])
  have hm : Measurable (fun t => deriv γ t • f (γ t)) := (measurable_deriv γ).smul hc.measurable
  have hA : IntervalIntegrable (fun t => deriv γ t • f (γ t)) volume (-U) U := by
    have hI : -U < U := by linarith
    simpa only [smul_eq_mul, Function.comp_apply, mul_comm] using
      (hγ.isPiecewiseC1On hI).intervalIntegrable_deriv.continuousOn_smul hc.continuousOn
  have hNull : IntegrableOn (fun t => deriv γ t • f (γ t)) (Icc (-U) U) := by
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -U ≤ U)).mp hA
  have hOut : IntegrableOn (fun t => deriv γ t • f (γ t)) (Icc (-U) U)ᶜ := by
    refine ((integrable_exp_neg_mul_sq ha).const_mul (D*C)).integrableOn.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Icc.compl)] with t ht
    simpa only [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hD hC) (Real.exp_pos _).le)] using hTailB t ht
  rw [← integrableOn_univ,← union_compl_self (Icc (-U) U)]
  exact hNull.union hOut

end KPZJT
