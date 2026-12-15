import KPZJT.Proofs.FiniteAWStages
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

open Set Filter MeasureTheory
open scoped Topology Interval BigOperators

namespace KPZJT

private theorem analyticAt_awScaledWeight {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (a : Fin 4 → ℂ) {g : ℂ → ℂ} {p : ℂ × ℂ} (hp : p.2 ≠ 0)
    (hg : AnalyticAt ℂ g p.2)
    (hP : ∀ j, qPochhammer q (p.1*a j*p.2) ≠ 0 ∧ qPochhammer q (p.1*a j/p.2) ≠ 0) :
    AnalyticAt ℂ (fun x : ℂ × ℂ => awMomentWeight (qPochhammer q) (fun j => x.1*a j) g x.2) p := by
  have hqP (z : ℂ) : AnalyticAt ℂ (qPochhammer q) z :=
    qPochhammer_analyticOnNhd hq hq₁ z (mem_univ _)
  have hπ₁ : AnalyticAt ℂ (fun x : ℂ × ℂ => x.1) p := analyticAt_fst
  have hπ₂ : AnalyticAt ℂ (fun x : ℂ × ℂ => x.2) p := analyticAt_snd
  have hpar (j : Fin 4) : AnalyticAt ℂ (fun x : ℂ × ℂ => x.1*a j) p :=
    hπ₁.mul analyticAt_const
  have hν₁ := (hqP _).comp (hπ₂.pow (n := 2))
  have hν₂ := (hqP _).comp ((hπ₂.pow (n := 2)).inv (pow_ne_zero 2 hp))
  have hδ (j : Fin 4) : AnalyticAt ℂ (fun x : ℂ × ℂ =>
      qPochhammer q (x.1 * a j * x.2) * qPochhammer q (x.1 * a j / x.2)) p :=
    ((hqP _).comp ((hpar j).mul hπ₂)).mul ((hqP _).comp ((hpar j).div hπ₂ hp))
  apply ((hg.comp hπ₂).mul (hν₁.mul hν₂)).div
  · have ha₄ := hπ₂.mul ((hδ 0).mul ((hδ 1).mul ((hδ 2).mul (hδ 3))))
    convert ha₄ using 1
    funext x
    simp only [Fin.prod_univ_four, Pi.mul_apply]
    ring
  · exact mul_ne_zero hp (Finset.prod_ne_zero_iff.mpr (fun j _ => mul_ne_zero (hP j).1 (hP j).2))

private theorem differentiableOn_contour_integral_of_continuous_derivatives
    {G G' : ℂ → ℝ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hG : ContinuousOn (Function.uncurry G) (U ×ˢ Icc (0 : ℝ) 1))
    (hG' : ContinuousOn (Function.uncurry G') (U ×ˢ Icc (0 : ℝ) 1))
    (hdiff : ∀ x ∈ U, ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivAt (fun y => G y θ) (G' x θ) x) :
    DifferentiableOn ℂ (fun y => ∫ θ in (0 : ℝ)..1, G y θ) U := by
  intro x hx
  obtain ⟨ε,hε,hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let s := Metric.closedBall x (ε/2)
  have hs : s ∈ 𝓝 x := Metric.closedBall_mem_nhds x (half_pos hε)
  have hsU : s ⊆ U := (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεU
  have hK : IsCompact (s ×ˢ Icc (0 : ℝ) 1) := (isCompact_closedBall _ _).prod isCompact_Icc
  have hbounded : Bornology.IsBounded ((Function.uncurry G') '' (s ×ˢ Icc (0 : ℝ) 1)) :=
    (hK.image_of_continuousOn (hG'.mono (prod_mono hsU Subset.rfl))).isBounded
  obtain ⟨M,hM⟩ := hbounded.exists_norm_le
  have hcontOn {H : ℂ → ℝ → ℂ} (hH : ContinuousOn (Function.uncurry H)
      (U ×ˢ Icc (0 : ℝ) 1)) (y : ℂ) (hy : y ∈ U) : ContinuousOn (H y) (Icc 0 1) := by
    have hm : MapsTo (fun θ : ℝ => (y,θ)) (Icc 0 1) (U ×ˢ Icc 0 1) := fun _ hθ => ⟨hy,hθ⟩
    exact hH.comp (continuous_const.prodMk continuous_id).continuousOn hm
  have hIoc : uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact uIoc_subset_uIcc
  have hmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (G y)
      ((volume : Measure ℝ).restrict (uIoc 0 1)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact ((hcontOn hG y hy).mono hIoc).aestronglyMeasurable measurableSet_uIoc
  have hF₁ := (hcontOn hG x hx).intervalIntegrable_of_Icc
    (μ := (volume : Measure ℝ)) (zero_le_one : (0 : ℝ) ≤ 1)
  have hF₂ : AEStronglyMeasurable (G' x) ((volume : Measure ℝ).restrict (uIoc 0 1)) :=
    ((hcontOn hG' x hx).mono hIoc).aestronglyMeasurable measurableSet_uIoc
  have hbound : ∀ᵐ θ ∂(volume : Measure ℝ), θ ∈ uIoc (0 : ℝ) 1 →
      ∀ y ∈ s, ‖G' y θ‖ ≤ M := .of_forall fun θ hθ y hy =>
    hM (G' y θ) (mem_image_of_mem (Function.uncurry G')
      (show (y,θ) ∈ s ×ˢ Icc (0 : ℝ) 1 from ⟨hy,hIoc hθ⟩))
  have hd : ∀ᵐ θ ∂(volume : Measure ℝ), θ ∈ uIoc (0 : ℝ) 1 →
      ∀ y ∈ s, HasDerivAt (fun z => G z θ) (G' y θ) y := .of_forall fun θ hθ y hy =>
    hdiff y (hsU hy) θ (hIoc hθ)
  have hmain : HasDerivAt (fun y => ∫ θ in (0 : ℝ)..1, G y θ)
      (∫ θ in (0 : ℝ)..1, G' x θ) x :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hs hmeas hF₁ hF₂ hbound intervalIntegrable_const hd).2
  exact hmain.differentiableAt.differentiableWithinAt

set_option maxHeartbeats 700000 in
theorem differentiableOn_awScaled_curveIntegral {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (a : Fin 4 → ℂ) (L : AWSmoothLoop) {g : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hg : ∀ z : ℂ, z ≠ 0 → AnalyticAt ℂ g z)
    (hdisj : ∀ w ∈ U, Disjoint L.trace
      (insert 0 (awInteriorStrings q (fun j => w * a j) ∪
        awExteriorStrings q (fun j => w * a j)))) :
    DifferentiableOn ℂ (fun w => ∫ θ in (0 : ℝ)..1, deriv L.param θ •
      awMomentWeight (qPochhammer q) (fun j => w*a j) g (L.param θ)) U := by
  let F (p : ℂ × ℂ) := awMomentWeight (qPochhammer q) (fun j => p.1*a j) g p.2
  have ha (p : ℂ × ℂ) (hp : p ∈ U ×ˢ L.trace) : AnalyticAt ℂ F p := by
    have hn : p.2 ≠ 0 := fun e => Set.disjoint_left.mp (hdisj p.1 hp.1) hp.2 (Or.inl e)
    refine analyticAt_awScaledWeight hq hq₁ a hn (hg _ hn) fun j => ?_
    refine qPochhammer_ne_zero_of_avoids_strings hq hq₁ hn (fun h => ?_) (fun h => ?_)
    · exact Set.disjoint_left.mp (hdisj p.1 hp.1) hp.2 (Or.inr (Or.inl (mem_iUnion.mpr ⟨j,h⟩)))
    · exact Set.disjoint_left.mp (hdisj p.1 hp.1) hp.2 (Or.inr (Or.inr (mem_iUnion.mpr ⟨j,h⟩)))
  let G (x : ℂ) (θ : ℝ) := deriv L.param θ * F (x,L.param θ)
  let G' (x : ℂ) (θ : ℝ) := deriv L.param θ * fderiv ℂ F (x,L.param θ) (1,0)
  have hmaps (u : ℂ × ℝ) (hu : u ∈ U ×ˢ Icc 0 1) :
      (u.1,L.param u.2) ∈ U ×ˢ L.trace := ⟨hu.1,mem_image_of_mem _ hu.2⟩
  have hmapCont : Continuous (fun u : ℂ × ℝ => (u.1,L.param u.2)) :=
    continuous_fst.prodMk (L.smooth.continuous.comp continuous_snd)
  have hder : Continuous (fun u : ℂ × ℝ => deriv L.param u.2) :=
    (L.smooth.continuous_deriv le_rfl).comp continuous_snd
  have hFcont : ContinuousOn F (U ×ˢ L.trace) := fun p hp => (ha p hp).continuousAt.continuousWithinAt
  have hG : ContinuousOn (Function.uncurry G) (U ×ˢ Icc 0 1) :=
    hder.continuousOn.mul (hFcont.comp hmapCont.continuousOn hmaps)
  have hG' : ContinuousOn (Function.uncurry G') (U ×ˢ Icc 0 1) := by
    have hh : ContinuousOn (fderiv ℂ F) (U ×ˢ L.trace) :=
      fun p hp => (ha p hp).fderiv.continuousAt.continuousWithinAt
    exact hder.continuousOn.mul ((hh.comp hmapCont.continuousOn hmaps).clm_apply continuousOn_const)
  have hdiff (x : ℂ) (hx : x ∈ U) (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun y => G y θ) (G' x θ) x := by
    have hF : HasFDerivAt F (fderiv ℂ F (x,L.param θ)) (x,L.param θ) :=
      (ha (x,L.param θ) ⟨hx,mem_image_of_mem _ hθ⟩).differentiableAt.hasFDerivAt
    have hpair : HasDerivAt (fun y : ℂ => (y,L.param θ)) (1,0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x (L.param θ))
    have hpart : HasDerivAt (fun y : ℂ => F (y,L.param θ))
        (fderiv ℂ F (x,L.param θ) (1,0)) x :=
      HasFDerivAt.comp_hasDerivAt (f := fun y : ℂ => (y,L.param θ)) x hF hpair
    exact HasDerivAt.const_mul (deriv L.param θ) hpart
  have hmain := differentiableOn_contour_integral_of_continuous_derivatives hU hG hG' hdiff
  simpa only [G, F, smul_eq_mul] using hmain

end KPZJT
