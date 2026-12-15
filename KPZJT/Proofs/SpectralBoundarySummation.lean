module

public import KPZJT.Proofs.SpectralBoundaryCellTests
import Mathlib.Topology.Algebra.InfiniteSum.Real

public section

open Set Filter MeasureTheory Finset
open scoped Topology ENNReal BigOperators

namespace KPZJT

private abbrev Site := ℕ × ℤ

private noncomputable def edgeRadius (eps : ℝ) (a : Site) : ℝ :=
  |(softEdgePoint eps a).1| + |(softEdgePoint eps a).2|

private def realRadius (z : ℝ × ℝ) : ℝ := |z.1|+|z.2|

private theorem integrable_realRadius_decay :
    Integrable (fun z : ℝ × ℝ => Real.exp (-realRadius z)) volume := by
  convert boundary_integrable_exp_neg_abs.mul_prod boundary_integrable_exp_neg_abs using 1
  ext z
  dsimp [realRadius]
  rw [← Real.exp_add, neg_add]

private theorem cellValue_bound_for_decay {eps A : ℝ} (he : 0 < eps) (he₁ : eps ≤ 1)
    (hA : 0 ≤ A) (F : Site → ℂ) (hF : ∀ a, ‖F a‖ ≤ A*Real.exp (-edgeRadius eps a)) :
    ∀ z : ℝ × ℝ, ‖(eps : ℂ)*cellEmbedding eps F z‖ ≤ (A*Real.exp 2)*Real.exp (-realRadius z) := by
  intro z
  by_cases hz : z ∈ ⋃ a, softEdgeCell eps a
  · obtain ⟨a, ha⟩ := mem_iUnion.mp hz
    rw [cellEmbedding_on_cell he _ ha, ← mul_assoc, mul_inv_cancel₀
      (Complex.ofReal_ne_zero.mpr he.ne'), one_mul]
    refine (hF a).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA
    have h₁ := abs_add_le (z.1-(softEdgePoint eps a).1) (softEdgePoint eps a).1
    have h₂ := abs_add_le (z.2-(softEdgePoint eps a).2) (softEdgePoint eps a).2
    have hdist₁ : |z.1-(softEdgePoint eps a).1| ≤ eps :=
      abs_le.mpr ⟨by linarith [ha.1.1], by linarith [ha.1.2]⟩
    have hdist₂ : |z.2-(softEdgePoint eps a).2| ≤ eps :=
      abs_le.mpr ⟨by linarith [ha.2.1], by linarith [ha.2.2]⟩
    rw [sub_add_cancel] at h₁ h₂
    dsimp only [edgeRadius, realRadius]
    linarith
  · rw [cellEmbedding_zero_off_cells he _ hz, mul_zero, norm_zero]
    positivity

theorem mesh_summable_norm_of_decay :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {eps A : ℝ}, 0 < eps → eps ≤ 1 → 0 ≤ A →
      ∀ F : (ℕ × ℤ) → ℂ,
        (∀ a, ‖F a‖ ≤ A*Real.exp (-(|(softEdgePoint eps a).1|+|(softEdgePoint eps a).2|))) →
        Summable (fun a => ‖F a‖) ∧ eps^2 * (∑' a, ‖F a‖) ≤ A*L := by
  let L := Real.exp 2 * ∫ z : ℝ × ℝ, Real.exp (-realRadius z)
  have hL : 0 ≤ L := mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)
  refine ⟨L, hL, ?_⟩
  intro eps A he he₁ hA F hF
  let g := fun z => (eps : ℂ)*cellEmbedding eps F z
  have hb := cellValue_bound_for_decay he he₁ hA F hF
  have hg : Integrable g volume := (integrable_realRadius_decay.const_mul (A*Real.exp 2)).mono
    ((measurable_cellEmbedding eps F).const_mul _).aestronglyMeasurable
    (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hb z)
  have hS (s : Finset Site) : eps^2 * (∑ a ∈ s, ‖F a‖) ≤ A*L := by
    have hCell (a : Site) : ∫ z in softEdgeCell eps a, ‖g z‖ = eps^2 * ‖F a‖ := by
      have hEq : EqOn (fun z => ‖g z‖) (fun _ => ‖F a‖) (softEdgeCell eps a) := by
        intro z hz
        dsimp only [g]
        rw [cellEmbedding_on_cell he F hz, ← mul_assoc, mul_inv_cancel₀
          (Complex.ofReal_ne_zero.mpr he.ne'), one_mul]
      rw [setIntegral_congr_fun (measurableSet_softEdgeCell eps a) hEq,
        setIntegral_const, measureReal_def, volume_softEdgeCell, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal he.le, smul_eq_mul]
    rw [Finset.mul_sum, ← Finset.sum_congr rfl (fun a _ => hCell a),
      ← integral_biUnion_finset s (fun a _ => measurableSet_softEdgeCell eps a)
        ((pairwise_disjoint_softEdgeCell he).set_pairwise (↑s)) (fun _ _ => hg.norm.integrableOn)]
    refine ((setIntegral_mono_set hg.norm.integrableOn (ae_of_all _ fun _ => norm_nonneg _)
      (subset_univ (⋃ a ∈ s, softEdgeCell eps a)).eventuallySubset)).trans ?_
    rw [Measure.restrict_univ]
    calc
      _ ≤ ∫ z : ℝ × ℝ, (A*Real.exp 2)*Real.exp (-realRadius z) :=
        integral_mono hg.norm (integrable_realRadius_decay.const_mul _) hb
      _ = A*L := by rw [integral_const_mul]; dsimp [L]; ring
  have hBound (s : Finset Site) : ∑ a ∈ s, (eps^2 * ‖F a‖) ≤ A*L := by
    rw [← Finset.mul_sum]
    exact hS s
  have hs := summable_of_sum_le (fun a => mul_nonneg (sq_nonneg _) (norm_nonneg _)) hBound
  have hs' := (summable_mul_left_iff (pow_ne_zero 2 he.ne')).mp hs
  refine ⟨hs', ?_⟩
  rw [← tsum_mul_left]
  exact Real.tsum_le_of_sum_le (fun a => mul_nonneg (sq_nonneg _) (norm_nonneg _)) hBound

@[expose] noncomputable def mainBoundaryTsum (eps x y : ℝ) (F : ℕ × ℤ → ℂ) : ℂ :=
  (eps : ℂ)*∑' a, mainEdge eps x y a.1 * F a

private theorem eventually_boundaryZeta_pow_le_sq (x y : ℝ) (M : ℕ)
    (hM : 2 + 2*max (x-y) 0 < (M : ℝ)) :
    ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      eps^M * ‖boundaryZeta eps x y‖ ≤ (3/2)*(2 : ℝ)^(2*(x-y))*eps^2 := by
  filter_upwards [eventually_boundaryZeta_norm_bounds x y, eventually_boundaryEdge_window]
    with eps hz he
  have hpow : 2 ≤ (M : ℝ)+2*(y-x) := by linarith [le_max_left (x-y) (0 : ℝ)]
  refine (mul_le_mul_of_nonneg_left hz.2 (pow_nonneg he.1.le _)).trans ?_
  rw [show eps^M*((3/2)*((2 : ℝ)^(2*(x-y))*eps^(2*(y-x)))) =
    ((3/2)*(2 : ℝ)^(2*(x-y)))*(eps^M*eps^(2*(y-x))) by ring,
    ← Real.rpow_natCast, ← Real.rpow_add he.1, ← Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge he.1 he.2.1 (by exact_mod_cast hpow))
    (by positivity)

/-- Masking in the free coordinate commutes with the Liouville difference. For either the
homogeneous or pinned projection, the alternating part is of higher order than the mesh. -/
theorem eventually_homogeneousBoundary_sub_main_le (x y : ℝ) (f : ℝ × ℝ → ℂ) (hf : f ∈ smoothExpSpace)
    (mask : ℤ → ℂ) (hm : ∀ j, ‖mask j‖ ≤ 1) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ‖homogeneousBoundary eps x y (fun a => mask a.2 * testCellProjection eps f a) -
        mainBoundaryTsum eps x y (fun a => mask a.2 * testCellProjection eps f a)‖ ≤ E*eps^2 := by
  obtain ⟨M,hM⟩ := exists_nat_gt (2+2*max (x-y) 0)
  obtain ⟨C₁,D₁,hC₁,hD₁,hmain⟩ := mainEdge_norm_growth x y
  obtain ⟨C₂,D₂,hC₂,hD₂,hcut⟩ := cutEdge_norm_diffs y x M
  obtain ⟨L,hL,hSum⟩ := mesh_summable_norm_of_decay
  let rho := max D₁ D₂+1
  have hρ₁ : D₁+1 ≤ rho := add_le_add (le_max_left _ _) le_rfl
  have hρ₂ : D₂+1 ≤ rho := add_le_add (le_max_right _ _) le_rfl
  obtain ⟨B,hB,hBnd⟩ := norm_testCellProjection_masked_differences f hf rho (by linarith) M mask hm
  let K := (2*Real.exp D₂)^M*C₂*B
  let Z := (3/2 : ℝ)*(2 : ℝ)^(2*(x-y))
  refine ⟨Z*(K*L), by dsimp [Z,K]; positivity, ?_⟩
  filter_upwards [eventually_boundaryEdge_window, hmain, hcut, eventually_cutEdge_zero y x M,
    eventually_boundaryZeta_pow_le_sq x y M hM] with eps he hmain hcut hzero hz
  have he₀ := he.1
  let F := fun a : Site => mask a.2 * testCellProjection eps f a
  let V := fun a : Site => cutEdge eps y x a.1
  let U := fun a : Site => mainEdge eps x y a.1
  let S := fun a : Site => (-1 : ℂ)^a.1
  let G := V*F
  have hF := hBnd eps he.1 he.2.1
  have hExp (D : ℝ) (hD : D+1 ≤ rho) (hD₀ : 0 ≤ D) (a : Site) :
      Real.exp (D * |(softEdgePoint eps a).1|)*Real.exp (-rho*edgeRadius eps a) ≤
        Real.exp (-edgeRadius eps a) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [edgeRadius]
    have hh := mul_le_mul_of_nonneg_right hD
      (add_nonneg (abs_nonneg (softEdgePoint eps a).1) (abs_nonneg (softEdgePoint eps a).2))
    nlinarith [mul_nonneg hD₀ (abs_nonneg (softEdgePoint eps a).2)]
  have hUF : ∀ a : Site, ‖(U*F) a‖ ≤ (eps*(C₁*B))*Real.exp (-edgeRadius eps a) := by
    intro a
    rw [Pi.mul_apply, norm_mul]
    refine (mul_le_mul (hmain a) (hF 0 (Nat.zero_le _) a) (norm_nonneg _) (by positivity)).trans ?_
    calc
      _ = (eps*(C₁*B))*(Real.exp (D₁ * |(softEdgePoint eps a).1|)*Real.exp (-rho*edgeRadius eps a)) := by
        dsimp [edgeRadius]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hExp D₁ hρ₁ hD₁ a) (by positivity)
  have hVG (k : ℕ) (hk : k ≤ M) (a : Site) :
      ‖((latticePhiDifference eps)^[k] G) a‖ ≤
        (eps*((2*Real.exp D₂)^k*C₂*B))*Real.exp (-edgeRadius eps a) := by
    have H := norm_phiDiff_iter_product_le he.1 he.2.1 hC₂ (by positivity : 0 ≤ eps*B) hD₂
      k V F (fun j hj a => hcut j (hj.trans hk) a) (fun j hj a => hF j (hj.trans hk) a) a
    refine H.trans ?_
    have hcoef : 0 ≤ eps*((2*Real.exp D₂)^k*C₂*B) := by positivity
    exact (show (2*Real.exp D₂)^k*C₂*(eps*B)*_ = (eps*((2*Real.exp D₂)^k*C₂*B)) *
      (Real.exp (D₂ * |(softEdgePoint eps a).1|)*Real.exp (-rho*edgeRadius eps a)) by
        dsimp [edgeRadius]; ring).le.trans (mul_le_mul_of_nonneg_left (hExp D₂ hρ₂ hD₂ a) hcoef)
  have hS (a : Site) : ‖S a‖ = 1 := by simp [S]
  have hsU := (hSum he.1 he.2.1 (by positivity) (U*F) hUF).1.of_norm
  have hsG (k : ℕ) (hk : k ≤ M) :=
    hSum he.1 he.2.1 (by positivity : 0 ≤ eps*((2*Real.exp D₂)^k*C₂*B))
      (fun a => S a * ((latticePhiDifference eps)^[k] G) a) (fun a => by
        rw [norm_mul, hS, one_mul]; exact hVG k hk a)
  have hsA : Summable (fun a => S a * G a) := (hsG 0 (Nat.zero_le _)).1.of_norm
  have hEq : homogeneousBoundary eps x y F - mainBoundaryTsum eps x y F =
      (eps : ℂ) * boundaryZeta eps x y * ∑' a, S a * G a := by
    unfold homogeneousBoundary mainBoundaryTsum
    rw [div_eq_mul_inv, mul_assoc, ← tsum_mul_left]
    have hterm (a : Site) : (boundaryOmega eps x y)⁻¹ * (boundaryCoefficient eps x y a.1 * F a) =
        (U*F) a + boundaryZeta eps x y * (S a * G a) := by
      rw [show (boundaryOmega eps x y)⁻¹ * (boundaryCoefficient eps x y a.1 * F a) =
        (boundaryCoefficient eps x y a.1 / boundaryOmega eps x y)*F a by ring]
      rw [boundaryCoefficient_split eps x y he.1 a.1]
      dsimp [S, G, U, V]
      ring
    simp_rw [hterm, hsU.tsum_add (hsA.mul_left _), tsum_mul_left, mul_add]
    change (eps : ℂ) * (∑' a : Site, (U*F) a) +
      (eps : ℂ)*(boundaryZeta eps x y*(∑' a : Site, S a*G a)) -
      (eps : ℂ)*(∑' a : Site, (U*F) a) = _
    ring
  change ‖homogeneousBoundary eps x y F - mainBoundaryTsum eps x y F‖ ≤ _
  rw [hEq, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg he.1.le]
  have hiden := congrArg norm (alternatingTsum_iter_diff eps he.1 M G (fun n hn j => by
    simp [G,V,hzero n hn]) (fun k hk => (hsG k hk).1.of_norm))
  change ‖(eps : ℂ)^M * ∑' a : Site, S a * ((latticePhiDifference eps)^[M] G) a‖ =
    ‖(-2 : ℂ)^M * ∑' a : Site, S a * G a‖ at hiden
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg he.1.le,
    norm_mul, norm_pow, norm_neg, Complex.norm_two] at hiden
  have hh : ‖∑' a : Site, S a * G a‖ ≤
      eps^M * (∑' a : Site, ‖S a * ((latticePhiDifference eps)^[M] G) a‖) := by
    refine ((le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans_eq
      hiden.symm).trans ?_
    exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hsG M le_rfl).1) (by positivity)
  have hS₁ : eps * (∑' a : Site, ‖S a * ((latticePhiDifference eps)^[M] G) a‖) ≤ K*L := by
    have H := (hsG M le_rfl).2
    change eps^2 * (∑' a : Site, ‖S a * ((latticePhiDifference eps)^[M] G) a‖) ≤ (eps*K)*L at H
    apply le_of_mul_le_mul_left _ he.1
    nlinarith only [H]
  calc
    _ ≤ (eps^M*‖boundaryZeta eps x y‖) *
        (eps * (∑' a : Site, ‖S a * ((latticePhiDifference eps)^[M] G) a‖)) := by
      exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)
    _ ≤ (Z*eps^2)*(K*L) := mul_le_mul hz hS₁
      (mul_nonneg he.1.le (tsum_nonneg fun _ => norm_nonneg _)) (by dsimp [Z]; positivity)
    _ = _ := by ring

end KPZJT
