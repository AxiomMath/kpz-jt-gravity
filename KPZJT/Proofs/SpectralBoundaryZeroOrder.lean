module

public import KPZJT.Proofs.SpectralBoundaryWall
public import KPZJT.Proofs.SpectralBoundaryNorms
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.Data.Finsupp.Indicator

public section

open Filter Set MeasureTheory
open scoped Topology BigOperators ENNReal

namespace KPZJT

theorem exponent_inv_mesh_le {eps K t : ℝ} (he : 0 < eps) (hK : 0 ≤ K)
    (ht : t ≤ -(Real.log eps⁻¹)/2) : eps^(-K) ≤ Real.exp ((2*K) * |t|) := by
  rw [Real.rpow_def_of_pos he]
  apply Real.exp_le_exp.mpr
  rw [Real.log_inv] at ht
  have h := mul_le_mul_of_nonneg_left (neg_le_abs t) (show 0 ≤ 2*K by positivity)
  have h' := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*K by positivity)
  linarith

theorem normalized_boundaryCoefficient_uniform_exp_growth_of_le {x y : ℝ} (hxy : x ≤ y) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ∀ n : ℕ, ‖boundaryCoefficient eps x y n / boundaryOmega eps x y‖ ≤
        C * Real.exp (D * |(softEdgePoint eps (n, 0)).1|) := by
  obtain ⟨C, K, D, hC, hK, hD, hG⟩ := normalized_boundaryCoefficient_global_growth x y
  let B := (3/2 : ℝ) * (2 : ℝ)^(2*(x-y))
  let E := D + 2*K + |x| + |y|
  let H := C + 3*Real.exp |x| + B*(3*Real.exp |y|)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨H, E, by dsimp [H]; positivity, by dsimp [E]; positivity, ?_⟩
  filter_upwards [hG, eventually_boundaryEdge_window, eventually_boundaryZeta_norm_bounds x y]
    with eps hG he hz n
  obtain ⟨he₀, he₁, he⟩ := he
  let t := (softEdgePoint eps (n, 0)).1
  by_cases h : -(Real.log eps⁻¹)/2 ≤ t
  · have hx := norm_boundaryEdge_fwdDiff_le he₀ he₁ x y n 0 (he t h)
    have hy := norm_boundaryEdge_fwdDiff_le he₀ he₁ y x n 0 (he t h)
    simp only [Function.iterate_zero, id_eq, pow_zero, Nat.factorial_zero, Nat.cast_one,
      Nat.cast_zero, add_zero, one_mul] at hx hy
    have hζ : ‖boundaryZeta eps x y‖ ≤ B := by
      refine hz.2.trans ?_
      rw [← mul_assoc]
      apply mul_le_of_le_one_right hB
      exact Real.rpow_le_one he₀.le he₁ (by linarith)
    rw [boundaryCoefficient_two_edges he₀]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hxE : |x| * (|t| + 1) ≤ E * |t| + |x| := by
      have hx' : |x| ≤ E := by dsimp [E]; linarith [abs_nonneg y]
      have h' := mul_le_mul_of_nonneg_right hx' (abs_nonneg t)
      linarith
    have hyE : |y| * (|t| + 1) ≤ E * |t| + |y| := by
      have hy' : |y| ≤ E := by dsimp [E]; linarith [abs_nonneg x]
      have h' := mul_le_mul_of_nonneg_right hy' (abs_nonneg t)
      linarith
    have hxe := (Real.exp_le_exp.mpr hxE)
    have hye := (Real.exp_le_exp.mpr hyE)
    rw [Real.exp_add] at hxe hye
    change ‖boundaryEdge eps x y n‖ + ‖boundaryZeta eps x y‖ * ‖boundaryEdge eps y x n‖ ≤
      H * Real.exp (E * |t|)
    calc
      _ ≤ (3*(Real.exp (E * |t|)*Real.exp |x|)) + B*(3*(Real.exp (E * |t|)*Real.exp |y|)) :=
        add_le_add (hx.trans (mul_le_mul_of_nonneg_left hxe (by norm_num)))
          (mul_le_mul hζ (hy.trans (mul_le_mul_of_nonneg_left hye (by norm_num)))
            (norm_nonneg _) hB)
      _ = (3*Real.exp |x| + B*(3*Real.exp |y|))*Real.exp (E * |t|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [H]; linarith) (Real.exp_pos _).le
  · have hb := hG n
    change ‖boundaryCoefficient eps x y n / boundaryOmega eps x y‖ ≤ C*eps^(-K)*Real.exp (D * |t|) at hb
    have hmesh := exponent_inv_mesh_le he₀ hK (le_of_lt (not_le.mp h))
    refine hb.trans ?_
    calc
      _ ≤ C * Real.exp ((2*K) * |t|) * Real.exp (D * |t|) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmesh hC.le) (Real.exp_pos _).le
      _ = C * Real.exp ((D+2*K) * |t|) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ _ := by
        apply mul_le_mul _ _ (Real.exp_pos _).le (by dsimp [H]; positivity)
        · dsimp [H]
          linarith [Real.exp_pos |x|, mul_nonneg hB (show 0 ≤ 3*Real.exp |y| by positivity)]
        · apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg t)
          dsimp [E]
          linarith [abs_nonneg x, abs_nonneg y]

/-- If the alternating edge is bounded, the zero-order weighted lattice norm controls
the homogeneous boundary uniformly. -/
theorem uniformBoundaryBound_zero_of_le {x y : ℝ} (hxy : x ≤ y) : UniformBoundaryBound x y 0 := by
  obtain ⟨C, D, hC, hD, h⟩ := normalized_boundaryCoefficient_uniform_exp_growth_of_le hxy
  obtain ⟨L, hL, hpair⟩ := norm_latticeBoundaryPair_le
  refine ⟨D+1, fun rho hρ => ⟨C*Real.exp D*L, by positivity, ?_⟩⟩
  filter_upwards [h, eventually_boundaryEdge_window] with eps hG he F
  let G := fun a : ℕ × ℤ => boundaryCoefficient eps x y a.1 / boundaryOmega eps x y
  have hEq : homogeneousBoundary eps x y F = (eps : ℂ) * ∑ a ∈ F.support, G a * F a := by
    unfold homogeneousBoundary
    rw [tsum_eq_sum (s := F.support)]
    · rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by dsimp [G]; ring
    · intro a ha
      rw [Finsupp.notMem_support_iff.mp ha, mul_zero]
  rw [hEq]
  have hh := hpair he.1 he.2.1 hC hD hρ.le G F (fun a => hG a.1)
  simpa [discreteBoundaryNorm] using hh

private theorem eventually_mul_eps_le (C b : ℝ) (hb : 0 < b) :
    ∀ᶠ eps in 𝓝[>] (0 : ℝ), C*eps ≤ b := by
  have hc : Continuous (fun eps : ℝ => C*eps) := by fun_prop
  have h := hc.continuousAt (x := (0 : ℝ)) |>.tendsto
  simp only [mul_zero] at h
  exact (h.eventually_le_const hb).filter_mono nhdsWithin_le_nhds

private theorem eventually_signed_boundaryCoefficient_lower (x y : ℝ) :
    ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ n : ℕ,
      (softEdgePoint eps (n, 0)).1 ∈ Icc 0 1 →
      ‖boundaryZeta eps x y‖ * (Real.exp (-|y|)/2) - (Real.exp |x|+1) ≤
        ((boundaryCoefficient eps x y n / boundaryOmega eps x y) * (-1 : ℂ)^n).re := by
  let b := Real.exp (-|y|)/2
  have hb : 0 < b := by dsimp [b]; positivity
  filter_upwards [eventually_boundaryEdge_window, eventually_mul_eps_le (2*Real.exp 1) (1/8) (by norm_num),
    eventually_mul_eps_le (96*Real.exp |x+1|) 1 zero_lt_one,
    eventually_mul_eps_le (96*Real.exp |y+1|) b hb] with eps he ht hX hY n hn
  let t := (softEdgePoint eps (n, 0)).1
  have he₀ := he.1
  have ht' : 2*eps*Real.exp (1-t) ≤ 1/8 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hn.1] : 1-t ≤ 1))
      (by positivity)).trans (by linarith only [ht])
  have hU := boundaryEdge_local_approximation he.1 he.2.1 x y n ht'
  have hV := boundaryEdge_local_approximation he.1 he.2.1 y x n ht'
  have hExp (k : ℝ) : |k*t| ≤ |k| := by
    rw [abs_mul, abs_of_nonneg hn.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hn.2
  have hh (k : ℝ) : -k*t ≤ |k| := by
    rw [neg_mul]
    exact (neg_le_abs (k*t)).trans (hExp k)
  have hk (k : ℝ) : -|k| ≤ -k*t := by linarith only [(le_abs_self _).trans (hExp k)]
  have hu : ‖boundaryEdge eps x y n‖ ≤ Real.exp |x|+1 := by
    have h1 := (norm_sub_norm_le (boundaryEdge eps x y n) (Real.exp (-x*t) : ℂ)).trans hU
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hh (x+1)))
      (show 0 ≤ 96*eps by positivity)
    linarith only [h1, h2, hX, Real.exp_le_exp.mpr (hh x)]
  have hv : b ≤ (boundaryEdge eps y x n).re := by
    have h1 := Complex.abs_re_le_norm (boundaryEdge eps y x n - (Real.exp (-y*t) : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re] at h1
    have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hh (y+1)))
      (show 0 ≤ 96*eps by positivity)
    have h3 : ‖boundaryEdge eps y x n - (Real.exp (-y*t) : ℂ)‖ ≤ b :=
      hV.trans (h2.trans (by linarith only [hY]))
    have h4 := abs_le.mp (h1.trans h3)
    dsimp only [b] at *
    linarith only [h4.1, Real.exp_le_exp.mpr (hk y)]
  obtain ⟨w, hw, hW⟩ := boundaryZeta_real he.1 x y
  have hPar : (-1 : ℂ)^n * (-1 : ℂ)^n = 1 := by rw [← mul_pow]; simp
  have hS : (boundaryEdge eps x y n + (-1 : ℂ)^n * boundaryZeta eps x y *
      boundaryEdge eps y x n) * (-1 : ℂ)^n =
      boundaryEdge eps x y n * (-1 : ℂ)^n + (w : ℂ) * boundaryEdge eps y x n := by
    rw [hW]
    linear_combination (w : ℂ) * boundaryEdge eps y x n * hPar
  have hRe : ((w : ℂ) * boundaryEdge eps y x n).re = w * (boundaryEdge eps y x n).re := by
    simp [Complex.mul_re]
  rw [boundaryCoefficient_two_edges he.1, hS, Complex.add_re, hRe, hW, Complex.norm_real,
    Real.norm_of_nonneg hw.le]
  have hLp := Complex.abs_re_le_norm (boundaryEdge eps x y n * (-1 : ℂ)^n)
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one] at hLp
  have ht₀ := (abs_le.mp (hLp.trans hu)).1
  have hMul := mul_le_mul_of_nonneg_left hv hw.le
  dsimp only [b] at hMul
  linarith only [ht₀, hMul]

private noncomputable def boundaryTestSites (eps : ℝ) : Finset (ℕ × ℤ) :=
  let m := (softEdge eps).toNat
  let N := ⌊eps⁻¹⌋₊
  (Finset.Ico m (m+N)) ×ˢ (Finset.Ico (0 : ℤ) (N : ℤ))

private noncomputable def boundaryTestVector (eps : ℝ) : (ℕ × ℤ) →₀ ℂ :=
  Finsupp.indicator (boundaryTestSites eps) (fun a _ => (-1 : ℂ)^a.1)

private theorem boundaryTestVector_support (eps : ℝ) :
    (boundaryTestVector eps).support = boundaryTestSites eps := by
  ext a
  constructor
  · apply Finsupp.support_indicator_subset
  · intro ha
    rw [Finsupp.mem_support_iff]
    dsimp only [boundaryTestVector]
    rw [Finsupp.indicator_of_mem ha]
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

private theorem boundaryTestVector_mem_point {eps : ℝ} (he : 0 < eps) (he₁ : eps ≤ 1)
    {a : ℕ × ℤ} (ha : a ∈ (boundaryTestVector eps).support) :
    (softEdgePoint eps a).1 ∈ Icc 0 1 ∧ (softEdgePoint eps a).2 ∈ Icc 0 1 := by
  let m := (softEdge eps).toNat
  let N := ⌊eps⁻¹⌋₊
  have hm : 0 ≤ softEdge eps := Int.floor_nonneg.mpr
    (mul_nonneg (by positivity) (Real.log_nonneg ((one_le_inv₀ he).mpr he₁)))
  have hm' : (m : ℝ) = (softEdge eps : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hm
  rw [boundaryTestVector_support, boundaryTestSites, Finset.mem_product,
    Finset.mem_Ico, Finset.mem_Ico] at ha
  have hn : (N : ℝ) ≤ eps⁻¹ := Nat.floor_le (inv_nonneg.mpr he.le)
  have hmax := mul_le_mul_of_nonneg_left hn he.le
  rw [mul_inv_cancel₀ he.ne'] at hmax
  have h₁ : (m : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast ha.1.1
  have h₂ : (a.1 : ℝ) < (m+N : ℝ) := by exact_mod_cast ha.1.2
  have h₃ : 0 ≤ (a.2 : ℝ) := by exact_mod_cast ha.2.1
  have h₄ : (a.2 : ℝ) < (N : ℝ) := by exact_mod_cast ha.2.2
  refine ⟨⟨mul_nonneg he.le ?_, ?_⟩, ⟨mul_nonneg he.le h₃, ?_⟩⟩
  · simpa only [hm'] using sub_nonneg.mpr h₁
  · exact (mul_le_mul_of_nonneg_left (by linarith : (a.1 : ℝ)-(softEdge eps : ℝ) ≤ N) he.le).trans hmax
  · exact (mul_le_mul_of_nonneg_left h₄.le he.le).trans hmax

private theorem boundaryTestVector_card (eps : ℝ) : (boundaryTestVector eps).support.card = ⌊eps⁻¹⌋₊^2 := by
  rw [boundaryTestVector_support, boundaryTestSites, Finset.card_product, Nat.card_Ico, Int.card_Ico]
  simp [pow_two]

private theorem norm_boundaryTestVector_eq_one (eps : ℝ) {a : ℕ × ℤ}
    (ha : a ∈ (boundaryTestVector eps).support) : ‖boundaryTestVector eps a‖ = 1 := by
  rw [boundaryTestVector_support] at ha
  simp [boundaryTestVector, Finsupp.indicator_of_mem ha]

private theorem zeroOrder_boundaryTestVector_le {eps : ℝ} (he : 0 < eps) (he₁ : eps ≤ 1)
    (rho : ℝ) :
    discreteBoundaryNorm eps rho 0 (boundaryTestVector eps) ≤ Real.exp (4 * |rho|) * (⌊eps⁻¹⌋₊ : ℝ) := by
  let F := boundaryTestVector eps
  let B := Real.exp (4 * |rho|)
  have hF : Measurable (cellEmbedding eps F) := measurable_cellEmbedding eps F
  have hw : Continuous (exponentialSpatialWeight rho) := by unfold exponentialSpatialWeight; fun_prop
  have hg : AEStronglyMeasurable (fun z => exponentialSpatialWeight rho z * cellEmbedding eps F z)
      (volume : Measure (ℝ × ℝ)) := hw.aestronglyMeasurable.mul hF.aestronglyMeasurable
  have hbound (z : ℝ × ℝ) :
      ‖exponentialSpatialWeight rho z * cellEmbedding eps F z‖ ≤ B * ‖cellEmbedding eps F z‖ := by
    by_cases hu : z ∈ ⋃ a, softEdgeCell eps a
    · obtain ⟨a, ha⟩ := mem_iUnion.mp hu
      by_cases hfa : a ∈ F.support
      · have hP := boundaryTestVector_mem_point he he₁ hfa
        have H₁ : 0 ≤ z.1 ∧ z.1 ≤ 2 := ⟨hP.1.1.trans ha.1.1, by linarith [hP.1.2, ha.1.2]⟩
        have H₂ : 0 ≤ z.2 ∧ z.2 ≤ 2 := ⟨hP.2.1.trans ha.2.1, by linarith [hP.2.2, ha.2.2]⟩
        rw [norm_mul, exponentialSpatialWeight, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, abs_of_nonneg H₁.1, abs_of_nonneg H₂.1]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply Real.exp_le_exp.mpr
        exact ((mul_le_mul_of_nonneg_right (le_abs_self rho) (add_nonneg H₁.1 H₂.1)).trans
          (mul_le_mul_of_nonneg_left (show z.1+z.2 ≤ 4 by linarith [H₁.2, H₂.2]) (abs_nonneg _))).trans_eq (mul_comm _ _)
      · rw [cellEmbedding_on_cell he F ha, Finsupp.notMem_support_iff.mp hfa]
        simp
    · rw [cellEmbedding_zero_off_cells he F hu]
      simp
  have H := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := B) hg (ae_of_all _ hbound) 2
  have hfin := (memLp_weighted_cellEmbedding he 0 F).eLpNorm_lt_top.ne
  simp only [exponentialSpatialWeight, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul] at hfin
  have HB := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) H
  have hE := eLpNorm_cellEmbedding_finsupp_exact he F
  rw [show (∑ a ∈ F.support, ‖F a‖^2) = ((F.support.card : ℕ) : ℝ) by
    calc
      _ = ∑ _a ∈ F.support, (1 : ℝ) := Finset.sum_congr rfl fun a ha => by
        rw [norm_boundaryTestVector_eq_one eps ha, one_pow]
      _ = _ := by simp, boundaryTestVector_card, Nat.cast_pow,
    Real.sqrt_sq (Nat.cast_nonneg _)] at hE
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, hE] at HB
  simpa [discreteBoundaryNorm, B] using HB

theorem le_of_uniformBoundaryBound_zero {x y : ℝ} (h : UniformBoundaryBound x y 0) : x ≤ y := by
  by_contra! hxy
  obtain ⟨R, hR⟩ := h
  let rho := R+1
  obtain ⟨C, hC, hB⟩ := hR rho (by dsimp [rho]; linarith)
  let A := C*Real.exp (4 * |rho|)
  let b := Real.exp (-|y|)/2
  let c := Real.exp |x|+1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hlower : Tendsto (fun eps : ℝ => (1/2)*(2 : ℝ)^(2*(x-y))*eps^(2*(y-x))) (𝓝[>] 0) atTop := by
    exact (tendsto_rpow_neg_nhdsGT_zero (by linarith : 2*(y-x) < 0)).const_mul_atTop (by positivity)
  have hζ := hlower.eventually_gt_atTop ((2*A+c)/b)
  have hx := eventually_signed_boundaryCoefficient_lower x y
  have hh := eventually_boundaryZeta_norm_bounds x y
  have hev : ∀ᶠ eps : ℝ in 𝓝[>] 0, False := by
    filter_upwards [hB, hx, hh, hζ, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))]
      with eps hB hx hh hζ he he₁
    change 0 < eps at he
    change eps < 1/2 at he₁
    let F := boundaryTestVector eps
    let N := (⌊eps⁻¹⌋₊ : ℝ)
    have hN : 1/2 ≤ eps*N := by
      have ho := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one eps⁻¹) he
      rw [mul_inv_cancel₀ he.ne', mul_add, mul_one] at ho
      dsimp [N]
      linarith
    have hpN : 0 < N := by
      by_contra! hN'
      nlinarith [mul_nonpos_of_nonneg_of_nonpos he.le hN']
    have hu := (hB F).trans (mul_le_mul_of_nonneg_left
      (zeroOrder_boundaryTestVector_le he (by linarith) rho) hC)
    have hu' : ‖homogeneousBoundary eps x y F‖ ≤ A*N := by simpa [A, N, mul_assoc] using hu
    have hζ' : 2*A+c < ‖boundaryZeta eps x y‖*b := by
      have hcmp := lt_of_lt_of_le hζ (by simpa only [mul_assoc] using hh.1)
      exact (div_lt_iff₀ hb).mp hcmp
    have ht : ∀ a ∈ F.support, 2*A <
        ((boundaryCoefficient eps x y a.1 / boundaryOmega eps x y) * F a).re := by
      intro a ha
      have hp := boundaryTestVector_mem_point he (by linarith) ha
      have hfa : a ∈ boundaryTestSites eps := boundaryTestVector_support eps ▸ ha
      dsimp only [F, boundaryTestVector]
      rw [Finsupp.indicator_of_mem hfa]
      exact (by linarith : 2*A < ‖boundaryZeta eps x y‖*b-c).trans_le (hx a.1 hp.1)
    have hcard : (F.support.card : ℝ) = N^2 := by rw [boundaryTestVector_card, Nat.cast_pow]
    have hn : F.support.Nonempty := by
      apply Finset.card_pos.mp
      exact_mod_cast (by rw [hcard]; positivity : 0 < (F.support.card : ℝ))
    have hRe := (le_abs_self (homogeneousBoundary eps x y F).re).trans
      ((Complex.abs_re_le_norm _).trans hu')
    rw [homogeneousBoundary_eq_finsupp_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.re_sum] at hRe
    have hsum := Finset.sum_lt_sum_of_nonempty hn ht
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at hsum
    nlinarith [mul_lt_mul_of_pos_left hsum he,
      mul_le_mul_of_nonneg_right hN (mul_nonneg hA hpN.le), hRe]
  exact (NeBot.ne inferInstance) (eventually_false_iff_eq_bot.mp hev)

theorem uniformBoundaryBound_zero_iff (x y : ℝ) : UniformBoundaryBound x y 0 ↔ x ≤ y :=
  ⟨le_of_uniformBoundaryBound_zero, uniformBoundaryBound_zero_of_le⟩

end KPZJT
