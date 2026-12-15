import KPZJT.Proofs.FiniteAWWeight
import KPZJT.Proofs.FiniteAWUnitCircle

open Filter Set MeasureTheory
open scoped Topology BigOperators Interval

namespace KPZJT

theorem continuousOn_qPochhammer_joint :
    ContinuousOn (fun p : ℝ × ℂ => qPochhammer p.1 p.2) {p | |p.1| < 1} := by
  let U : Set (ℝ × ℂ) := {p | |p.1| < 1}
  have hU : IsOpen U := isOpen_lt continuous_fst.abs continuous_const
  let P (n : ℕ) (p : ℝ × ℂ) := ∏ k ∈ Finset.range n, (1 - p.2 * (p.1 : ℂ)^k)
  have hP (n : ℕ) : Continuous (P n) := by
    unfold P
    exact continuous_finsetProd _ fun k _ => by fun_prop
  have hconv : TendstoLocallyUniformlyOn P
      (fun p : ℝ × ℂ => qPochhammer p.1 p.2) atTop U := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mpr
    intro K hKU hK
    rcases K.eq_empty_or_nonempty with rfl | hn
    · exact tendstoUniformlyOn_empty
    obtain ⟨x,hx,hR⟩ := hK.exists_isMaxOn hn continuous_fst.abs.continuousOn
    let ρ := |x.1|
    have hρ₀ : 0 ≤ ρ := abs_nonneg _
    have hρ : ρ < 1 := hKU hx
    obtain ⟨C,hC⟩ := (hK.image continuous_snd).isBounded.exists_norm_le
    have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC _ (mem_image_of_mem _ hx))
    have hs := (summable_geometric_of_lt_one hρ₀ hρ).mul_left C
    have hp : HasProdUniformlyOn (fun (k : ℕ) (p : ℝ × ℂ) => 1 - p.2 * (p.1 : ℂ)^k)
        (fun p : ℝ × ℂ => qPochhammer p.1 p.2) K := by
      simp_rw [sub_eq_add_neg]
      change HasProdUniformlyOn _ (fun p : ℝ × ℂ => ∏' n : ℕ, (1 + -(p.2 * (p.1 : ℂ)^n))) K
      refine hs.hasProdUniformlyOn_nat_one_add hK (.of_forall fun n p hp => ?_)
        (fun n => by fun_prop)
      rw [norm_neg,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul (hC _ (mem_image_of_mem _ hp))
        (pow_le_pow_left₀ (abs_nonneg _) (hR hp) _) (pow_nonneg (abs_nonneg _) _) hC₀
    exact hp.tendstoUniformlyOn_finsetRange
  exact hconv.continuousOn (.of_forall fun n => (hP n).continuousOn)

theorem continuousOn_intervalIntegral_of_compact_parameter {K : Set ℝ}
    (hK : IsCompact K) {G : ℝ × ℝ → ℂ}
    (hG : ContinuousOn G (K ×ˢ Icc (0 : ℝ) 1)) :
    ContinuousOn (fun x => ∫ θ in (0 : ℝ)..1, G (x,θ)) K := by
  intro x hx
  have hIoc : uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact uIoc_subset_uIcc
  obtain ⟨B,hB⟩ := ((hK.prod isCompact_Icc).image_of_continuousOn hG).isBounded.exists_norm_le
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ => B)
    (μ := (volume : Measure ℝ)) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin (a := x) (s := K)] with y hy
    have hycont : ContinuousOn (fun θ : ℝ => G (y,θ)) (uIoc (0 : ℝ) 1) :=
      hG.comp (continuous_const.prodMk continuous_id).continuousOn (fun θ hθ => ⟨hy,hIoc hθ⟩)
    exact hycont.aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [self_mem_nhdsWithin (a := x) (s := K)] with y hy
    exact .of_forall fun θ hθ => hB (G (y,θ))
      (mem_image_of_mem G (show (y,θ) ∈ K ×ˢ Icc (0 : ℝ) 1 from ⟨hy,hIoc hθ⟩))
  · exact .of_forall fun θ hθ =>
      (hG.comp (continuous_id.prodMk continuous_const).continuousOn
        (show MapsTo (fun y : ℝ => (y,θ)) K (K ×ˢ Icc 0 1) from fun y hy => ⟨hy,hIoc hθ⟩)) x hx

set_option maxHeartbeats 700000 in
private theorem continuousOn_awMomentWeight_joint {r : ℝ} (hr : r < 1)
    (a : Fin 4 → ℂ) (ha : ∀ j, ‖a j‖ < 1) {K : Set (ℝ × ℝ)}
    (hK : ∀ p ∈ K, p.1 ∈ Icc (0 : ℝ) r) {Z : ℝ × ℝ → ℂ}
    (hZ : Continuous Z) (hZn : ∀ p, ‖Z p‖ = 1) :
    ContinuousOn (fun p => awMomentWeight (qPochhammer p.1) a (fun _ => 1) (Z p)) K := by
  have hZ₀ (p : ℝ × ℝ) : Z p ≠ 0 := fun h => by
    have he := hZn p
    rw [h,norm_zero] at he
    exact zero_ne_one he
  have hP {f : ℝ × ℝ → ℂ} (hf : Continuous f) :
      ContinuousOn (fun p => qPochhammer p.1 (f p)) K := by
    have hmaps : MapsTo (fun p : ℝ × ℝ => (p.1,f p)) K {p | |p.1| < 1} := by
      intro p hp
      have hpr : p.1 ∈ Icc 0 r := hK p hp
      change |p.1| < 1
      rw [abs_of_nonneg hpr.1]
      exact hpr.2.trans_lt hr
    change ContinuousOn ((fun p : ℝ × ℂ => qPochhammer p.1 p.2) ∘
      (fun p : ℝ × ℝ => (p.1,f p))) K
    exact continuousOn_qPochhammer_joint.comp (continuous_fst.prodMk hf).continuousOn hmaps
  have hden (p : ℝ × ℝ) (hp : p ∈ K) :
      Z p * ∏ j, qPochhammer p.1 (a j * Z p) * qPochhammer p.1 (a j / Z p) ≠ 0 := by
    refine mul_ne_zero (hZ₀ p) (Finset.prod_ne_zero_iff.mpr (fun j _ => mul_ne_zero ?_ ?_))
    · apply qPochhammer_ne_zero_small (hK p hp).1 ((hK p hp).2.trans_lt hr)
      rw [norm_mul,hZn,mul_one]
      exact ha j
    · apply qPochhammer_ne_zero_small (hK p hp).1 ((hK p hp).2.trans_lt hr)
      rw [norm_div,hZn,div_one]
      exact ha j
  have hnum : ContinuousOn (fun p => qPochhammer p.1 ((Z p)^2) *
      qPochhammer p.1 (((Z p)^2)⁻¹)) K :=
    (hP (hZ.pow 2)).mul (hP ((hZ.pow 2).inv₀ (fun p => pow_ne_zero 2 (hZ₀ p))))
  have hdenCont : ContinuousOn (fun p => Z p * ∏ j,
      qPochhammer p.1 (a j * Z p) * qPochhammer p.1 (a j / Z p)) K :=
    hZ.continuousOn.mul (continuousOn_finsetProd _ (fun j _ =>
      (hP (continuous_const.mul hZ)).mul (hP (continuous_const.div hZ hZ₀))))
  simp only [awMomentWeight,one_mul]
  exact hnum.div₀ hdenCont hden

private theorem continuousOn_awUnitParam_weight {r : ℝ} (hr : r < 1)
    (a : Fin 4 → ℂ) (ha : ∀ j, ‖a j‖ < 1) :
    ContinuousOn (fun p : ℝ × ℝ => deriv awUnitParam p.2 *
      awMomentWeight (qPochhammer p.1) a (fun _ => 1) (awUnitParam p.2))
      (Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) 1) := by
  have hfder : Continuous (fun p : ℝ × ℝ => deriv awUnitParam p.2) :=
    ((awUnitParam_contDiff (n := 1)).continuous_deriv le_rfl).comp continuous_snd
  exact hfder.continuousOn.mul (continuousOn_awMomentWeight_joint hr a ha
    (K := Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) 1)
    (fun _ hp => hp.1) ((awUnitParam_contDiff (n := 1)).continuous.comp continuous_snd)
    (fun p => awUnitParam_norm p.2))

theorem continuousOn_awCircleIntegral_q_parameter {r : ℝ} (hr : r < 1)
    (a : Fin 4 → ℂ) (ha : ∀ j, ‖a j‖ < 1) :
    ContinuousOn (fun q => circleIntegral (awMomentWeight (qPochhammer q) a (fun _ => 1)) 0 1)
      (Icc (0 : ℝ) r) := by
  let p₀ : Fin 0 → ℝ := fun j => Fin.elim0 j
  have he (q : ℝ) :
      circleIntegral (awMomentWeight (qPochhammer q) a (fun _ => 1)) 0 1 =
        ∫ θ in (0 : ℝ)..1, deriv awUnitParam θ *
          awMomentWeight (qPochhammer q) a (fun _ => 1) (awUnitParam θ) := by
    rw [← awUnitCircleFamily_sliceIntegral (r := 1) 0 p₀, aw_sliceIntegral_eq_intervalIntegral]
    rfl
  simp_rw [he]
  exact continuousOn_intervalIntegral_of_compact_parameter (G := fun p : ℝ × ℝ =>
    deriv awUnitParam p.2 * awMomentWeight (qPochhammer p.1) a (fun _ => 1) (awUnitParam p.2))
    isCompact_Icc (continuousOn_awUnitParam_weight hr a ha)

end KPZJT
