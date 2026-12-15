module

public import KPZJT.Proofs.SpectralBoundarySummation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

public section

open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators

namespace KPZJT

private theorem integral_cellValue_times_test {eps : ℝ} (he : 0 < eps) (G : ℕ × ℤ → ℂ)
    (f : ℝ × ℝ → ℂ) (hI : Integrable (fun z => (eps : ℂ)*cellEmbedding eps G z*f z) volume) :
    (∫ z, (eps : ℂ)*cellEmbedding eps G z*f z) =
      (eps : ℂ)*∑' a, G a * testCellProjection eps f a := by
  let U := ⋃ a, softEdgeCell eps a
  have hU : MeasurableSet U := MeasurableSet.iUnion (measurableSet_softEdgeCell eps)
  let g := fun z => (eps : ℂ)*cellEmbedding eps G z*f z
  have ho : (∫ z in Uᶜ, g z) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero (fun z hz => ?_)
    dsimp [g]
    rw [cellEmbedding_zero_off_cells he _ hz, mul_zero, zero_mul]
  change (∫ z, g z) = _
  rw [← integral_add_compl hU hI, ho, add_zero, integral_iUnion (measurableSet_softEdgeCell eps)
    (pairwise_disjoint_softEdgeCell he) hI.integrableOn, ← tsum_mul_left]
  apply tsum_congr
  intro a
  have H : EqOn g (fun z => G a * f z) (softEdgeCell eps a) := by
    intro z hz
    dsimp [g]
    rw [cellEmbedding_on_cell he G hz, ← mul_assoc, mul_inv_cancel₀
      (Complex.ofReal_ne_zero.mpr he.ne'), one_mul]
  rw [setIntegral_congr_fun (measurableSet_softEdgeCell eps a) H, integral_const_mul, testCellProjection]
  field_simp [Complex.ofReal_ne_zero.mpr he.ne']

private noncomputable def pinnedMask (j : ℤ) : ℂ := if j = 0 then 1 else 0

private theorem norm_pinnedMask_le (j : ℤ) : ‖pinnedMask j‖ ≤ 1 := by
  by_cases h : j = 0 <;> simp [pinnedMask, h]

private theorem pinnedMask_array_sum (F : ℕ × ℤ → ℂ) :
    (∑' a : ℕ × ℤ, pinnedMask a.2 * F a) = ∑' n : ℕ, F (n,0) := by
  let i := fun n : ℕ => (n, (0 : ℤ))
  have hi : Function.Injective i := fun _ _ h => congrArg Prod.fst h
  have H : Function.support (fun a : ℕ × ℤ => pinnedMask a.2 * F a) ⊆ range i := by
    intro a ha
    by_cases h : a.2 = 0
    · exact ⟨a.1, Prod.ext rfl h.symm⟩
    · exact False.elim (ha (by simp [pinnedMask, h]))
  rw [← hi.tsum_eq H]
  simp [pinnedMask, i]

private theorem pinnedBoundary_rescaled_homogeneous (eps x y : ℝ) (he : 0 < eps) (F : ℕ × ℤ → ℂ) :
    pinnedBoundary eps x y F =
      (eps : ℂ)⁻¹ * homogeneousBoundary eps x y (fun a => pinnedMask a.2 * F a) := by
  unfold pinnedBoundary homogeneousBoundary
  simp_rw [mul_left_comm (boundaryCoefficient eps x y _), pinnedMask_array_sum]
  field_simp [Complex.ofReal_ne_zero.mpr he.ne']

private theorem principalBoundaryProfile_depends_fst (eps x y u v : ℝ) :
    principalBoundaryProfile eps x y (u,v) = principalBoundaryProfile eps x y (u,0) := by
  simp [principalBoundaryProfile, cellEmbedding]

private theorem pinnedMain_profile_eq {eps : ℝ} (he : 0 < eps) (x y : ℝ) (z : ℝ × ℝ) :
    (eps : ℂ)*cellEmbedding eps (fun a => mainEdge eps x y a.1*pinnedMask a.2) z =
      (Set.univ ×ˢ Ico (0 : ℝ) eps).indicator (principalBoundaryProfile eps x y) z := by
  have hf : ⌊z.2/eps⌋ = (0 : ℤ) ↔ z.2 ∈ Ico (0 : ℝ) eps := by
    rw [Int.floor_eq_iff, Int.cast_zero, zero_add, Set.mem_Ico, le_div_iff₀ he, div_lt_iff₀ he,
      zero_mul, one_mul]
  by_cases h : z.2 ∈ Ico (0 : ℝ) eps
  · have hp : z ∈ (Set.univ : Set ℝ) ×ˢ Ico 0 eps := ⟨mem_univ _, h⟩
    rw [indicator_of_mem hp]
    simp [principalBoundaryProfile, cellEmbedding, pinnedMask, hf.mpr h]
  · have hp : z ∉ (Set.univ : Set ℝ) ×ˢ Ico 0 eps := fun hz => h hz.2
    rw [indicator_of_notMem hp]
    have h' : ⌊z.2/eps⌋ ≠ (0 : ℤ) := fun hc => h (hf.mp hc)
    simp only [cellEmbedding, pinnedMask, ite_eq_right h', mul_zero, ite_self]

private theorem eventually_principalBoundary_integrable (x y : ℝ) (f : ℝ × ℝ → ℂ) (hf : f ∈ smoothExpSpace) :
    ∀ᶠ eps in 𝓝[>] (0 : ℝ), Integrable (fun z => principalBoundaryProfile eps x y z*f z) volume := by
  obtain ⟨C,D,hC,hD,hG⟩ := eventually_principalBoundaryProfile_le x y
  have hI := ((weighted_mixedDerivative_integrable f hf D 0 0).norm.const_mul C)
  simp only [mixedDerivative, Function.iterate_zero, id_eq, exponentialSpatialWeight, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at hI
  filter_upwards [hG] with eps h
  refine hI.mono (((measurable_cellEmbedding eps _).const_mul _).aestronglyMeasurable.mul
    hf.1.continuous.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
  rw [norm_mul, Real.norm_of_nonneg (by positivity), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((h z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hD)) hC))
    (norm_nonneg _)

private theorem eventually_mainBoundaryTsum_eq_integral (x y : ℝ) (f : ℝ × ℝ → ℂ) (hf : f ∈ smoothExpSpace) :
    ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      mainBoundaryTsum eps x y (testCellProjection eps f) =
        ∫ z, principalBoundaryProfile eps x y z * f z := by
  filter_upwards [eventually_principalBoundary_integrable x y f hf,
    self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with eps hI he
  exact (integral_cellValue_times_test he (fun a => mainEdge eps x y a.1) f hI).symm

private theorem eventually_pinnedMain_eq_integral (x y : ℝ) (f : ℝ × ℝ → ℂ)
    (hf : f ∈ smoothExpSpace) :
    ∀ᶠ eps : ℝ in 𝓝[>] (0 : ℝ),
      (eps : ℂ)⁻¹ * mainBoundaryTsum eps x y (fun a => pinnedMask a.2 * testCellProjection eps f a) =
        (∫ z : ℝ × ℝ, principalBoundaryProfile eps x y (z.1,0)*f (z.1,eps*z.2)
          ∂(volume.prod (volume.restrict (Ico (0 : ℝ) 1)))) := by
  obtain ⟨C,D,hC,hD,hB⟩ := eventually_principalBoundaryProfile_le x y
  obtain ⟨A,hA,hF⟩ := norm_mixedDerivative_weighted_pointwise hf (D+1) (by positivity) 0 0
  simp only [mixedDerivative, Function.iterate_zero, id_eq] at hF
  filter_upwards [eventually_principalBoundary_integrable x y f hf, hB,
    self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with eps hI hB he
  change 0 < eps at he
  let s : Set (ℝ × ℝ) := Set.univ ×ˢ Ico (0 : ℝ) eps
  let G := fun a : ℕ × ℤ => mainEdge eps x y a.1*pinnedMask a.2
  let P := principalBoundaryProfile eps x y
  have hMeas : Measurable P := (measurable_cellEmbedding eps _).const_mul _
  have hGI : Integrable (fun z => (eps : ℂ)*cellEmbedding eps G z*f z) volume := by
    have hE (z : ℝ × ℝ) : (eps : ℂ)*cellEmbedding eps G z*f z = s.indicator (fun z => P z*f z) z := by
      have h := pinnedMain_profile_eq he x y z
      change (eps : ℂ)*cellEmbedding eps G z = s.indicator P z at h
      rw [h]
      by_cases hz : z ∈ s <;> simp [hz]
    simp_rw [hE]
    exact hI.indicator ((MeasurableSet.univ).prod measurableSet_Ico)
  have hSum := integral_cellValue_times_test he G f hGI
  have heqSum : mainBoundaryTsum eps x y (fun a => pinnedMask a.2*testCellProjection eps f a) =
      ∫ z in s, P z*f z := by
    unfold mainBoundaryTsum
    have hcong : (∑' a : ℕ × ℤ, mainEdge eps x y a.1 * (pinnedMask a.2 * testCellProjection eps f a)) =
        ∑' a, G a*testCellProjection eps f a := by
      apply tsum_congr
      intro a
      exact (mul_assoc _ _ _).symm
    rw [hcong, ← hSum]
    have hE (z : ℝ × ℝ) : (eps : ℂ)*cellEmbedding eps G z*f z = s.indicator (fun z => P z*f z) z := by
      have h := pinnedMain_profile_eq he x y z
      change (eps : ℂ)*cellEmbedding eps G z = s.indicator P z at h
      rw [h]
      by_cases hz : z ∈ s <;> simp [hz]
    simp only [hE]
    exact integral_indicator (MeasurableSet.univ.prod measurableSet_Ico : MeasurableSet s)
  rw [heqSum]
  have hPB (r t : ℝ) : P (r,t) = P (r,0) := principalBoundaryProfile_depends_fst eps x y r t
  let ν := (volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)
  have hν : ν univ = 1 := by simp [ν, Real.volume_Ico]
  let Q := fun z : ℝ × ℝ => P (z.1,0)*f (z.1,eps*z.2)
  have hQ : Integrable Q (volume.prod ν) := by
    have hi : Integrable (fun z : ℝ × ℝ => C*A*Real.exp (-|z.1|)) (volume.prod ν) := by
      have : IsFiniteMeasure ν := ⟨by rw [hν]; exact ENNReal.one_lt_top⟩
      simpa only [one_mul, mul_one] using
        ((boundary_integrable_exp_neg_abs.const_mul (C*A)).mul_prod (integrable_const (1 : ℝ)))
    have hm : AEStronglyMeasurable Q (volume.prod ν) :=
      ((hMeas.comp (by fun_prop)).mul (hf.1.continuous.comp (by fun_prop)).measurable).aestronglyMeasurable
    refine hi.mono hm (ae_of_all _ fun z => ?_)
    dsimp [Q]
    rw [norm_mul, abs_of_nonneg (by positivity : 0 ≤ C*A*Real.exp (-|z.1|))]
    refine (mul_le_mul (hB (z.1,0)) (hF (z.1,eps*z.2)) (norm_nonneg _) (by positivity)).trans ?_
    rw [show C*Real.exp (D * |z.1|)*(A*Real.exp (-(D+1)*(|z.1|+|eps*z.2|))) =
      C*A*(Real.exp (D * |z.1|)*Real.exp (-(D+1)*(|z.1|+|eps*z.2|))) by ring, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
    nlinarith [mul_nonneg (show 0 ≤ D+1 by positivity) (abs_nonneg (eps*z.2))]
  have hmeasure : volume.prod (volume.restrict (Ico (0 : ℝ) eps)) =
      (volume : Measure (ℝ × ℝ)).restrict s := by
    change _ = (volume.prod volume).restrict (Set.univ ×ˢ Ico (0 : ℝ) eps)
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hJ : Integrable (fun z : ℝ × ℝ => P z * f z) (volume.prod (volume.restrict (Ico (0 : ℝ) eps))) := by
    rw [hmeasure]
    exact hI.integrableOn
  change (eps : ℂ)⁻¹ * (∫ z, P z * f z ∂volume.restrict s) =
    ∫ z, Q z ∂(volume.prod ν)
  rw [← hmeasure, integral_prod _ hJ, integral_prod _ hQ]
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro φ
  let p := fun u => P (φ,0)*f (φ,u)
  have hrescale := intervalIntegral.integral_comp_mul_left p (a := 0) (b := 1) he.ne'
  rw [mul_zero, mul_one, intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_of_le he.le, ← integral_Ico_eq_integral_Ioc,
    ← integral_Ico_eq_integral_Ioc, Complex.real_smul, Complex.ofReal_inv] at hrescale
  simpa [hPB, Q, ν, p] using hrescale.symm

theorem homogeneousBoundary_test_tendsto (x y : ℝ) (f : ℝ × ℝ → ℂ) (hf : f ∈ smoothExpSpace) :
    Tendsto (fun eps => homogeneousBoundary eps x y (testCellProjection eps f)) (𝓝[>] 0)
      (𝓝 (continuumBoundary x f)) := by
  obtain ⟨E,hE,herr⟩ := eventually_homogeneousBoundary_sub_main_le x y f hf
    (fun _ => 1) (by simp)
  have hnorm : Tendsto (fun eps => ‖homogeneousBoundary eps x y (testCellProjection eps f) -
      mainBoundaryTsum eps x y (testCellProjection eps f)‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero' (g := fun eps : ℝ => E*eps^2)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · simpa only [one_mul] using herr
    · have hC : Continuous (fun eps : ℝ => E*eps^2) := by fun_prop
      simpa using hC.continuousAt (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds
  have hD : Tendsto (fun eps => homogeneousBoundary eps x y (testCellProjection eps f) -
      mainBoundaryTsum eps x y (testCellProjection eps f)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hP := (principalBoundary_homogeneous_tendsto x y f hf).congr'
    ((eventually_mainBoundaryTsum_eq_integral x y f hf).mono fun eps h => h.symm)
  simpa only [sub_add_cancel, zero_add] using hD.add hP

theorem pinnedBoundary_test_tendsto (x y : ℝ) (f : ℝ × ℝ → ℂ) (hf : f ∈ smoothExpSpace) :
    Tendsto (fun eps => pinnedBoundary eps x y (testCellProjection eps f)) (𝓝[>] 0)
      (𝓝 (continuumPinnedBoundary x f)) := by
  obtain ⟨E,hE,herr⟩ := eventually_homogeneousBoundary_sub_main_le x y f hf pinnedMask norm_pinnedMask_le
  let H := fun eps : ℝ => (eps : ℂ)⁻¹ *
    mainBoundaryTsum eps x y (fun a => pinnedMask a.2 * testCellProjection eps f a)
  have hnorm : Tendsto (fun eps => ‖pinnedBoundary eps x y (testCellProjection eps f)-H eps‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero' (g := fun eps : ℝ => E*eps)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [herr, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with eps h he
      change 0 < eps at he
      dsimp only [H]
      rw [pinnedBoundary_rescaled_homogeneous eps x y he, ← mul_sub,
        norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg he.le]
      exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr he.le)).trans_eq (by field_simp)
    · have hC : Continuous (fun eps : ℝ => E*eps) := by fun_prop
      simpa using hC.continuousAt (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds
  have hD : Tendsto (fun eps => pinnedBoundary eps x y (testCellProjection eps f)-H eps)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hP := (principalBoundary_pinned_tendsto x y f hf).congr'
    ((eventually_pinnedMain_eq_integral x y f hf).mono fun eps h => h.symm)
  simpa only [H, sub_add_cancel, zero_add] using hD.add hP

theorem transferBoundaryClaim (x y : ℝ) : TransferBoundaryClaim x y := by
  refine ⟨homogeneousBoundary_test_tendsto x y, pinnedBoundary_test_tendsto x y, ?_,
    boundaryZeta_rate x y, uniformBoundaryBound_of_order x y, uniformBoundaryBound_zero_iff x y,
    spectralBoundaryWave_tendstoUniformlyOn x y⟩
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with eps he n
  exact boundaryCoefficient_two_edges he x y n

end KPZJT
