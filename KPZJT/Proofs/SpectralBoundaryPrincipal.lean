module

public import KPZJT.Proofs.SpectralBoundaryDifferences
public import KPZJT.Proofs.SpectralBoundaryTestRegularity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

public section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace KPZJT

/-- Cellwise principal boundary profile, including the contribution below the moving cutoff. -/
@[expose] noncomputable def principalBoundaryProfile (eps x y : ℝ) (z : ℝ × ℝ) : ℂ :=
  (eps : ℂ) * cellEmbedding eps (fun a => mainEdge eps x y a.1) z

theorem softEdge_floor_real_close {eps : ℝ} (he : 0 < eps) (r : ℝ) :
    r-eps < eps*(⌊r/eps⌋ : ℝ) ∧ eps*(⌊r/eps⌋ : ℝ) ≤ r := by
  have H : eps*(r/eps) = r := by field_simp
  refine ⟨?_, ?_⟩
  · have h := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (r/eps)) he
    rw [mul_add, mul_one, H] at h
    linarith
  · have h := mul_le_mul_of_nonneg_left (Int.floor_le (r/eps)) he.le
    simpa only [H] using h

private theorem softEdge_floor_real_tendsto (r : ℝ) :
    Tendsto (fun eps : ℝ => eps*(⌊r/eps⌋ : ℝ)) (𝓝[>] 0) (𝓝 r) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with eps he hsmall
  have h := softEdge_floor_real_close he r
  change eps < δ at hsmall
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem eventually_cell_index_exists (z : ℝ × ℝ) :
    ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∃ a : ℕ × ℤ, z ∈ softEdgeCell eps a ∧
      (softEdgePoint eps a).1 = eps*(⌊z.1/eps⌋ : ℝ) ∧
      -(Real.log eps⁻¹)/2 ≤ (softEdgePoint eps a).1 := by
  have hlog := Real.tendsto_log_nhdsGT_zero.eventually_lt_atBot (-(2 * |z.1| + 4))
  filter_upwards [eventually_boundaryEdge_window, hlog] with eps he hlog
  obtain ⟨he₀, he₁, _⟩ := he
  let k : ℤ := ⌊z.1/eps⌋
  let n := k+softEdge eps
  have hm : 2*eps⁻¹*Real.log eps⁻¹ < (softEdge eps : ℝ)+1 := Int.lt_floor_add_one _
  have h := mul_lt_mul_of_pos_left hm he₀
  have HH : eps*(2*eps⁻¹*Real.log eps⁻¹) = 2*Real.log eps⁻¹ := by field_simp
  rw [HH, mul_add, mul_one, Real.log_inv] at h
  have HH' := (softEdge_floor_real_close he₀ z.1).1
  change z.1 - eps < eps*(k : ℝ) at HH'
  have hc : 0 ≤ (n : ℝ) := by
    by_contra! hn
    dsimp [n] at hn
    push_cast at hn
    have hnε := mul_neg_of_pos_of_neg he₀ hn
    rw [mul_add] at hnε
    linarith [neg_le_abs z.1, abs_nonneg z.1]
  have hn : 0 ≤ n := by exact_mod_cast hc
  let a : ℕ × ℤ := (n.toNat, ⌊z.2/eps⌋)
  have ha := (mem_softEdgeCell_iff he₀ a z).mpr ⟨(Int.toNat_of_nonneg hn).symm, rfl⟩
  have hf : (softEdgePoint eps a).1 = eps*(k : ℝ) := by
    dsimp only [softEdgePoint, a]
    have hcast : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn
    rw [hcast]
    dsimp [n]
    push_cast
    ring
  refine ⟨a, ha, hf, ?_⟩
  rw [hf, Real.log_inv]
  nlinarith [neg_le_abs z.1]

theorem principalBoundaryProfile_tendsto (x y : ℝ) (z : ℝ × ℝ) :
    Tendsto (fun eps => principalBoundaryProfile eps x y z) (𝓝[>] 0)
      (𝓝 (Real.exp (-x*z.1) : ℂ)) := by
  have hl := (softEdge_floor_real_tendsto z.1).const_mul (-x)
  have hcont : Continuous (fun t : ℝ => (Real.exp t : ℂ)) := by fun_prop
  have ht := hcont.continuousAt.tendsto.comp hl
  rw [Metric.tendsto_nhds] at ht ⊢
  intro δ hδ
  have hb : ∀ᶠ eps : ℝ in 𝓝[>] 0, 96*Real.exp (|x+1| * (|z.1| + 1))*eps < δ/2 := by
    have hc : Continuous (fun eps : ℝ => 96*Real.exp (|x+1| * (|z.1| + 1))*eps) := by fun_prop
    have hT := hc.continuousAt (x := (0 : ℝ)) |>.tendsto
    simp only [mul_zero] at hT
    exact (hT.eventually_lt_const (by positivity : 0 < δ/2)).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_cell_index_exists z, eventually_boundaryEdge_window, hb,
    ht (δ/2) (by positivity)] with eps ha he hb ht
  obtain ⟨a, ha, hφ, hw⟩ := ha
  obtain ⟨he₀, he₁, he⟩ := he
  have hcoord : (softEdgePoint eps (a.1,0)).1 = (softEdgePoint eps a).1 := rfl
  have hEdge := boundaryEdge_local_approximation he₀ he₁ x y a.1 (he _ (hcoord ▸ hw))
  rw [hcoord] at hEdge
  have heq : principalBoundaryProfile eps x y z = boundaryEdge eps x y a.1 := by
    rw [principalBoundaryProfile, cellEmbedding_on_cell he₀ _ ha, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr he₀.ne'), one_mul, mainEdge_eq_boundaryEdge x y a.1 (hcoord ▸ hw)]
  have hφ' : |(softEdgePoint eps a).1| ≤ |z.1| + 1 := by
    rcases ha with ⟨⟨h₁,h₂⟩, _⟩
    have hd : |(softEdgePoint eps a).1-z.1| ≤ eps := abs_le.mpr ⟨by linarith, by linarith⟩
    have H := abs_add_le ((softEdgePoint eps a).1-z.1) z.1
    rw [sub_add_cancel] at H
    linarith
  have hEXP : -(x+1)*(softEdgePoint eps a).1 ≤ |x+1| * (|z.1| + 1) := by
    calc
      _ ≤ |-(x+1)*(softEdgePoint eps a).1| := le_abs_self _
      _ = |x+1| * |(softEdgePoint eps a).1| := by rw [abs_mul, abs_neg]
      _ ≤ _ := mul_le_mul_of_nonneg_left hφ' (abs_nonneg _)
  have h1 : dist (principalBoundaryProfile eps x y z)
      (Real.exp (-x*(softEdgePoint eps a).1) : ℂ) < δ/2 := by
    rw [heq, dist_eq_norm]
    refine (hEdge.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hEXP) (by positivity))).trans_lt ?_
    convert hb using 1
    ring
  refine (dist_triangle _ _ _).trans_lt (by
    rw [hφ] at h1
    exact add_lt_add h1 ht |>.trans_eq (by ring))

theorem eventually_principalBoundaryProfile_le (x y : ℝ) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ∀ z : ℝ × ℝ, ‖principalBoundaryProfile eps x y z‖ ≤ C*Real.exp (D * |z.1|) := by
  obtain ⟨C,D,hC,hD,h⟩ := mainEdge_norm_growth x y
  refine ⟨C*Real.exp D,D,by positivity,hD,?_⟩
  filter_upwards [h, eventually_boundaryEdge_window] with eps h he z
  by_cases hz : z ∈ ⋃ a, softEdgeCell eps a
  · obtain ⟨a,ha⟩ := mem_iUnion.mp hz
    rw [principalBoundaryProfile, cellEmbedding_on_cell he.1 _ ha, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr he.1.ne'), one_mul]
    have hd₁ : |(softEdgePoint eps a).1-z.1| ≤ eps := by
      exact abs_le.mpr ⟨by linarith [ha.1.2], by linarith [ha.1.1]⟩
    have hd₂ := abs_add_le ((softEdgePoint eps a).1-z.1) z.1
    rw [sub_add_cancel] at hd₂
    have hh : |(softEdgePoint eps a).1| ≤ 1+|z.1| := by linarith [he.2.1]
    refine (h a).trans ?_
    rw [mul_assoc, ← Real.exp_add, ← mul_one D, mul_one D]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC
    linarith only [mul_le_mul_of_nonneg_left hh hD]
  · rw [principalBoundaryProfile, cellEmbedding_zero_off_cells he.1 _ hz, mul_zero, norm_zero]
    positivity

theorem principalBoundary_homogeneous_tendsto (x y : ℝ) (f : ℝ × ℝ → ℂ) (hf : f ∈ smoothExpSpace) :
    Tendsto (fun eps => ∫ z, principalBoundaryProfile eps x y z * f z) (𝓝[>] 0)
      (𝓝 (continuumBoundary x f)) := by
  obtain ⟨C,D,hC,hD,h⟩ := eventually_principalBoundaryProfile_le x y
  have hI := ((weighted_mixedDerivative_integrable f hf D 0 0).norm.const_mul C)
  simp only [mixedDerivative, Function.iterate_zero, id_eq, exponentialSpatialWeight, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at hI
  unfold continuumBoundary
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ hI
  · exact ae_of_all _ fun z => (principalBoundaryProfile_tendsto x y z).mul_const (f z)
  · exact Eventually.of_forall fun eps =>
      ((measurable_cellEmbedding eps _).const_mul _).aestronglyMeasurable.mul hf.1.continuous.aestronglyMeasurable
  · filter_upwards [h] with eps h
    exact ae_of_all _ fun z => by
      rw [norm_mul, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      refine (h z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC)
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hD

theorem boundary_integrable_exp_neg_abs : Integrable (fun t : ℝ => Real.exp (-|t|)) volume := by
  have hneg : IntegrableOn (fun t : ℝ => Real.exp (-|t|)) (Iio 0) := by
    refine ((integrableOn_exp_mul_Iic (a := 1) (by norm_num) 0).mono_set Iio_subset_Iic_self).congr_fun
      (fun t ht => ?_) measurableSet_Iio
    simp [abs_of_neg ht]
  have hpos : IntegrableOn (fun t : ℝ => Real.exp (-|t|)) (Ici 0) := by
    refine ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      (integrableOn_exp_neg_Ioi 0)).congr_fun (fun t ht => ?_) measurableSet_Ici
    rw [abs_of_nonneg ht]
  simpa only [Iio_union_Ici, integrableOn_univ] using hneg.union hpos

theorem principalBoundary_pinned_tendsto (x y : ℝ) (f : ℝ × ℝ → ℂ) (hf : f ∈ smoothExpSpace) :
    Tendsto (fun eps => ∫ z : ℝ × ℝ, principalBoundaryProfile eps x y (z.1,0) * f (z.1,eps*z.2)
      ∂(volume.prod (volume.restrict (Ico (0 : ℝ) 1)))) (𝓝[>] 0)
      (𝓝 (continuumPinnedBoundary x f)) := by
  let ν := (volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)
  have hν : ν univ = 1 := by simp [ν, Real.volume_Ico]
  obtain ⟨C,D,hC,hD,hG⟩ := eventually_principalBoundaryProfile_le x y
  obtain ⟨B,hB,hF⟩ := norm_mixedDerivative_weighted_pointwise hf (D+|x|+1) (by positivity) 0 0
  simp only [mixedDerivative, Function.iterate_zero, id_eq] at hF
  let H := fun z : ℝ × ℝ => C*B*Real.exp (-|z.1|)
  have hI : Integrable H (volume.prod ν) := by
    have hnu : Integrable (fun _ : ℝ => (1 : ℝ)) ν := by
      have : IsFiniteMeasure ν := ⟨by rw [hν]; exact ENNReal.one_lt_top⟩
      exact integrable_const _
    simpa only [H, one_mul, mul_one] using
      (((boundary_integrable_exp_neg_abs.const_mul (C*B)).mul_prod hnu))
  let g := fun t => (Real.exp (-x*t) : ℂ)*f (t,0)
  have hCg : Continuous g := by
    exact (show Continuous (fun t : ℝ => (Real.exp (-x*t) : ℂ)) by fun_prop).mul
      (hf.1.continuous.comp (by fun_prop))
  have hg : Integrable g volume := by
    refine (boundary_integrable_exp_neg_abs.const_mul B).mono hCg.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    dsimp only [g]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (by positivity)]
    have ht : -x*t ≤ |x| * |t| := by
      simpa only [abs_mul, abs_neg] using le_abs_self (-x*t)
    have hFt := hF (t,0)
    simp only [abs_zero, add_zero] at hFt
    exact (mul_le_mul_of_nonneg_left hFt (Real.exp_pos _).le).trans
        (show Real.exp (-x*t) * (B*Real.exp (-(D+|x|+1) * |t|)) ≤ B*Real.exp (-|t|) by
          rw [mul_left_comm, ← Real.exp_add]
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hB
          nlinarith [mul_nonneg hD (abs_nonneg t)])
  have hν' : Integrable (fun _ : ℝ => (1 : ℂ)) ν := by
    have : IsFiniteMeasure ν := ⟨by rw [hν]; exact ENNReal.one_lt_top⟩
    exact integrable_const _
  have hLim : (∫ z : ℝ × ℝ, g z.1 ∂(volume.prod ν)) = continuumPinnedBoundary x f := by
    have hInt : Integrable (fun z : ℝ × ℝ => g z.1) (volume.prod ν) := by
      simpa only [mul_one] using hg.mul_prod hν'
    rw [integral_prod _ hInt]
    simp only [integral_const, measureReal_def, hν, ENNReal.toReal_one, one_smul]
    rfl
  rw [← hLim]
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ hI
  · exact ae_of_all _ fun z => (principalBoundaryProfile_tendsto x y (z.1,0)).mul
      (show Tendsto (fun eps : ℝ => f (z.1,eps*z.2)) (𝓝[>] 0) (𝓝 (f (z.1,0))) by
        have hc : Continuous (fun eps : ℝ => f (z.1,eps*z.2)) := hf.1.continuous.comp (by fun_prop)
        simpa using hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds)
  · exact Eventually.of_forall fun eps =>
      (((measurable_cellEmbedding eps _).const_mul _).comp
        (show Measurable (fun z : ℝ × ℝ => (z.1,(0 : ℝ))) by fun_prop)).aestronglyMeasurable.mul
        (hf.1.continuous.comp (by fun_prop)).aestronglyMeasurable
  · filter_upwards [hG] with eps h
    exact ae_of_all _ fun z => by
      rw [norm_mul]
      apply (mul_le_mul (h (z.1,0)) (hF (z.1,eps*z.2)) (norm_nonneg _) (by positivity)).trans
      dsimp only [Prod.fst, Prod.snd, H]
      rw [show C*Real.exp (D * |z.1|)*(B*Real.exp (-(D+|x|+1)*(|z.1| + |eps*z.2|))) =
        C*B*(Real.exp (D * |z.1|)*Real.exp (-(D+|x|+1)*(|z.1| + |eps*z.2|))) by ring,
        ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
      nlinarith [mul_nonneg (abs_nonneg x) (abs_nonneg z.1),
        mul_nonneg (show 0 ≤ D+|x|+1 by positivity) (abs_nonneg (eps*z.2))]

end KPZJT
