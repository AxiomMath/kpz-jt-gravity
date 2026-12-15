module

public import KPZJT.Proofs.SpectralLattice
public import KPZJT.Claims.SpectralTransfer
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

public section

open Set Filter MeasureTheory Finset
open scoped ENNReal BigOperators Topology

namespace KPZJT

private noncomputable def decayProfile (z : ℝ × ℝ) : ℂ := Real.exp (-(|z.1|+|z.2|))

private theorem memLp_decayProfile : MemLp decayProfile 2 volume := by
  have h : Integrable (fun t : ℝ => Real.exp (-2 * |t|)) volume := by
    have hneg : IntegrableOn (fun t : ℝ => Real.exp (-2 * |t|)) (Iio 0) := by
      refine ((integrableOn_exp_mul_Iic (a := 2) (by norm_num) 0).mono_set Iio_subset_Iic_self).congr_fun
        (fun t ht => ?_) measurableSet_Iio
      rw [abs_of_neg ht]
      change Real.exp (2*t) = Real.exp (-2 * -t)
      ring
    have hpos : IntegrableOn (fun t : ℝ => Real.exp (-2 * |t|)) (Ici 0) := by
      refine ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
        (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0)).congr_fun (fun t ht => ?_) measurableSet_Ici
      rw [abs_of_nonneg ht]
    simpa only [Iio_union_Ici, integrableOn_univ] using hneg.union hpos
  rw [memLp_two_iff_integrable_sq_norm (by unfold decayProfile; fun_prop)]
  convert h.mul_prod h using 1
  ext z
  rw [decayProfile, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul,
    ← Real.exp_add]
  congr 1
  push_cast
  ring

private theorem softEdgeCell_distance {eps : ℝ} {a : ℕ × ℤ} {z : ℝ × ℝ}
    (hz : z ∈ softEdgeCell eps a) :
    |(softEdgePoint eps a).1 - z.1| ≤ eps ∧ |(softEdgePoint eps a).2 - z.2| ≤ eps := by
  rcases hz with ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
  rw [abs_le, abs_le]
  constructor
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

private theorem eLpNorm_negativeWeight_cellValue_le {eps rho C D : ℝ} (he : 0 < eps) (he₁ : eps ≤ 1)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hρ : D+1 ≤ rho) (G : ℕ × ℤ → ℂ)
    (hG : ∀ a, ‖G a‖ ≤ C * Real.exp (D * |(softEdgePoint eps a).1|)) :
    MemLp (fun z => exponentialSpatialWeight (-rho) z * (eps : ℂ) * cellEmbedding eps G z)
      2 volume ∧
    (eLpNorm (fun z => exponentialSpatialWeight (-rho) z * (eps : ℂ) * cellEmbedding eps G z)
      2 volume).toReal ≤ C * Real.exp D * (eLpNorm decayProfile 2 volume).toReal := by
  let f := fun z => exponentialSpatialWeight (-rho) z * (eps : ℂ) * cellEmbedding eps G z
  let K := C*Real.exp D
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hf : AEStronglyMeasurable f (volume : Measure (ℝ × ℝ)) := by
    have hw : Continuous (exponentialSpatialWeight (-rho)) := by unfold exponentialSpatialWeight; fun_prop
    exact (hw.aestronglyMeasurable.mul aestronglyMeasurable_const).mul
      (measurable_cellEmbedding eps G).aestronglyMeasurable
  have hcmp (z : ℝ × ℝ) : ‖f z‖ ≤ K * ‖decayProfile z‖ := by
    by_cases hw : z ∈ ⋃ a, softEdgeCell eps a
    · obtain ⟨a, ha⟩ := mem_iUnion.mp hw
      have hdist := (softEdgeCell_distance ha).1
      have hn : (eps : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
      dsimp [f, K]
      rw [cellEmbedding_on_cell he G ha, mul_assoc, ← mul_assoc (eps : ℂ),
        mul_inv_cancel₀ hn, one_mul, norm_mul, exponentialSpatialWeight, decayProfile,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      refine (mul_le_mul_of_nonneg_left (hG a) (Real.exp_pos _).le).trans ?_
      rw [mul_left_comm, ← Real.exp_add, mul_assoc C, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
      have hA := abs_add_le ((softEdgePoint eps a).1-z.1) z.1
      rw [sub_add_cancel] at hA
      have hA' : |(softEdgePoint eps a).1| ≤ |z.1|+1 := by linarith
      have hD' := mul_le_mul_of_nonneg_left hA' hD
      have hρ' : (D+1)*(|z.1|+|z.2|) ≤ rho*(|z.1|+|z.2|) :=
        mul_le_mul_of_nonneg_right hρ (by positivity)
      nlinarith [mul_nonneg hD (abs_nonneg z.2)]
    · rw [show f z = 0 by simp [f, cellEmbedding_zero_off_cells he G hw], norm_zero]
      positivity
  have hF := memLp_decayProfile.of_le_mul hf (ae_of_all _ hcmp)
  refine ⟨hF, ?_⟩
  have H := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := K) hf (ae_of_all _ hcmp) 2
  have hh : ENNReal.ofReal K * eLpNorm decayProfile 2 volume ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top memLp_decayProfile.eLpNorm_lt_top.ne
  have HB := (ENNReal.toReal_mono hh) H
  simpa [K, hK] using HB

private theorem cellEmbedding_finsupp_sum {eps : ℝ} (he : 0 < eps)
    (F : (ℕ × ℤ) →₀ ℂ) (z : ℝ × ℝ) :
    cellEmbedding eps F z = ∑ a ∈ F.support,
      (softEdgeCell eps a).indicator (fun _ => (eps : ℂ)⁻¹*F a) z := by
  by_cases hz : z ∈ ⋃ a, softEdgeCell eps a
  · obtain ⟨a, ha⟩ := mem_iUnion.mp hz
    rw [cellEmbedding_on_cell he F ha]
    by_cases hF : a ∈ F.support
    · rw [Finset.sum_eq_single_of_mem a hF (fun b _ hb => ?_), indicator_of_mem ha]
      exact indicator_of_notMem
        ((Set.disjoint_left.mp (pairwise_disjoint_softEdgeCell he hb)) · ha) _
    · rw [Finsupp.notMem_support_iff.mp hF, mul_zero, Finset.sum_eq_zero]
      intro b hb
      exact indicator_of_notMem
        ((Set.disjoint_left.mp (pairwise_disjoint_softEdgeCell he (ne_of_mem_of_not_mem hb hF))) · ha) _
  · rw [cellEmbedding_zero_off_cells he F hz, Finset.sum_eq_zero]
    intro b _
    exact indicator_of_notMem (fun hb => hz (mem_iUnion.mpr ⟨b, hb⟩)) _

theorem memLp_weighted_cellEmbedding {eps : ℝ} (he : 0 < eps) (rho : ℝ)
    (F : (ℕ × ℤ) →₀ ℂ) :
    MemLp (fun z => exponentialSpatialWeight rho z * cellEmbedding eps F z) 2 volume := by
  have hw : Continuous (exponentialSpatialWeight rho) := by unfold exponentialSpatialWeight; fun_prop
  let g := fun a z => (softEdgeCell eps a).indicator
    (fun w => exponentialSpatialWeight rho w * ((eps : ℂ)⁻¹ * F a)) z
  have hG (a : ℕ × ℤ) : MemLp (g a) 2 volume := by
    let R := |(softEdgePoint eps a).1| + |(softEdgePoint eps a).2| + 2*eps
    let B := Real.exp (|rho| * R) * ‖(eps : ℂ)⁻¹ * F a‖
    have hB : 0 ≤ B := by dsimp [B]; positivity
    let c := (softEdgeCell eps a).indicator (fun _ => B)
    have hc : MemLp c 2 volume := by
      refine memLp_indicator_const 2 (measurableSet_softEdgeCell eps a).nullMeasurableSet B (Or.inr ?_)
      rw [volume_softEdgeCell]
      simp
    apply hc.of_le ((hw.mul continuous_const).aestronglyMeasurable.indicator (measurableSet_softEdgeCell eps a))
    apply ae_of_all
    intro z
    by_cases hz : z ∈ softEdgeCell eps a
    · have H := softEdgeCell_distance hz
      have H₁ := abs_add_le (z.1-(softEdgePoint eps a).1) (softEdgePoint eps a).1
      have H₂ := abs_add_le (z.2-(softEdgePoint eps a).2) (softEdgePoint eps a).2
      rw [sub_add_cancel, abs_sub_comm] at H₁ H₂
      have hr : |z.1|+|z.2| ≤ R := by dsimp [R]; linarith [H.1, H.2]
      rw [indicator_of_mem hz]
      change ‖exponentialSpatialWeight rho z * ((eps : ℂ)⁻¹*F a)‖ ≤ ‖c z‖
      dsimp only [c]
      rw [indicator_of_mem hz, Real.norm_of_nonneg hB]
      dsimp only [B]
      rw [exponentialSpatialWeight,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_right (le_abs_self rho) (by positivity)).trans
          (mul_le_mul_of_nonneg_left hr (abs_nonneg _)))
    · simp [c, indicator_of_notMem hz]
  have hEq (z : ℝ × ℝ) : exponentialSpatialWeight rho z * cellEmbedding eps F z =
      ∑ a ∈ F.support, g a z := by
    rw [cellEmbedding_finsupp_sum he F z, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hz : z ∈ softEdgeCell eps a <;> simp [g, hz]
  simp_rw [hEq]
  exact memLp_finsetSum F.support (fun a _ => hG a)

private theorem integral_cellEmbedding_pair {eps : ℝ} (he : 0 < eps)
    (G : ℕ × ℤ → ℂ) (F : (ℕ × ℤ) →₀ ℂ) :
    (∫ z, ((eps : ℂ) * cellEmbedding eps G z) * cellEmbedding eps F z) =
      (eps : ℂ) * ∑ a ∈ F.support, G a * F a := by
  let g := fun a z => (softEdgeCell eps a).indicator
    (fun _ => G a * ((eps : ℂ)⁻¹ * F a)) z
  have hEq (z : ℝ × ℝ) : ((eps : ℂ) * cellEmbedding eps G z) * cellEmbedding eps F z =
      ∑ a ∈ F.support, g a z := by
    rw [cellEmbedding_finsupp_sum he F z, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hz : z ∈ softEdgeCell eps a
    · rw [cellEmbedding_on_cell he G hz, indicator_of_mem hz]
      change ((eps : ℂ) * ((eps : ℂ)⁻¹*G a)) * ((eps : ℂ)⁻¹*F a) =
        (softEdgeCell eps a).indicator (fun _ => G a * ((eps : ℂ)⁻¹*F a)) z
      rw [← mul_assoc (eps : ℂ), mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr he.ne'),
        one_mul, indicator_of_mem hz]
    · simp [g, hz]
  have hg (a : ℕ × ℤ) : Integrable (g a) (volume : Measure (ℝ × ℝ)) := by
    apply IntegrableOn.integrable_indicator _ (measurableSet_softEdgeCell eps a)
    refine integrableOn_const (by rw [volume_softEdgeCell]; simp) (by finiteness)
  simp_rw [hEq]
  rw [integral_finsetSum F.support (fun a _ => hg a), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  dsimp only [g]
  rw [integral_indicator (measurableSet_softEdgeCell eps a), setIntegral_const,
    measureReal_def, volume_softEdgeCell, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal he.le, Complex.real_smul, Complex.ofReal_pow]
  field_simp

/-- A coefficient with exponential growth defines a uniformly bounded pairing
against the weighted embedded lattice vector. -/
theorem norm_latticeBoundaryPair_le :
    ∃ L : ℝ, 0 ≤ L ∧
    ∀ {eps rho C D : ℝ}, 0 < eps → eps ≤ 1 → 0 ≤ C → 0 ≤ D → D+1 ≤ rho →
    ∀ (G : ℕ × ℤ → ℂ) (F : (ℕ × ℤ) →₀ ℂ),
      (∀ a, ‖G a‖ ≤ C * Real.exp (D * |(softEdgePoint eps a).1|)) →
      ‖(eps : ℂ) * ∑ a ∈ F.support, G a * F a‖ ≤
        C * Real.exp D * L *
          (eLpNorm (fun z => exponentialSpatialWeight rho z * cellEmbedding eps F z) 2 volume).toReal := by
  refine ⟨(eLpNorm decayProfile 2 volume).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro eps rho C D he he₁ hC hD hρ G F hG
  obtain ⟨hg, hg'⟩ := eLpNorm_negativeWeight_cellValue_le he he₁ hC hD hρ G hG
  have hf := memLp_weighted_cellEmbedding he rho F
  let f := fun z => exponentialSpatialWeight rho z * cellEmbedding eps F z
  let g := fun z => exponentialSpatialWeight (-rho) z * (eps : ℂ) * cellEmbedding eps G z
  have hEq (z : ℝ × ℝ) :
      ((eps : ℂ) * cellEmbedding eps G z) * cellEmbedding eps F z = g z * f z := by
    dsimp only [f, g, exponentialSpatialWeight]
    have H : ((Real.exp (-rho*(|z.1|+|z.2|)) : ℝ) : ℂ) *
        ((Real.exp (rho*(|z.1|+|z.2|)) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      simp
    linear_combination -(eps : ℂ) * cellEmbedding eps G z * cellEmbedding eps F z * H
  rw [← integral_cellEmbedding_pair he G F]
  simp_rw [hEq]
  change ‖∫ z, g z * f z‖ ≤ _
  have hnm := eNorm_integral_le_lintegral_eNorm (fun z => g z * f z) (μ := volume)
  have hmeas : AEStronglyMeasurable (fun z => g z * f z) (volume : Measure (ℝ × ℝ)) :=
    hg.aestronglyMeasurable.mul hf.aestronglyMeasurable
  rw [← eLpNorm_one_eq_lintegral_eNorm hmeas] at hnm
  have hp : eLpNorm (fun z => g z * f z) 1 volume ≤ eLpNorm g 2 volume * eLpNorm f 2 volume := by
    have : ENNReal.HolderTriple 2 2 1 := ⟨by
      simpa [div_eq_mul_inv] using (ENNReal.add_halves (1 : ℝ≥0∞))⟩
    have h := eLpNorm_le_eLpNorm_mul_eLpNorm (p := 2) (q := 2) (r := 1)
      (fun a b : ℂ => a * b) 1 (by fun_prop) hg.aestronglyMeasurable hf.aestronglyMeasurable
      (ae_of_all _ fun z => by simp)
    simpa using h
  have HH := ENNReal.toReal_mono (ENNReal.mul_ne_top hg.eLpNorm_lt_top.ne hf.eLpNorm_lt_top.ne) (hnm.trans hp)
  rw [ENNReal.toReal_mul, toReal_eNorm] at HH
  exact HH.trans (mul_le_mul_of_nonneg_right hg' ENNReal.toReal_nonneg)

theorem eLpNorm_cellEmbedding_finsupp_exact {eps : ℝ} (he : 0 < eps)
    (F : (ℕ × ℤ) →₀ ℂ) :
    (eLpNorm (cellEmbedding eps F) 2 volume).toReal =
      Real.sqrt (∑ a ∈ F.support, ‖F a‖^2) := by
  have hm := (measurable_cellEmbedding eps F).aestronglyMeasurable (μ := volume)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm]
  norm_num only [ENNReal.toReal_ofNat]
  have h : (fun z => ‖cellEmbedding eps (⇑F) z‖ₑ ^ (2 : ℝ)) =
      (fun z => ENNReal.ofReal (‖cellEmbedding eps (⇑F) z‖ ^ 2)) := by
    funext z
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [h, lintegral_cellEmbedding_sq he, tsum_eq_sum (s := F.support)]
  · rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => sq_nonneg (‖F a‖)),
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sqrt_eq_rpow]
  · intro a ha
    rw [Finsupp.notMem_support_iff.mp ha, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      ENNReal.ofReal_zero]

theorem homogeneousBoundary_eq_finsupp_sum (eps x y : ℝ) (F : (ℕ × ℤ) →₀ ℂ) :
    homogeneousBoundary eps x y F = (eps : ℂ) *
      ∑ a ∈ F.support, (boundaryCoefficient eps x y a.1 / boundaryOmega eps x y) * F a := by
  unfold homogeneousBoundary
  rw [tsum_eq_sum (s := F.support)]
  · rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  · intro a ha
    rw [Finsupp.notMem_support_iff.mp ha, mul_zero]

/-- The square-integrable weighted derivatives in the test space have integrable
representatives at every real exponential weight. -/
theorem weighted_mixedDerivative_integrable (f : ℝ × ℝ → ℂ) (hf : f ∈ smoothExpSpace)
    (rho : ℝ) (a b : ℕ) :
    Integrable (fun z => exponentialSpatialWeight rho z * mixedDerivative a b f z) volume := by
  obtain ⟨m, hm⟩ := exists_nat_ge (rho+1)
  let g := mixedDerivative a b f
  let w := fun z => exponentialSpatialWeight m z * g z
  have hw : MemLp w 2 volume := hf.2 m a b
  have hg : AEStronglyMeasurable g (volume : Measure (ℝ × ℝ)) := by
    have hp : Continuous (exponentialSpatialWeight (-(m : ℝ))) := by
      unfold exponentialSpatialWeight
      fun_prop
    have hMeas := hp.aestronglyMeasurable.mul hw.aestronglyMeasurable
    apply hMeas.congr (ae_of_all _ fun z => ?_)
    change (((Real.exp (-(m : ℝ)*(|z.1|+|z.2|)) : ℝ) : ℂ) *
      (((Real.exp ((m : ℝ)*(|z.1|+|z.2|)) : ℝ) : ℂ) * g z)) = g z
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_mul, neg_add_cancel,
      Real.exp_zero, Complex.ofReal_one, one_mul]
  have hR : Continuous (exponentialSpatialWeight rho) := by unfold exponentialSpatialWeight; fun_prop
  have : ENNReal.HolderTriple 2 2 1 := ⟨by
    simpa [div_eq_mul_inv] using (ENNReal.add_halves (1 : ℝ≥0∞))⟩
  have hL : Integrable (fun z => decayProfile z * w z) volume :=
    memLp_one_iff_integrable.mp (memLp_decayProfile.mul hw)
  apply hL.mono (hR.aestronglyMeasurable.mul hg)
  apply ae_of_all
  intro z
  let t := |z.1|+|z.2|
  have ht : 0 ≤ t := by dsimp [t]; positivity
  change ‖exponentialSpatialWeight rho z * g z‖ ≤ ‖decayProfile z * w z‖
  dsimp only [w]
  rw [norm_mul, norm_mul, exponentialSpatialWeight, decayProfile, norm_mul,
    exponentialSpatialWeight, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
    change rho*t ≤ -t+(m : ℝ)*t
    exact (mul_le_mul_of_nonneg_right (by linarith : rho ≤ (m : ℝ)-1) ht).trans_eq (by ring)))
    (norm_nonneg _)

end KPZJT
