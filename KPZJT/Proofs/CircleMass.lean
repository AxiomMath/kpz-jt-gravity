import KPZJT.Proofs.CircleOrbit
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Real
namespace KPZJT.Geometry.PartitionMass

theorem quotient_mass {σ : ℝ} (hσ : 0 < σ)
    (hInv : ProjectivelyInvariant (unquotientedSchwarzian σ)) :
    circleSchwarzian σ univ = ENNReal.ofReal (circlePartition σ) := by
  letI : SigmaFinite (unquotientedSchwarzian σ) := sigmaFinite_unquotientedSchwarzian σ
  have hD : HaarDisintegrates (unquotientedSchwarzian σ) (circleSchwarzian σ) :=
    haarDisintegrates_haarQuotient _ hInv
  choose G hG he hi using fun a => hD (regulator (epsilon σ a)) (regulator_meas _)
  have ht := regularized_limit hσ
  simp_rw [hi] at ht
  have h1 : (∫⁻ _ : ProjectiveQuotient, (1:ℝ≥0∞) ∂circleSchwarzian σ) = circleSchwarzian σ univ :=
    by rw [lintegral_const,one_mul]
  rw [← h1]
  apply le_antisymm
  · rw [← ht.liminf_eq]
    refine le_trans ?_ (lintegral_liminf_le (u := 𝓝[<] π) hG)
    apply lintegral_mono
    intro q
    induction q using Quot.ind with
    | mk φ =>
      change 1 ≤ liminf (fun a => G a (projectiveOrbit φ)) (𝓝[<] π)
      simp_rw [he]
      exact (orbital_lower φ).trans ((epsilon_limit hσ).liminf_le_liminf_comp (u := orbital φ))
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with a ha
  apply lintegral_mono
  intro q
  induction q using Quot.ind with
  | mk φ =>
    change G a (projectiveOrbit φ) ≤ 1
    rw [he]
    exact orbital_le_one φ (epsilon_pos hσ ha)

end KPZJT.Geometry.PartitionMass

namespace KPZJT
open Geometry

theorem assemblyCircle_of_invariance
    (h : ∀ σ : ℝ, 0 < σ → ProjectivelyInvariant (unquotientedSchwarzian σ)) : AssemblyCircle := by
  intro L v hL hv u w
  have hs : 0 < circleVariance v L := mul_pos hv hL
  exact circleGeometry_of_invariant_mass hL hv u w (h _ hs) (PartitionMass.quotient_mass hs (h _ hs))

end KPZJT
