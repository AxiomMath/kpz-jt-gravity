import KPZJT.Proofs.FiniteWalkDonsker
import KPZJT.Proofs.Brownian

open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace KPZJT

noncomputable def layerSize (b : Profile × Profile) : ℝ := ‖b.1‖ + ‖b.2‖

@[fun_prop] theorem continuous_layerSize : Continuous layerSize := by unfold layerSize; fun_prop

theorem layerSize_nonneg (b : Profile × Profile) : 0 ≤ layerSize b := by unfold layerSize; positivity

theorem integrable_exp_layerSize (L c : ℝ) : Integrable (fun b => Real.exp (c*layerSize b)) (layerLaw L) := by
  change Integrable (fun b : Profile × Profile => Real.exp (c*(‖b.1‖ + ‖b.2‖)))
    ((wienerLaw L 1).prod (wienerLaw L 1))
  simp only [mul_add,Real.exp_add]
  exact (wiener_exp_norm L 1 c).mul_prod (wiener_exp_norm L 1 c)

theorem fairLayerLaw_exp_bound {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 0 ≤ c) :
    (∫ b, Real.exp (c*layerSize b) ∂(fairLayerLaw L N : Measure (Profile × Profile))) ≤
      (Real.exp (c * Real.sqrt L) * (1+2*Real.exp (2*c^2*L)))^2 := by
  have hcont : Continuous (fun b => Real.exp (c*layerSize b)) := by fun_prop
  rw [fairLayerLaw_coe,integral_map Measurable.of_discrete.aemeasurable hcont.aestronglyMeasurable]
  exact fairLayers_exp_norm_le hL hN hc

theorem integrable_fairLayerLaw {L : ℝ} {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Profile × Profile → E} (hf : Continuous f) :
    Integrable f (fairLayerLaw L N : Measure (Profile × Profile)) := by
  rw [fairLayerLaw_coe,integrable_map_measure hf.aestronglyMeasurable Measurable.of_discrete.aemeasurable]
  exact Integrable.of_finite

theorem integral_error_of_cutoff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → ℂ} (hf : Integrable f μ) (hg : Integrable g μ)
    {U : Ω → ℝ} {c C R δ M : ℝ} (hCC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hi : Integrable (fun b => Real.exp ((c+1)*U b)) μ)
    (hM : (∫ b, Real.exp ((c+1)*U b) ∂μ) ≤ M)
    (hbound : ∀ b, ‖f b-g b‖ ≤ C*Real.exp (c*U b))
    (hcut : ∀ b, U b ≤ R → ‖f b-g b‖ ≤ δ) :
    dist (∫ b, f b ∂μ) (∫ b, g b ∂μ) ≤ δ + C*Real.exp (-R)*M := by
  rw [dist_eq_norm,← integral_sub hf hg]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ b, δ + C*Real.exp (-R)*Real.exp ((c+1)*U b) ∂μ := by
      apply integral_mono (hf.sub hg).norm ((integrable_const δ).add (hi.const_mul _))
      intro b
      change ‖f b-g b‖ ≤ δ + C*Real.exp (-R)*Real.exp ((c+1)*U b)
      by_cases h : U b ≤ R
      · exact (hcut b h).trans (le_add_of_nonneg_right (by positivity))
      · refine (hbound b).trans ?_
        rw [mul_assoc,← Real.exp_add]
        refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCC).trans (le_add_of_nonneg_left hδ)
        linarith only [lt_of_not_ge h]
    _ ≤ _ := by
      rw [integral_add (integrable_const δ) (hi.const_mul _),integral_const,probReal_univ,one_smul,integral_const_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hM (by positivity)) _

theorem fairLayers_tendsto_integral_exp_growth {L : ℝ} (hL : 0 < L)
    {f : Profile × Profile → ℂ} (hf : Continuous f) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hfbound : ∀ b, ‖f b‖ ≤ C * Real.exp (c * layerSize b)) :
    Tendsto (fun n : ℕ => ∫ b, f b ∂(fairLayerLaw L (n+1) : Measure (Profile × Profile))) atTop
      (𝓝 (∫ b, f b ∂layerLaw L)) := by
  let q := Real.exp ((c+1) * Real.sqrt L) * (1+2*Real.exp (2*(c+1)^2*L))
  let M := max (q^2) (∫ b, Real.exp ((c+1)*layerSize b) ∂layerLaw L)
  have h₁ : Integrable f (layerLaw L) := ((integrable_exp_layerSize L c).const_mul C).mono'
    hf.aestronglyMeasurable (ae_of_all _ hfbound)
  have h₀ (n : ℕ) : Integrable f (fairLayerLaw L (n+1) : Measure (Profile × Profile)) := integrable_fairLayerLaw hf
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsmall : Tendsto (fun R : ℝ => C * Real.exp (-R) * M) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C).mul_const M
  obtain ⟨R,hR⟩ := (hsmall.eventually_lt_const (show 0 < ε/3 by positivity)).exists
  let ψ (b : Profile × Profile) : ℝ := min 1 (max 0 (R+1-layerSize b))
  let g (b : Profile × Profile) : ℂ := (ψ b:ℂ) * f b
  have hψ : Continuous ψ := by unfold ψ; fun_prop
  have hψb (b : Profile × Profile) : 0 ≤ ψ b ∧ ψ b ≤ 1 :=
    ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  have hg : Continuous g := Complex.continuous_ofReal.comp hψ |>.mul hf
  have hcut (b : Profile × Profile) (hb : layerSize b ≤ R) : ψ b = 1 := by
    unfold ψ
    exact min_eq_left ((show 1 ≤ R+1-layerSize b by linarith).trans (le_max_right _ _))
  have hgbound (b : Profile × Profile) : ‖g b‖ ≤ C * Real.exp (c*(R+1)) := by
    by_cases hb : layerSize b ≤ R+1
    · dsimp only [g]
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hψb b).1]
      exact ((mul_le_of_le_one_left (norm_nonneg _) (hψb b).2).trans (hfbound b)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb hc)) hC)
    · have hψz : ψ b = 0 := by simp [ψ,max_eq_left (sub_nonpos.mpr (le_of_not_ge hb))]
      simpa [g,hψz] using mul_nonneg hC (Real.exp_pos (c*(R+1))).le
  let G : (Profile × Profile) →ᵇ ℂ := BoundedContinuousFunction.mkOfBound ⟨g,hg⟩
    (2*(C*Real.exp (c*(R+1)))) fun x y => by
      rw [dist_eq_norm,two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hgbound x) (hgbound y))
  have hb (b : Profile × Profile) : ‖f b-g b‖ ≤ C * Real.exp (c*layerSize b) := by
    change ‖f b - (ψ b:ℂ)*f b‖ ≤ _
    rw [← one_sub_mul,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (hψb b).2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hψb b).1])).trans (hfbound b)
  have hd (b : Profile × Profile) (h : layerSize b ≤ R) : ‖f b-g b‖ ≤ 0 := by
    simp [g,hcut b h]
  have hm := (fairLayerLaw_tendsto hL).comp (tendsto_add_atTop_nat 1)
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hm G
  filter_upwards [(Metric.tendsto_nhds.mp ht) (ε/3) (by positivity)] with n hn
  let μ := (fairLayerLaw L (n+1) : Measure (Profile × Profile))
  have hMμ : (∫ b, Real.exp ((c+1)*layerSize b) ∂μ) ≤ M :=
    (fairLayerLaw_exp_bound hL (Nat.succ_pos n) (by positivity : 0 ≤ c+1)).trans (le_max_left _ _)
  have hM₁ : (∫ b, Real.exp ((c+1)*layerSize b) ∂layerLaw L) ≤ M := le_max_right _ _
  change dist (∫ b, g b ∂μ) (∫ b, g b ∂layerLaw L) < ε/3 at hn
  have hfirst := integral_error_of_cutoff (h₀ n) (G.integrable (μ := μ)) hC (le_refl 0)
    (integrable_fairLayerLaw ((Real.continuous_exp.comp (continuous_layerSize.const_mul (c+1)))))
    hMμ hb hd
  have hlast := integral_error_of_cutoff h₁ (G.integrable (μ := layerLaw L)) hC (le_refl 0)
    (integrable_exp_layerSize L (c+1)) hM₁ hb hd
  change dist (∫ b, f b ∂μ) (∫ b, g b ∂μ) ≤ _ at hfirst
  change dist (∫ b, f b ∂layerLaw L) (∫ b, g b ∂layerLaw L) ≤ _ at hlast
  change dist (∫ b, f b ∂μ) (∫ b, f b ∂layerLaw L) < ε
  have hh := dist_triangle4 (∫ b, f b ∂μ) (∫ b, g b ∂μ) (∫ b, g b ∂layerLaw L) (∫ b, f b ∂layerLaw L)
  rw [dist_comm (∫ b, g b ∂layerLaw L)] at hh
  linarith only [hh, hfirst,hn,hlast,hR]

theorem fairWords_integral_dist_tendsto_zero {L : ℝ} (hL : 0 < L)
    {ν : ℕ → ℕ} {F G : (n : ℕ) → Configuration (ν n+1) × Configuration (ν n+1) → ℂ} {C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hbound : ∀ᶠ n in atTop, ∀ x, ‖F n x - G n x‖ ≤ C * Real.exp (c*layerSize (walkLayers L x)))
    (hsmall : ∀ R δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ x,
      layerSize (walkLayers L x) ≤ R → ‖F n x-G n x‖ ≤ δ) :
    Tendsto (fun n => dist
      (∫ x, F n x ∂(fairWords (ν n+1)).prod (fairWords (ν n+1)))
      (∫ x, G n x ∂(fairWords (ν n+1)).prod (fairWords (ν n+1)))) atTop (𝓝 0) := by
  let M := (Real.exp ((c+1) * Real.sqrt L) * (1+2*Real.exp (2*(c+1)^2*L)))^2
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht : Tendsto (fun R : ℝ => C * Real.exp (-R) * M) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C).mul_const M
  obtain ⟨R,hR⟩ := (ht.eventually_lt_const (show 0 < ε/2 by positivity)).exists
  filter_upwards [hbound,hsmall R (ε/2) (by positivity)] with n hn hx
  have h := integral_error_of_cutoff (μ := (fairWords (ν n+1)).prod (fairWords (ν n+1)))
    (f := F n) (g := G n) Integrable.of_finite Integrable.of_finite hC (show 0 ≤ ε/2 by positivity)
    Integrable.of_finite (fairLayers_exp_norm_le hL (Nat.succ_pos (ν n)) (by positivity : 0 ≤ c+1)) hn hx
  rw [dist_zero_right,Real.norm_of_nonneg dist_nonneg]
  exact h.trans_lt (by linarith)

end KPZJT
