import KPZJT.Proofs.CirclePositive
import KPZJT.Proofs.GeometryCircleAssembly
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Real
namespace KPZJT.Geometry.PartitionMass

variable {σ a r t : ℝ}


theorem energy_exp (hσ : 0 < σ) (ht : t < 0) :
    t ∈ interior (integrableExpSet (energy σ) (bridgeLaw 1 σ 0)) := by
  refine mem_interior_iff_mem_nhds.mpr (mem_of_superset (gt_mem_nhds ht) ?_)
  intro v hv
  have hm := (continuous_const (y := v) |>.mul (energy_cont σ)).rexp.aestronglyMeasurable (μ := bridgeLaw 1 σ 0)
  refine Integrable.of_bound hm 1 (ae_of_all _ fun η => ?_)
  change ‖Real.exp (v*energy σ η)‖ ≤ 1
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hv) (energy_nonneg hσ _)

theorem energy_mgf (hσ : 0 < σ) (ht : t < 0) :
    generating σ t = (mgf (energy σ) (bridgeLaw 1 σ 0) t : ℂ) := by
  obtain ⟨b,hb,rfl⟩ : ∃ b : ℝ, 0 < b ∧ t = -(b^2) :=
    ⟨Real.sqrt (-t),Real.sqrt_pos.mpr (by linarith),by rw [Real.sq_sqrt (by linarith),neg_neg]⟩
  rw [Complex.ofReal_neg,Complex.ofReal_pow,generating_neg _ hb,mgf,damp_transform hσ hb]

theorem enhance_transform (hσ : 0 < σ) (ha : a ∈ Ioo (0:ℝ) π) :
    (∫ η, Real.exp (a^2*energy σ η) ∂bridgeLaw 1 σ 0) =
      a / Real.sin a * Real.exp (2*a^2/σ) := by
  let c := (a^2-π^2)/4
  have ha' := pow_lt_pow_left₀ ha.2 ha.1.le (by decide : 2 ≠ 0)
  have hc : c < 0 := by unfold c;linarith
  have h0 : dist (c:ℂ) 0 = -c := by rw [dist_zero_right,Complex.norm_real,Real.norm_eq_abs,
    abs_of_neg hc]
  have hs : Metric.ball (c:ℂ) (π^2+c) ⊆ Metric.ball (0:ℂ) (π^2) :=
    Metric.ball_subset_ball' (by rw [h0];linarith)
  have hd := (generating_diff σ).mono hs
  have hg := mgf_germ (energy_exp hσ hc)
    (hd.analyticAt (Metric.ball_mem_nhds _ (by unfold c;nlinarith [sq_nonneg a])))
    ((gt_mem_nhds hc : ∀ᶠ t in 𝓝 c, t < 0).mono fun _ ht => energy_mgf hσ ht)
  refine positive_taylor (energy_exp hσ hc) (energy_nonneg hσ) (hc.le.trans (sq_nonneg a)) hg hd ?_ ?_
  · rw [Metric.mem_ball,dist_eq_norm_sub,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by nlinarith : 0 ≤ a^2-c)]
    unfold c
    linarith
  rw [Complex.ofReal_pow,generating_pos _ ha.1]

theorem enhance_lintegral (hσ : 0 < σ) (ha : a ∈ Ioo (0:ℝ) π) :
    (∫⁻ η, ENNReal.ofReal (Real.exp (a^2*energy σ η)) ∂bridgeLaw 1 σ 0) =
      ENNReal.ofReal (a / Real.sin a * Real.exp (2*a^2/σ)) := by
  have he := enhance_transform hσ ha
  have hp := Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2
  have ha' := ha.1
  rw [← he,ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  by_contra h
  rw [integral_undef h] at he
  exact (show 0 < a / Real.sin a * Real.exp (2*a^2/σ) by positivity).ne he

end KPZJT.Geometry.PartitionMass
