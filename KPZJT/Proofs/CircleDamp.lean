import KPZJT.Proofs.CircleEndpoint
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Real
namespace KPZJT.Geometry.PartitionMass

variable {σ a r t : ℝ}


theorem pinned_marginal (hσ : 0 < σ) (ha : 0 < a) (b : ℝ) :
    gaussianPDFReal 0 σ.toNNReal b * pinned σ a b = marginal σ a b := by
  have hg : Continuous (gaussianPDFReal 0 σ.toNNReal) := by unfold gaussianPDFReal;fun_prop
  have hp := pinned_cont hσ a
  have hm := marginal_cont σ a
  have he := (endpoint_pinned hσ a).symm.trans (selected_endpoint hσ ha)
  rw [gaussianReal_of_var_ne_zero _ (Real.toNNReal_pos.mpr hσ).ne',
    ← withDensity_mul _ (measurable_gaussianPDF ..) hp.measurable.ennreal_ofReal] at he
  have hc := (measurable_gaussianPDF 0 σ.toNNReal).mul hp.measurable.ennreal_ofReal
  have he' := (withDensity_eq_iff_of_sigmaFinite hc.aemeasurable
    hm.measurable.ennreal_ofReal.aemeasurable).mp he
  refine congrFun (Measure.eq_of_ae_eq (μ := volume) ?_ (hg.mul hp) hm) b
  filter_upwards [he'] with y hy
  have hn : 0 ≤ pinned σ a y := integral_nonneg fun _ => (Real.exp_pos _).le
  simpa only [gaussianPDF,Pi.mul_apply,ENNReal.toReal_mul,ENNReal.toReal_ofReal hn,
    ENNReal.toReal_ofReal (gaussianPDFReal_nonneg ..),ENNReal.toReal_ofReal (marginal_pos hσ ha _).le]
    using congrArg ENNReal.toReal hy

theorem damp_transform (hσ : 0 < σ) (ha : 0 < a) :
    (∫ η, Real.exp (-(a^2)*energy σ η) ∂bridgeLaw 1 σ 0) =
      a / Real.sinh a * Real.exp (-2*a^2/σ) := by
  have hp : pinned σ a 0 = ∫ η, Real.exp (-(a^2)*energy σ η) ∂bridgeLaw 1 σ 0 := by
    have he := integral_map (μ := bridgeLaw 1 σ 0) (bridgeChart_continuous 0).aemeasurable
      (damp_cont σ a).aestronglyMeasurable
    rw [bridgeLaw_map_chart] at he
    exact he.symm
  have hh := pinned_marginal hσ ha 0
  have hg : gaussianPDFReal 0 σ.toNNReal 0 = (Real.sqrt (2*π*σ))⁻¹ := by
    simp [gaussianPDFReal,Real.coe_toNNReal σ hσ.le]
  have hx : factor a 0 = Real.cosh a := by simp [factor]
  have hy : Real.sqrt (2*π*lengthTau 1 σ) = Real.sqrt (2*π*σ)/2 := by
    rw [lengthTau,mul_one,← mul_div_assoc,Real.sqrt_div (by positivity)]
    norm_num
  have hz : -(a^2)/(2*lengthTau 1 σ) = -2*a^2/σ := by unfold lengthTau;ring
  rw [hg,marginal,hx,Real.arcosh_cosh ha.le,hy,hz,inv_mul_eq_div,
    div_eq_iff (by positivity)] at hh
  rw [← hp,hh]
  have hs := sinh_pos ha
  field_simp

end KPZJT.Geometry.PartitionMass
