import KPZJT.Proofs.StationCancellation
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}

variable {f g : Profile}

def response (hL : 0 < L) (u v : ℝ) := ((nice_base hL u v).weighted 1 0).chart L

theorem response_pair (hL : 0 < L) (u v : ℝ) (hf : Strict f) (g : Profile) :
    overlapSpace (response hL u v f) g =
      ∫ z, mass g z.1 / mass f z.1 ∂tiltedLayerLaw L u v := by
  rw [response,Nice.chart_pair _ hf,tilt_integral hL]
  apply integral_congr_ae
  filter_upwards with z
  rw [mass,overlapSpace,← integral_div,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [charge,base,one_mul,zero_mul,add_zero,expo_apply]
  ring

theorem tangent (hL : 0 < L) (u v : ℝ) (hf : Strict f) (hg : Strict g) :
    averaging (tiltedLayerLaw L u v) (g,f) ≤ overlapSpace (response hL u v f) (g-f) := by
  have := tiltedLayerLaw_probability hL u v
  obtain ⟨R,hr,hf'⟩ := ((eventually_ge_atTop (1:ℝ)).and (strict_fence hf)).exists
  have hi : Integrable (fun z : Point => mass (g-f) z.1 / mass f z.1) (tiltedLayerLaw L u v) := by
    have hc (w : Profile) : Continuous (fun z : Point => mass w z.1) := mass_cont continuous_const continuous_fst
    exact (integrable_const _).mono' (((hc (g-f)).measurable.div (hc f).measurable).aestronglyMeasurable)
      (ae_of_all _ fun z => overlap_relative (zero_lt_one.trans_le hr) hf'.self_of_nhds (expo_strict _) _)
  rw [response_pair hL u v hf]
  apply integral_mono (ratio_int (p := (g,f)) ⟨hg,hf⟩) hi
  intro z
  have h1 := mass_pos hf z.1
  have h2 := mass_pos hg z.1
  change Real.log (mass g z.1) - Real.log (mass f z.1) ≤ mass (g-f) z.1 / mass f z.1
  rw [← Real.log_div h2.ne' h1.ne',show mass (g-f) z.1 = mass g z.1 - mass f z.1 from overlap_sub ..,
    sub_div,div_self h1.ne']
  exact Real.log_le_sub_one_of_pos (div_pos h2 h1)

theorem response_gen (hL : 0 < L) (u v : ℝ) (hf : Strict f) :
    Gen L (u-1/2) (v-1/2) (response hL u v f) ((nice_thermal hL u v).chart L f) := by
  have h1 := (base_jet hL u v).diff hL (nice_base hL u v) (nice_first hL u v) hf
  have h2 := (first_jet hL u v).diff hL (nice_first hL u v) (nice_second hL u v) hf
  refine ⟨_,h1,?_,?_,?_⟩
  · have he : (2*L^2) • (nice_thermal hL u v).chart L f =
        ((nice_second hL u v).weighted 1 0).chart L f := by
      ext x
      rw [ContinuousMap.smul_apply,smul_eq_mul,Nice.apply_chart _ hf,Nice.apply_chart _ hf]
      simp only [thermal,integral_const_mul,mul_inv_cancel_left₀ (by positivity : 2*L^2 ≠ 0)]
    rw [he]
    exact h2
  · rw [response,Nice.apply_chart _ hf,Nice.apply_chart _ hf,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    simp only [firstField,bias,tail_zero strict_one,tail_zero hf]
    ring
  rw [response,Nice.apply_chart _ hf,Nice.apply_chart _ hf,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [firstField,bias,tail_one]
  ring

theorem gradient (hL : 0 < L) (u v : ℝ) :
    Gradient L (u-1/2) (v-1/2) (tiltedLayerLaw L u v) (response hL u v)
      ((nice_thermal hL u v).chart L) (constantDrift L u v) where
  generator _ := response_gen hL u v
  tangent _ _ := tangent hL u v
  cont _ hf := (nice_thermal hL u v).chart_cont hf L
  bound _ hr := (nice_thermal hL u v).chart_bound hr L
  drift _ := drift_eq hL u v

theorem stationary_drift : DriftIdentity := by
  intro L hL u v
  have := tiltedLayerLaw_probability hL u v
  rw [show functional (anchoredLaw L u v) = averaging (tiltedLayerLaw L u v) from
    funext (average_formula L u v)]
  exact (gradient hL u v).flat hL (stochastic hL _ _ (tilt_moment hL u v))

end Station
end KPZJT.Robin

namespace KPZJT

theorem stationarityClaim : StationarityClaim :=
  Robin.Station.stationarity_of_drift Robin.Station.stationary_drift

end KPZJT
