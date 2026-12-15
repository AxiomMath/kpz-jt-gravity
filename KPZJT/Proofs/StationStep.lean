import KPZJT.Proofs.StationDrift
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}

variable {p : Point} {w : Route} {D : Point → ℝ} {M : ℝ}

theorem value_cont (hL : 0 < L) (a b : ℝ) (hd : Test D) (hC : 1 ≤ C)
    (hp : valid C p) (hm : ∀ p, valid C p → |D p| ≤ M) (R : ℝ) (hT : 0 < T) :
    ContinuousOn (value hL a b D M R p) (Icc 0 T) := by
  let X (t : ℝ) (ω : Ω) := segment T t (orbit hL a b T p ω)
  have hm' (t : ℝ) : Measurable (X t) := segment_cont.measurable.comp
    (measurable_const.prodMk (orbit_meas hL a b T p))
  have hs (ω : Ω) (h : sound C (orbit hL a b T p ω)) (t : ℝ) : sound C (X t ω) :=
    fun r => h (posTime T (t*r))
  have h0 := orbit_sound hL a b hT hC hp
  have hc : Continuous (fun t => ∫ ω, pay D M R (X t ω) ∂noiseLaw T) := by
    apply continuous_of_dominated (bound := fun _ => M+‖M‖)
      (fun t => ((pay_meas hd M R).comp (hm' t)).aestronglyMeasurable)
      (fun t => h0.mono fun ω h => pay_est hm R (hs ω h t)) (integrable_const _)
    filter_upwards [h0] with ω hw
    have hh : Continuous (fun t => X t ω) := segment_cont.comp (continuous_id.prodMk continuous_const)
    exact continuous_iff_continuousAt.mpr fun t =>
      (pay_cont hd M R (hs ω hw t)).comp (f := fun t => X t ω) hh.continuousAt
  exact hc.continuousOn.congr fun _ ht => value_segment hL a b hd M R p hT ht

theorem rate_meas (hL : 0 < L) (a b T : ℝ) (hd : Test D) :
    Measurable (rate hL a b D T) := by
  have hm : Measurable (fun z : Point × Ω => D (advance hL a b T z.1 z.2)) :=
    hd.meas.comp ((atPos_cont 1).measurable.comp (orbit_joint hL a b T))
  exact measurable_const.mul (hm.stronglyMeasurable.integral_prod_right'.measurable.sub hd.meas)

def meanRate (hL : 0 < L) (a b : ℝ) (D : Point → ℝ) (R S : ℝ) (p : Point) (t : ℝ) :=
  ∫ ω, guardPair R (orbit hL a b S p ω) * rate hL a b D t (advance hL a b S p ω) ∂noiseLaw S

theorem meanRate_zero (hL : 0 < L) (a b : ℝ) (hd : Test D) (hh : Flat hL a b D)
    (hC : 1 ≤ C) (hp : valid C p) (hr : 1 ≤ R) (hs : 0 < S) :
    Tendsto (meanRate hL a b D R S p) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B,hB,hb⟩ := hh.bound R hr
  have hm (t : ℝ) : Measurable (fun ω => guardPair R (orbit hL a b S p ω) *
      rate hL a b D t (advance hL a b S p ω)) :=
    ((guardPair_cont R).measurable.comp (orbit_meas hL a b S p)).mul
      ((rate_meas hL a b t hd).comp (advance_meas hL a b S p))
  unfold meanRate
  conv_rhs => rw [show (0:ℝ) = (∫ _ω, (0:ℝ) ∂noiseLaw S) from (integral_zero ..).symm] -- target
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    (Eventually.of_forall fun t => (hm t).aestronglyMeasurable) _ (integrable_const _)
  · filter_upwards [orbit_sound hL a b hs hC hp] with ω hw
    have ht := (hh.limit _ (hw 1).1).const_mul (guardPair R (orbit hL a b S p ω))
    rwa [mul_zero] at ht
  filter_upwards [hb] with t ht
  filter_upwards with ω
  by_cases h : guardPair R (orbit hL a b S p ω) = 0
  · simpa [h] using hB
  rw [norm_mul,Real.norm_of_nonneg (guardPair_mem ..).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (guardPair_mem ..).2).trans
    (ht _ (guardPair_box (by linarith) h 1))

end Station
end KPZJT.Robin
