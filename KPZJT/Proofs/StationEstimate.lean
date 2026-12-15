import KPZJT.Proofs.StationRemainder
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}

variable {p : Point} {w : Profile}

theorem change_meas (hL : 0 < L) (a b T : ℝ) (p : Point) :
    Measurable (Function.uncurry (changeLog hL a b T p)) :=
  (meas_joint (F := ratio) ratio_meas ((advance_meas hL a b T p).comp measurable_snd)
    measurable_fst).sub (meas_joint (F := ratio) ratio_meas measurable_const measurable_fst)

theorem noise_est (hL : 0 < L) (a b : ℝ) (hr : 1 ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ T ∈ Ioc (0:ℝ) 1, ∀ p, inBox R p → ∀ w, Strict w →
      |noiseRate hL a b p w T -
        (spread hL a b p.2 w T / 2 - spread hL a b p.1 w T / 2)| ≤
        ε*(spread hL a b p.1 w T + spread hL a b p.2 w T) + A*T := by
  obtain ⟨B,hB,hb⟩ := rel_high hL a b hr
  have hc := one_le_pow₀ hr (n := 2)
  have hc' := Real.log_nonneg hc
  obtain ⟨D,hD,hd⟩ := approx_pair hε (add_nonneg hc' hc')
  refine ⟨D*(B+B),by positivity,fun T ht p hp w hw => ?_⟩
  have hj := change_ae hL a b ht.1 hc (box_valid hr hp) hw
  have hi : Integrable (changeLog hL a b T p w) (noiseLaw T) :=
    (integrable_const _).mono' ((meas_joint (change_meas hL a b T p) measurable_const
      measurable_id).aestronglyMeasurable) (hj.mono fun _ h => h.2)
  have he := approx_est hε hD hd hi hj
    (rel_mean hL a b ht.1 _ _) (rel_mean hL a b ht.1 _ _)
    (rel_square hL a b ht.1 _ _) (rel_square hL a b ht.1 _ _)
    (hb T ht.1 ht.2 _ hp.1 w hw) (hb T ht.1 ht.2 _ hp.2 w hw)
  have ht' (x : ℝ) : T * |x| = |T*x| := by rw [abs_mul,abs_of_pos ht.1]
  rw [← mul_le_mul_iff_right₀ ht.1,ht']
  rw [mul_sub,noiseRate,mul_inv_cancel_left₀ ht.1.ne']
  convert he using 2 <;> ring

theorem noise_limit (hL : 0 < L) (a b : ℝ) (hp : inside p) (hw : Strict w) :
    Tendsto (noiseRate hL a b p w) (𝓝[>] 0) (𝓝 (costAt L p.2 w / 2 - costAt L p.1 w / 2)) := by
  obtain ⟨R,hr,hp'⟩ := inside_box hp
  have h1 := spread_limit hL a b hp.1 hw
  have h2 := spread_limit hL a b hp.2 hw
  let e (t : ℝ) := spread hL a b p.2 w t / 2 - spread hL a b p.1 w t / 2
  have ht : Tendsto (fun t => noiseRate hL a b p w t - e t) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    let c := costAt L p.1 w + costAt L p.2 w
    let ε := δ/(|c|+1)
    have hε : 0 < ε := by unfold ε;positivity
    obtain ⟨A,hA,ha⟩ := noise_est hL a b hr hε
    have hl : Tendsto (fun t => ε * (spread hL a b p.1 w t + spread hL a b p.2 w t) + A*t)
        (𝓝[>] 0) (𝓝 (ε*c)) := by
      simpa only [mul_zero,add_zero,id_eq,c] using ((h1.add h2).const_mul ε).add
        ((tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ)) tendsto_id).const_mul A)
    have he : ε*c < δ := by
      have hx : ε*(|c|+1) = δ := div_mul_cancel₀ _ (by positivity)
      exact (mul_lt_mul_of_pos_left (show c < |c|+1 by linarith [le_abs_self c]) hε).trans_eq hx
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one,hl.eventually_lt_const he] with t h hh
    rw [dist_zero_right,Real.norm_eq_abs]
    exact (ha t h p hp'.self_of_nhds w hw).trans_lt hh
  simpa only [e,sub_add_cancel,zero_add] using ht.add ((h2.div_const 2).sub (h1.div_const 2))

theorem noise_bound (hL : 0 < L) (a b : ℝ) (hr : 1 ≤ R) :
    ∃ A : ℝ, 0 < A ∧ ∀ T ∈ Ioc (0:ℝ) 1, ∀ p, inBox R p → ∀ w,
      ‖noiseRate hL a b p (expo w) T‖ ≤ A * Real.exp (4*‖w‖) := by
  obtain ⟨B,hB,hb⟩ := noise_est hL a b hr zero_lt_one
  obtain ⟨A,hA,ha⟩ := spread_bound hL a b hr
  refine ⟨3*A+B,by positivity,fun T ht p hp w => ?_⟩
  have h1 := abs_le.mp (ha T ht p.1 hp.1 w)
  have h2 := abs_le.mp (ha T ht p.2 hp.2 w)
  have h3 := abs_le.mp (hb T ht p hp (expo w) (expo_strict _))
  have h4 := mul_le_mul_of_nonneg_left
    (ht.2.trans (Real.one_le_exp (x := 4*‖w‖) (by positivity))) hB.le
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith

end Station
end KPZJT.Robin
