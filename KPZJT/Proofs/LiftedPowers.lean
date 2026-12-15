import KPZJT.Proofs.MeshPowers
noncomputable section
open MeasureTheory Set Filter TauCeti.Semigroups
open scoped Topology NNReal ENNReal
namespace KPZJT.Mesh
open FK

def power (e k t : ℝ) : H →L[ℂ] H := step e k ^ count e t

theorem power_norm {e t T : ℝ} (k : ℝ) (he : 0 < e) (ht : t ∈ Icc 0 T) :
    ‖power e k t‖ ≤ growth k T := by
  apply ContinuousLinearMap.opNorm_le_bound _ (growth_pos ..).le
  intro x
  exact (power_bound ..).trans (mul_le_mul_of_nonneg_right
    (growth_mono k ((rounded_bounds he ht.1).1.trans ht.2)) (norm_nonneg _))

section Limits
variable {k a T s : ℝ} {ι : Type*} {l : Filter ι} {ε t : ι → ℝ}
    (he : Tendsto ε l (𝓝[>] 0)) (ht : Tendsto t l (𝓝 s))
    (hT : 0 ≤ T) (hI : ∀ᶠ i in l, t i ∈ Icc 0 T)

include he hT hI in
theorem telescope_limit (ha : 2*k^2 < a) (x : (plane.semigroup k).domain) :
    Tendsto (fun i => power (ε i) k (t i) (continuumR ha x) -
      curve (ε i) k a x (rounded (ε i) (t i))) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  let δ := (η/2)/(growth k T * (1+T))
  have hg := growth_pos k T
  have hδ : 0 < δ := by unfold δ; positivity
  have hbd : growth k T * (δ + T * δ) = η/2 := by
    rw [← one_add_mul,← mul_assoc]
    exact mul_div_cancel₀ _ (by positivity : growth k T * (1+T) ≠ 0)
  filter_upwards [he.eventually (eventually_small ha), hI,he.eventually
    (residual_small ha x T hδ),he.eventually (Metric.tendsto_nhds.mp (resolvent_limit ha x) δ hδ)]
    with i hi hi' hr hc
  rw [dist_zero_right]
  have hn := (rounded_bounds hi.pos hi'.1).1.trans hi'.2
  have h1 := telescope hi (y := continuumR ha x) hδ hr (count (ε i) (t i)) hn
  apply h1.trans_lt
  rw [dist_comm,dist_eq_norm] at hc
  apply lt_of_le_of_lt _ ((hbd.trans_lt (half_lt_self hη)))
  exact mul_le_mul (growth_mono k hn) (add_le_add hc.le (mul_le_mul_of_nonneg_right hn hδ.le))
    (add_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (tick_pos hi.pos).le)
      hδ.le)) hg.le

include he ht hT hI in
theorem power_resolved (ha : 2*k^2 < a) (x : (plane.semigroup k).domain) :
    Tendsto (fun i => power (ε i) k (t i) (continuumR ha x)) l
      (𝓝 (flow k s (continuumR ha x))) := by
  have hr := rounded_limit he ht (hI.mono fun _ h => h.1)
  have h1 := resolvent_variable ha he (flow_tendsto k hr (tendsto_const_nhds (x := (x : H))))
  have h2 := (telescope_limit he hT hI ha x).add h1
  rw [zero_add,commute] at h2
  simpa only [curve,sub_add_cancel] using h2

include he ht hT hI in
theorem power_limit (k : ℝ) (f : H) :
    Tendsto (fun i => power (ε i) k (t i) f) l (𝓝 (flow k s f)) := by
  have ha : 2*k^2 < 2*k^2+1 := lt_add_one _
  refine ContinuousLinearMap.tendsto_apply_of_dense (dense_resolved ha)
    (f := fun i => (power (ε i) k (t i)).restrictScalars ℝ) (g := flow k s)
    (C := growth k T) ?_ ?_ f
  · filter_upwards [he.eventually self_mem_nhdsWithin,hI] with i hi hi'
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact power_norm k hi hi'
  rintro _ ⟨x,rfl⟩
  exact power_resolved he ht hT hI ha x

include he ht hT hI in
theorem power_projected (k : ℝ) (f : H) :
    Tendsto (fun i => power (ε i) k (t i) (project (ε i) f)) l (𝓝 (flow k s f)) := by
  have h := ((project_limit f).comp he).sub_const f
  rw [sub_self] at h
  have hh : Tendsto (fun i => power (ε i) k (t i) (project (ε i) f - f)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 := h.norm.const_mul (growth k T)
    rw [norm_zero,mul_zero] at h1
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
    filter_upwards [he.eventually self_mem_nhdsWithin,hI] with i hi hi'
    exact ((power _ _ _).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (power_norm k hi hi') (norm_nonneg _))
  simpa only [map_sub,sub_add_cancel,zero_add] using hh.add (power_limit he ht hT hI k f)

end Limits

theorem power_ae {e : ℝ} (he : 0 < e) (k t : ℝ) (f : H) :
    power e k t (project e f) =ᵐ[volume] embeddedPower e k t f := by
  change (step e k ^ count e t) (project e f) =ᵐ[volume]
    cellEmbedding e ((latticeStep e k)^[count e t] (cellProjection e f))
  generalize count e t = n
  induction n with
  | zero => exact project_ae he f
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,Function.iterate_succ_apply']
    exact step_embed he k ih

theorem lifted_power (k : ℝ) (S : ℝ → H → Plane → ℂ)
    (hS : ∀ t : ℝ, 0 ≤ t → ∀ f : H, flow k t f =ᵐ[volume] S t f) :
    LiftedPowerClaim k S := by
  intro f T hT
  constructor
  · filter_upwards [self_mem_nhdsWithin] with e he t _
    exact (Lp.memLp _).ae_eq (power_ae he k t f)
  intro δ hδ
  apply compact_eventually isCompact_Icc
  intro s hs
  let l := (𝓝[>] (0 : ℝ)) ×ˢ 𝓝[Icc 0 T] s
  have he : Tendsto Prod.fst l (𝓝[>] 0) := tendsto_fst
  have ht : Tendsto Prod.snd l (𝓝 s) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have hI : ∀ᶠ p in l, p.2 ∈ Icc 0 T := tendsto_snd.eventually self_mem_nhdsWithin
  have h := (power_projected he ht hT hI k f).dist (flow_tendsto k ht (tendsto_const_nhds (x := f)))
  rw [dist_self] at h
  filter_upwards [he.eventually self_mem_nhdsWithin,hI,h.eventually (gt_mem_nhds hδ)]
    with p hp hp' hδ'
  rw [elp_diff (power_ae hp k p.2 f) (hS p.2 hp'.1 f),ENNReal.ofReal_lt_ofReal_iff hδ]
  exact hδ'

theorem tilted_power (k : ℝ) : LiftedPowerClaim k (jtTiltedHeatAction k) := by
  apply lifted_power
  intro t ht f
  have h := jtTiltedAction_eq k t.toNNReal f
  rw [Real.coe_toNNReal _ ht] at h
  rw [flow,StronglyContinuousSemigroup.realOperator_def,Frame.semigroup_apply,Real.coe_toNNReal _ ht]
  exact h

theorem base_power : LiftedPowerClaim 0 (fun t f z => (jtSemigroup t.toNNReal f) z) := by
  apply lifted_power
  intro t _ f
  rw [flow,StronglyContinuousSemigroup.realOperator_def,Frame.semigroup_apply,plane_semigroup]

end KPZJT.Mesh
