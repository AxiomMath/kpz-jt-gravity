import KPZJT.Proofs.NoiseRecover
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


variable {L a b S T : ℝ} {X : RV} {f g : Profile}

theorem process_at_meas (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (f : Profile) (r : U) :
    Measurable (fun ω => process hL a b hT f ω r) :=
  (ContinuousMap.measurable_eval r).comp (process_meas ..)

theorem avg_bound {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
    {F : A → ℝ} (hf : Measurable F) (hn : ∀ ω, 0 ≤ F ω)
    (hi : Integrable (fun ω => F ω ^ 32) μ) :
    Integrable F μ ∧ (∫ ω, F ω ∂μ)^32 ≤ ∫ ω, F ω ^ 32 ∂μ := by
  have h : Integrable F μ := by
    apply ((integrable_const (1:ℝ)).add hi).mono' hf.aestronglyMeasurable
    filter_upwards with ω
    simp only [Real.norm_of_nonneg (hn ω),Pi.add_apply]
    rcases le_total (F ω) 1 with h|h
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    exact (le_self_pow₀ h (by decide : 32 ≠ 0)).trans (le_add_of_nonneg_left zero_le_one)
  exact ⟨h,(convexOn_pow 32).map_integral_le (by fun_prop) isClosed_Ici
    (ae_of_all _ hn) h hi⟩

theorem process_avg (hL : 0 < L) (a b : ℝ) (hT : 0 < T) :
    ∃ D : ℝ, ∀ f r, Integrable (fun ω => process hL a b hT f ω r) (noiseLaw T) ∧
      (∫ ω, ‖process hL a b hT f ω r‖ ∂noiseLaw T) ≤ D * ‖f‖ := by
  obtain ⟨C,hC,h⟩ := sheet_bound hL a b hT
  obtain ⟨A,hA,ha⟩ := act_bd (E := ℝ) hL a b hT
  have ha' : 0 ≤ A := by linarith
  refine ⟨(1+C*T^2)+A,fun f r => ?_⟩
  let V (ω : Ω) := ‖sheet hL a b hT f ω - heatPath hL a b T f‖
  have hm : Measurable V := (((sheet_joint hL a b hT).comp
    (measurable_const.prodMk measurable_id)).sub measurable_const).norm
  obtain ⟨hi,hb⟩ := h T hT le_rfl f
  obtain ⟨hv,hd⟩ := avg_bound hm (fun ω => norm_nonneg _) hi
  have hu : (∫ ω, V ω ∂noiseLaw T) ≤ (1+C*T^2)*‖f‖ := by
    apply le_of_pow_le_pow_left₀ (n := 32) (by decide) (by positivity)
    rw [mul_pow]
    refine (hd.trans hb).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans
      (le_self_pow₀ (le_add_of_nonneg_right (by positivity)) (by decide))) (by positivity)
  have hj := hv.add (integrable_const (A*‖f‖))
  have he (ω : Ω) : ‖process hL a b hT f ω r‖ ≤ V ω + A*‖f‖ := by
    apply (ContinuousMap.norm_le (process hL a b hT f ω r)
      (add_nonneg (norm_nonneg _) (by positivity))).mpr
    intro x
    exact (norm_le_norm_sub_add (sheet hL a b hT f ω (r,x)) (heatPath hL a b T f (r,x))).trans
      (add_le_add ((sheet hL a b hT f ω - heatPath hL a b T f).norm_coe_le_norm (r,x))
        (ha _ (mul_le_of_le_one_right hT.le r.2.2) f x))
  have hh := hj.mono' (process_at_meas hL a b hT f r).aestronglyMeasurable (ae_of_all _ he)
  refine ⟨hh,(integral_mono hh.norm hj he).trans ?_⟩
  rw [integral_add' hv (integrable_const _),integral_const,probReal_univ,one_smul,add_mul]
  exact add_le_add_left hu _

theorem process_int (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (f : Profile) (r : U) :
    Integrable (fun ω => process hL a b hT f ω r) (noiseLaw T) :=
  ((process_avg hL a b hT).choose_spec f r).1

def chainProc (hL : 0 < L) (a b : ℝ) (hS : 0 < S) (hT : 0 < T)
    (f : Profile) (p : Ω × Ω) :=
  process hL a b hT (process hL a b hS f p.1 1) p.2

theorem chain_meas (hL : 0 < L) (a b : ℝ) (hS : 0 < S) (hT : 0 < T) (f : Profile) :
    Measurable (chainProc hL a b hS hT f) :=
  (process_joint hL a b hT).comp
    (((process_at_meas hL a b hS f 1).comp measurable_fst).prodMk measurable_snd)

set_option maxHeartbeats 600000 in
theorem chain_int (hL : 0 < L) (a b : ℝ) (hS : 0 < S) (hT : 0 < T) (f : Profile) (r : U) :
    Integrable (fun p => chainProc hL a b hS hT f p r) (jointNoise S T) := by
  obtain ⟨D,hD⟩ := process_avg hL a b hT
  have hm : Measurable (fun p => chainProc hL a b hS hT f p r) :=
    (ContinuousMap.measurable_eval r).comp (chain_meas hL a b hS hT f)
  refine (integrable_prod_iff (μ := noiseLaw S) (ν := noiseLaw T) hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun ω =>
    (hD (process hL a b hS f ω 1) r).1,?_⟩
  apply ((process_int hL a b hS f 1).norm.const_mul D).mono'
    hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (hD (process hL a b hS f ω 1) r).2

end KPZJT.Robin
