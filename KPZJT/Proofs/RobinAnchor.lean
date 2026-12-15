import KPZJT.Proofs.NoiseStrict
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


variable {L a b S T : ℝ} {f g : Profile}

theorem expInitial_strict (f : AnchoredProfile) : Strict (expInitial f) := fun _ => Real.exp_pos _

theorem expInitial_meas : Measurable expInitial :=
  ContinuousMap.measurable_iff_eval.mpr fun x =>
    Real.measurable_exp.comp ((ContinuousMap.measurable_eval x).comp measurable_subtype_coe)

theorem log_anchor (hf : Strict f) (x : U) :
    (anchoredLog f).val x = Real.log (f x) - Real.log (f 0) := by
  rw [anchoredLog,dite_eq_left (show ∀ x, 0 < f x from hf)]
  rfl

theorem log_meas : Measurable anchoredLog := by
  classical
  have hm : Measurable (fun g => (anchoredLog g).val) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    have he : (fun g => (anchoredLog g).val x) =
        fun g => if Strict g then Real.log (g x) - Real.log (g 0) else 0 := by
      funext g
      by_cases h : Strict g
      · rw [ite_eq_left h,log_anchor h]
      rw [ite_eq_right h,anchoredLog,dite_eq_right (show ¬ ∀ x, 0 < g x from h)]
      simp [anchor]
    rw [he]
    exact Measurable.ite strict_open.measurableSet
      ((Real.measurable_log.comp (ContinuousMap.measurable_eval x)).sub
        (Real.measurable_log.comp (ContinuousMap.measurable_eval 0))) measurable_const
  exact hm.subtype_mk

theorem Strict.smul {c : ℝ} (hf : Strict f) (hc : 0 < c) : Strict (c • f) :=
  fun x => mul_pos hc (hf x)

theorem log_scale (hf : Strict f) {c : ℝ} (hc : 0 < c) :
    anchoredLog (c • f) = anchoredLog f := by
  ext x
  rw [log_anchor (hf.smul hc),log_anchor hf]
  simp only [ContinuousMap.smul_apply,smul_eq_mul,Real.log_mul hc.ne' (hf _).ne']
  ring

theorem log_exp (hf : Strict f) : expInitial (anchoredLog f) = (f 0)⁻¹ • f := by
  ext x
  change Real.exp ((anchoredLog f).val x) = (f 0)⁻¹ * f x
  rw [log_anchor hf,Real.exp_sub,Real.exp_log (hf x),Real.exp_log (hf 0),div_eq_mul_inv,mul_comm]

def next (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (f : AnchoredProfile) (ω : Ω) :=
  anchoredLog (process hL a b hT (expInitial f) ω 1)

theorem next_joint (hL : 0 < L) (a b : ℝ) (hT : 0 < T) :
    Measurable (Function.uncurry (next hL a b hT)) :=
  log_meas.comp ((ContinuousMap.measurable_eval 1).comp ((process_joint hL a b hT).comp
    ((expInitial_meas.comp measurable_fst).prodMk measurable_snd)))

theorem next_meas (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (f : AnchoredProfile) :
    Measurable (next hL a b hT f) := log_meas.comp (process_at_meas hL a b hT (expInitial f) 1)

theorem next_unscale (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (hf : Strict f) :
    next hL a b hT (anchoredLog f) =ᵐ[noiseLaw T]
      fun ω => anchoredLog (process hL a b hT f ω 1) := by
  filter_upwards [process_pos hL a b hT hf,process_smul hL a b hT f (f 0)⁻¹] with ω hp he
  rw [next,log_exp hf,he,Pi.smul_apply,ContinuousMap.smul_apply,log_scale (hp 1) (inv_pos.mpr (hf 0))]

theorem meas_joint {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace D] {F : A → B → C} {X : D → A} {Y : D → B}
    (hf : Measurable (Function.uncurry F)) (hx : Measurable X) (hy : Measurable Y) :
    Measurable (fun z => F (X z) (Y z)) := hf.comp (hx.prodMk hy)

theorem next_add (hL : 0 < L) (a b : ℝ) (hS : 0 < S) (hT : 0 < T) (f : AnchoredProfile) :
    next hL a b (add_pos hS hT) f ∘ concat S T =ᵐ[jointNoise S T]
      fun p => next hL a b hT (next hL a b hS f p.1) p.2 := by
  apply EventuallyEq.trans ((flow_end hL a b hS hT (expInitial f)).fun_comp anchoredLog)
  symm
  apply conditional
  · have hm : Measurable (fun p : Ω × Ω => next hL a b hT (next hL a b hS f p.1) p.2) :=
      meas_joint (next_joint hL a b hT) ((next_meas hL a b hS f).comp measurable_fst) measurable_snd
    have hn : Measurable (fun p => anchoredLog (chainProc hL a b hS hT (expInitial f) p 1)) :=
      log_meas.comp ((ContinuousMap.measurable_eval 1).comp (chain_meas hL a b hS hT (expInitial f)))
    exact measurableSet_eq_fun hm hn
  filter_upwards [process_pos hL a b hS (expInitial_strict f)] with ω hw
  exact next_unscale hL a b hT (hw 1)

end KPZJT.Robin
