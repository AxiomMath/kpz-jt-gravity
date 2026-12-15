import KPZJT.Proofs.RobinAnchor
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


section

variable {A B D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace D]
    {F : A → Ω → B} {T : ℝ}

def randomKernel (T : ℝ) (F : A → Ω → B) (hf : Measurable (Function.uncurry F)) : Kernel A B where
  toFun x := (noiseLaw T).map (F x)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have hm (x : A) : Measurable (F x) := hf.comp (measurable_const.prodMk measurable_id)
    simp_rw [Measure.map_apply (hm _) hs]
    exact measurable_measure_prodMk_left (hs.preimage hf)

instance random_markov (T : ℝ) (hf : Measurable (Function.uncurry F)) :
    IsMarkovKernel (randomKernel T F hf) := by
  constructor
  intro x
  have hm : Measurable (F x) := hf.comp (measurable_const.prodMk measurable_id)
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

theorem random_apply (T : ℝ) (hf : Measurable (Function.uncurry F)) (x : A) :
    randomKernel T F hf x = (noiseLaw T).map (F x) := rfl

theorem bind_random (T : ℝ) (hf : Measurable (Function.uncurry F)) (μ : Measure D)
    {g : D → A} (hg : Measurable g) :
    (μ.map g).bind (randomKernel T F hf) =
      (μ.prod (noiseLaw T)).map (fun p => F (g p.1) p.2) := by
  have hm : Measurable (fun p : D × Ω => F (g p.1) p.2) :=
    meas_joint hf (hg.comp measurable_fst) measurable_snd
  rw [Measure.bind_map hg.aemeasurable (randomKernel T F hf).measurable.aemeasurable]
  ext s hs
  erw [Measure.bind_apply hs ((randomKernel T F hf).measurable.comp hg).aemeasurable,
    Measure.map_apply hm hs,Measure.prod_apply (hs.preimage hm)]
  apply lintegral_congr
  intro x
  have hh : Measurable (F (g x)) := hf.comp (measurable_const.prodMk measurable_id)
  rw [Function.comp_apply,random_apply,Measure.map_apply hh hs]
  rfl

end

variable {L : ℝ} {S T : ℝ≥0}

def transition (hL : 0 < L) (a b : ℝ) (T : ℝ≥0) : Kernel AnchoredProfile AnchoredProfile :=
  if hT : 0 < (T:ℝ) then
    randomKernel T (next hL a b hT) (next_joint hL a b hT)
  else Kernel.id

theorem transition_zero (hL : 0 < L) (a b : ℝ) : transition hL a b 0 = Kernel.id := by
  simp [transition]

theorem transition_pos (hL : 0 < L) (a b : ℝ) (hT : 0 < T) :
    transition hL a b T = randomKernel T (next hL a b (show 0 < (T:ℝ) from hT))
      (next_joint hL a b _) := by
  rw [transition,dite_eq_left (show 0 < (T:ℝ) from hT)]

instance transition_markov (hL : 0 < L) (a b : ℝ) (T : ℝ≥0) :
    IsMarkovKernel (transition hL a b T) := by
  rw [transition]
  split <;> infer_instance

theorem transition_add (hL : 0 < L) (a b : ℝ) (S T : ℝ≥0) :
    transition hL a b (S+T) = (transition hL a b T).comp (transition hL a b S) := by
  rcases (show 0 ≤ S from bot_le).eq_or_lt with h|hs
  · rw [← h,zero_add,transition_zero,Kernel.comp_id]
  rcases (show 0 ≤ T from bot_le).eq_or_lt with h|ht
  · rw [← h,add_zero,transition_zero,Kernel.id_comp]
  rw [transition_pos hL a b hs,transition_pos hL a b ht,transition_pos hL a b (add_pos hs ht)]
  apply Kernel.ext
  intro f
  have hs' : 0 < (S:ℝ) := hs
  have ht' : 0 < (T:ℝ) := ht
  rw [Kernel.comp_apply,random_apply,random_apply,
    bind_random _ _ _ (next_meas hL a b hs' f)]
  change (noiseLaw ((S:ℝ)+T)).map (next hL a b (add_pos hs' ht') f) = _
  rw [← (concat_law hs' ht').map_eq,
    Measure.map_map (next_meas hL a b (add_pos hs' ht') f) (concat_law hs' ht').measurable]
  exact Measure.map_congr (next_add hL a b hs' ht' f)

end KPZJT.Robin
