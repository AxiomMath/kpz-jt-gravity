import KPZJT.Proofs.NoiseOrder
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


variable {L a b S T : ℝ} {f : Profile}

def Strict (f : Profile) := ∀ x, 0 < f x

def Alive (w : C(U,Profile)) := ∀ s, Strict (w s)

theorem strict_open : IsOpen {f | Strict f} := by
  simpa [MapsTo,Strict] using ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_univ (X := U))
    (isOpen_Ioi (a := (0:ℝ)))

theorem alive_open : IsOpen {w | Alive w} := by
  simpa [MapsTo,Alive] using ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_univ (X := U))
    strict_open

theorem Strict.lower (h : Strict f) : ∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ f x := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty f.continuous.continuousOn
  exact ⟨f x,h x,fun _ => hx (mem_univ _)⟩

theorem strict_compare (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (hf : Strict f) :
    ∀ᵐ ω ∂noiseLaw T, Alive (process hL a b hT 1 ω) → Alive (process hL a b hT f ω) := by
  obtain ⟨c,hc,h⟩ := hf.lower
  have he := process_le hL a b hT c (g := 1) (f := f) (fun x => by simpa using h x)
  filter_upwards [he] with ω hw
  exact fun ha r x => lt_of_lt_of_le (mul_pos hc (ha r x)) (hw r x)

def failure (hL : 0 < L) (a b : ℝ) (hT : 0 < T) := {ω | ¬Alive (process hL a b hT 1 ω)}

theorem failure_meas (hL : 0 < L) (a b : ℝ) (hT : 0 < T) :
    MeasurableSet (failure hL a b hT) :=
  (alive_open.measurableSet.preimage (process_meas hL a b hT 1)).compl

theorem survive_join (hL : 0 < L) (a b : ℝ) (hS : 0 < S) (hT : 0 < T) :
    ∀ᵐ p ∂jointNoise S T, Alive (process hL a b hS 1 p.1) →
      Alive (process hL a b hT 1 p.2) → Alive (process hL a b (add_pos hS hT) 1 (concat S T p)) := by
  have hj : ∀ᵐ p ∂jointNoise S T, Alive (process hL a b hS 1 p.1) →
      Alive (process hL a b hT 1 p.2) → Alive (chainProc hL a b hS hT 1 p) := by
    apply conditional
    · apply MeasurableSet.imp
      · exact alive_open.measurableSet.preimage ((process_meas ..).comp measurable_fst)
      exact MeasurableSet.imp (alive_open.measurableSet.preimage ((process_meas ..).comp measurable_snd))
        (alive_open.measurableSet.preimage (chain_meas ..))
    filter_upwards with ω
    by_cases h : Alive (process hL a b hS 1 ω)
    · exact (strict_compare hL a b hT (h 1)).mono fun _ he _ => he
    exact ae_of_all _ fun _ h' => (h h').elim
  filter_upwards [hj,flow_first hL a b hS hT 1,flow_last hL a b hS hT 1] with p hp h1 h2
  intro ha hb r
  let t := (S+T)*r
  have hsT := add_pos hS hT
  have ht := mul_nonneg hsT.le r.2.1
  have ht' := mul_le_of_le_one_right hsT.le r.2.2
  rcases le_total t S with h|h
  · have he := h1 (posTime S t)
    rw [posTime_val hS ⟨ht,h⟩,mul_div_cancel₀ _ hS.ne',show posTime (S+T) t = r from posTime_mul hsT r] at he
    rw [he]
    exact ha _
  have he := h2 (posTime T (t-S))
  rw [posTime_val hT ⟨sub_nonneg.mpr h,by unfold t;linarith⟩,mul_div_cancel₀ _ hT.ne',add_sub_cancel,
    show posTime (S+T) t = r from posTime_mul hsT r] at he
  rw [he]
  exact hp ha hb _

def dropProb (hL : 0 < L) (a b : ℝ) (hT : 0 < T) :=
  (noiseLaw T).real (failure hL a b hT)

theorem drop_add (hL : 0 < L) (a b : ℝ) (hS : 0 < S) (hT : 0 < T) :
    dropProb hL a b (add_pos hS hT) ≤ dropProb hL a b hS + dropProb hL a b hT := by
  let μ := jointNoise S T
  have hf : MeasurePreserving Prod.fst μ (noiseLaw S) := measurePreserving_fst
  have hg : MeasurePreserving Prod.snd μ (noiseLaw T) := measurePreserving_snd
  unfold dropProb Measure.real
  rw [← (concat_law hS hT).measure_preimage (failure_meas ..).nullMeasurableSet,
    ← hf.measure_preimage (failure_meas ..).nullMeasurableSet,
    ← hg.measure_preimage (failure_meas ..).nullMeasurableSet]
  refine le_trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_))
    (measureReal_union_le _ _)
  filter_upwards [survive_join hL a b hS hT] with p hp
  change (¬Alive _) → (¬Alive _) ∨ (¬Alive _)
  exact fun h => or_iff_not_imp_left.mpr fun u v => h (hp (not_not.mp u) v)

end KPZJT.Robin
