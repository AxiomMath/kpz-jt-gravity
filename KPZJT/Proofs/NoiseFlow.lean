import KPZJT.Proofs.NoiseSuffix
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


variable {L a b S T : ℝ}

theorem conditional {P : Ω × Ω → Prop} (hm : MeasurableSet {p | P p})
    (h : ∀ᵐ ω ∂noiseLaw S, ∀ᵐ η ∂noiseLaw T, P (ω,η)) :
    ∀ᵐ p ∂jointNoise S T, P p := (Measure.ae_prod_iff_ae_ae hm).mpr h

theorem process_rear_zero (hL : 0 < L) (a b : ℝ) (hS : 0 < S) (hT : 0 < T)
    (f : Profile) :
    (fun p => chainProc hL a b hS hT f p 0) =ᵐ[jointNoise S T]
      fun p => process hL a b hS f p.1 1 := by
  exact conditional (measurableSet_eq_fun
    ((ContinuousMap.measurable_eval 0).comp (chain_meas ..))
    ((process_at_meas ..).comp measurable_fst))
    (ae_of_all _ fun ω => process_zero hL a b hT (process hL a b hS f ω 1))

theorem trajectory_eq {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {F G : A → U → Profile} (hf : ∀ z, Continuous (F z)) (hg : ∀ z, Continuous (G z))
    (he : ∀ s, (fun z => F z s) =ᵐ[μ] fun z => G z s) : ∀ᵐ z ∂μ, ∀ s, F z s = G z s := by
  open TopologicalSpace in
    filter_upwards [ae_all_iff.mpr (fun n => he (denseSeq U n))] with z hz
    exact fun s => congrFun ((denseRange_denseSeq U).equalizer (hf z) (hg z) (funext hz)) s

theorem flow_first (hL : 0 < L) (a b : ℝ) (hS : 0 < S) (hT : 0 < T)
    (f : Profile) :
    ∀ᵐ p ∂jointNoise S T, ∀ r : U,
      process hL a b (add_pos hS hT) f (concat S T p) (posTime (S+T) (S*r)) =
      process hL a b hS f p.1 r := by
  apply trajectory_eq (F := fun p r =>
    process hL a b (add_pos hS hT) f (concat S T p) (posTime (S+T) (S*r)))
    (G := fun p r => process hL a b hS f p.1 r)
    (fun p => (process hL a b _ f _).continuous.comp (continuous_projIcc.comp (by fun_prop)))
    (fun p => (process hL a b _ f _).continuous)
  intro r
  have h := process_front hL a b hS hT f (R := S*r)
    ⟨mul_nonneg hS.le r.2.1,mul_le_of_le_one_right hS.le r.2.2⟩
  rw [posTime_mul hS] at h
  exact h

theorem flow_last (hL : 0 < L) (a b : ℝ) (hS : 0 < S) (hT : 0 < T)
    (f : Profile) :
    ∀ᵐ p ∂jointNoise S T, ∀ r : U,
      process hL a b (add_pos hS hT) f (concat S T p) (posTime (S+T) (S+T*r)) =
      chainProc hL a b hS hT f p r := by
  apply trajectory_eq (F := fun p r =>
    process hL a b (add_pos hS hT) f (concat S T p) (posTime (S+T) (S+T*r)))
    (G := fun p r => chainProc hL a b hS hT f p r)
    (fun p => (process hL a b _ f _).continuous.comp (continuous_projIcc.comp (by fun_prop)))
    (fun p => (chainProc hL a b hS hT f p).continuous)
  intro r
  rcases r.2.1.eq_or_lt with hr|hr
  · have he : r = 0 := Subtype.ext hr.symm
    subst r
    have h := process_front hL a b hS hT f (R := S) ⟨hS.le,le_rfl⟩
    rw [posTime_end hS] at h
    simp only [show ((0:U):ℝ)=0 from rfl,mul_zero,add_zero]
    exact h.trans (process_rear_zero ..).symm
  have h := process_rear hL a b hS hT f (mul_pos hT hr) (mul_le_of_le_one_right hT.le r.2.2)
  rw [posTime_mul hT] at h
  exact h

theorem flow_end (hL : 0 < L) (a b : ℝ) (hS : 0 < S) (hT : 0 < T)
    (f : Profile) :
    (fun p => process hL a b (add_pos hS hT) f (concat S T p) 1) =ᵐ[jointNoise S T]
      fun p => chainProc hL a b hS hT f p 1 := by
  have h := process_rear hL a b hS hT f hT le_rfl
  rwa [posTime_end hT,posTime_end (add_pos hS hT)] at h

end KPZJT.Robin
