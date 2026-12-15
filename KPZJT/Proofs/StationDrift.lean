import KPZJT.Proofs.StationOrbit
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}

variable {p : Point} {w : Route} {D : Point → ℝ}

def rate (hL : 0 < L) (a b : ℝ) (D : Point → ℝ) (t : ℝ) (p : Point) :=
  t⁻¹ * ((∫ ω, D (advance hL a b t p ω) ∂noiseLaw t) - D p)

structure Test (D : Point → ℝ) : Prop where
  meas : Measurable D
  cont : ∀ p, inside p → ContinuousAt D p
  bound : ∀ C, 1 ≤ C → ∃ M : ℝ, 0 ≤ M ∧ ∀ p, valid C p → |D p| ≤ M
  antisym : ∀ p, inside p → D p.swap = -D p

structure Flat (hL : 0 < L) (a b : ℝ) (D : Point → ℝ) : Prop where
  limit : ∀ p, inside p → Tendsto (fun t => rate hL a b D t p) (𝓝[>] 0) (𝓝 0)
  bound : ∀ R, 1 ≤ R → ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ t in 𝓝[>] 0,
    ∀ p, inBox R p → |rate hL a b D t p| ≤ M

def guardPair (R : ℝ) (w : Route) := min (guardVal R w.1) (guardVal R w.2)

theorem guardPair_cont (R : ℝ) : Continuous (guardPair R) :=
  ((guard_cont R).comp continuous_fst).min ((guard_cont R).comp continuous_snd)

theorem guardPair_mem (R : ℝ) (w : Route) : guardPair R w ∈ Icc (0:ℝ) 1 :=
  ⟨le_min (guard_mem ..).1 (guard_mem ..).1,(min_le_left ..).trans (guard_mem ..).2⟩

theorem guardPair_box (hr : 0 < R) (h : guardPair R w ≠ 0) (s : U) : inBox R (atPos w s) := by
  have hh := lt_min_iff.mp (lt_of_le_of_ne (guardPair_mem R w).1 h.symm)
  exact ⟨guard_fence hr hh.1.ne' s,guard_fence hr hh.2.ne' s⟩

theorem sound.guard (h : sound C w) : ∀ᶠ R in atTop, guardPair R w = 1 := by
  have hf : Alive w.1 := fun s => (h s).1.1
  have hg : Alive w.2 := fun s => (h s).1.2
  filter_upwards [hf.guard,hg.guard] with R h1 h2
  rw [guardPair,h1,h2,min_self]

theorem guardPair_step (hr : 0 ≤ R) (T t : ℝ) (w : Route) :
    guardPair R w ≤ guardPair R (segment T t w) :=
  min_le_min (guard_decrease hr fun r => ⟨posTime T (t*r),rfl⟩)
    (guard_decrease hr fun r => ⟨posTime T (t*r),rfl⟩)

def pay (D : Point → ℝ) (M R : ℝ) (w : Route) := guardPair R w * (D (atPos w 1)-M)

variable {M : ℝ}

theorem pay_meas (hd : Test D) (M R : ℝ) : Measurable (pay D M R) :=
  (guardPair_cont R).measurable.mul ((hd.meas.comp (atPos_cont 1).measurable).sub measurable_const)

theorem pay_cont (hd : Test D) (M R : ℝ) (h : sound C w) : ContinuousAt (pay D M R) w :=
  (guardPair_cont R).continuousAt.mul (((hd.cont _ (h 1).1).comp (f := fun w => atPos w 1)
    (atPos_cont 1).continuousAt).sub continuousAt_const)

theorem pay_est (hm : ∀ p, valid C p → |D p| ≤ M) (R : ℝ) (h : sound C w) :
    ‖pay D M R w‖ ≤ M+‖M‖ := by
  rw [pay,norm_mul,Real.norm_of_nonneg (guardPair_mem ..).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (guardPair_mem ..).2).trans
    ((norm_sub_le _ _).trans (add_le_add (hm _ (h 1)) le_rfl))

theorem pay_int (hd : Test D) (hm : ∀ p, valid C p → |D p| ≤ M) (R : ℝ)
    {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ] {F : A → Route}
    (hf : Measurable F) (hh : ∀ᵐ x ∂μ, sound C (F x)) : Integrable (fun x => pay D M R (F x)) μ :=
  (integrable_const (M+‖M‖)).mono' ((pay_meas hd M R).comp hf).aestronglyMeasurable
    (hh.mono fun _ h => pay_est hm R h)

def value (hL : 0 < L) (a b : ℝ) (D : Point → ℝ) (M R : ℝ) (p : Point) (t : ℝ) :=
  ∫ ω, pay D M R (orbit hL a b t p ω) ∂noiseLaw t

theorem value_zero (hL : 0 < L) (a b : ℝ) (D : Point → ℝ) (M R : ℝ) (p : Point) :
    value hL a b D M R p 0 = pay D M R (origin p) := by
  simp [value,orbit]

theorem law_integral {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {g : A → B} (hg : MeasurePreserving g μ ν)
    (F : B → ℝ) (hf : Measurable F) : (∫ w, F w ∂ν) = ∫ w, F (g w) ∂μ :=
  (hg.hasLaw.integral_comp hf.aestronglyMeasurable).symm

theorem value_segment (hL : 0 < L) (a b : ℝ) (hd : Test D) (M R : ℝ) (p : Point)
    (hT : 0 < T) (hs : S ∈ Icc 0 T) :
    value hL a b D M R p S =
      ∫ ω, pay D M R (segment T S (orbit hL a b T p ω)) ∂noiseLaw T := by
  rcases hs.1.eq_or_lt with rfl|hs'
  · rw [value_zero]
    have hh := integral_congr_ae (μ := noiseLaw T) (f := fun ω => pay D M R (segment T 0 (orbit hL a b T p ω)))
      (g := fun _ => pay D M R (origin p)) ((orbit_zero hL a b hT p).mono fun _ he => congrArg _ he)
    simpa using hh.symm
  rcases hs.2.eq_or_lt with rfl|hh
  · simp [value,segment_end hT]
  obtain ⟨t,ht,rfl⟩ : ∃ t, 0 < t ∧ T = S+t := ⟨T-S,sub_pos.mpr hh,(add_sub_cancel ..).symm⟩
  have h1 := concat_law hs' ht
  have h2 : MeasurePreserving Prod.fst (jointNoise S t) (noiseLaw S) := measurePreserving_fst
  have hm : Measurable (fun ω => pay D M R (segment (S+t) S (orbit hL a b (S+t) p ω))) :=
    (pay_meas hd M R).comp (segment_cont.measurable.comp
      (measurable_const.prodMk (orbit_meas hL a b (S+t) p)))
  refine (law_integral h2 (fun ω => pay D M R (orbit hL a b S p ω))
    ((pay_meas hd M R).comp (orbit_meas hL a b S p))).trans ?_
  refine Eq.trans ?_ (law_integral h1 _ hm).symm
  apply integral_congr_ae
  filter_upwards [orbit_first hL a b hs' ht p] with z hz
  rw [hz]

end Station
end KPZJT.Robin
