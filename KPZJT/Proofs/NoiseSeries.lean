import KPZJT.Proofs.NoiseSignal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


variable {T : ℝ} {r s : U} {A : ℕ → H T} {B : ℕ → ℝ → H T}

def SquareBound {E : Type*} [NormedAddCommGroup E] (b : ℕ → E) (c : ℝ) :=
  ∃ z : ℝ, HasSum (fun k => ‖b k‖^2) z ∧ z ≤ c

theorem Ortho.bound (h : Ortho T A B) (hT : 0 ≤ T) {e : ℝ → ℝ} (he : Integrable e)
    (hs : ∀ᵐ t, SquareBound (fun k => B k t) (e t)) :
    Summable A ∧ ‖∑' k, A k‖^2 ≤ T * ∫ t, e t := by
  let u (t : ℝ) := ∑' k, ‖B k t‖^2
  have hm : StronglyMeasurable u := StronglyMeasurable.tsum
    (f := fun k t => ‖B k t‖^2) fun k => (h.meas k).norm.pow 2
  have ht : ∀ᵐ t, HasSum (fun k => ‖B k t‖^2) (u t) ∧ u t ≤ e t := by
    filter_upwards [hs] with t H
    obtain ⟨z,hz,h⟩ := H
    unfold u
    rw [hz.tsum_eq]
    exact ⟨hz,h⟩
  have hi : Integrable u := he.mono' hm.aestronglyMeasurable (by
    filter_upwards [ht] with t h
    rw [Real.norm_of_nonneg (show 0 ≤ u t from tsum_nonneg (fun _ => sq_nonneg _))]
    exact h.2)
  obtain ⟨ha,hb⟩ := h.sum_eq hi (ht.mono fun _ h => h.1)
  exact ⟨ha,hb.trans_le (mul_le_mul_of_nonneg_left (integral_mono_ae hi he
    (ht.mono fun _ h => h.2)) hT)⟩

def Band (T : ℝ) (r : U) := {f : ℕ → U → D T //
  (∀ k, Continuous (f k)) ∧ ∀ k, PairTimed r (f k)}

namespace Band

def hi (F : Band T r) : Signal T := ⟨(r,fun k t => (F.val k t).1),
  fun k => (F.property.1 k).fst, fun k => (F.property.2 k).fst⟩

def lo (F : Band T r) : Signal T := ⟨(r,fun k t => (F.val k t).2),
  fun k => (F.property.1 k).snd, fun k => (F.property.2 k).snd⟩

def out (F : Band T r) (k : ℕ) := pairW k r (F.val k)

def total (F : Band T r) := ∑' k, F.out k

theorem mem (F : Band T r) (hT : 0 ≤ T) (k : ℕ) : F.out k ∈ chaos T r :=
  pairW_mem hT _ (F.property.1 k) (F.property.2 k)

theorem total_mem (F : Band T r) (hT : 0 ≤ T) : F.total ∈ chaos T r :=
  tsum_mem (chaos_closed _ _) (F.mem hT)

theorem summable (F : Band T r) (hT : 0 ≤ T) (h : Summable F.hi.out) : Summable F.out := by
  have h' := h.const_smul boost
  rw [summable_iff_vanishing] at h' ⊢
  intro S hS
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hS
  obtain ⟨I,hI⟩ := h' (Metric.ball 0 ε) (Metric.ball_mem_nhds _ hε)
  refine ⟨I,fun J hj => he ?_⟩
  rw [Metric.mem_ball,dist_zero_right,chaos_fst hT (Submodule.sum_mem _ fun i _ => F.mem hT i),
    Prod.fst_sum]
  change ‖∑ c ∈ J, boost • F.hi.out c‖ < ε
  simpa only [Metric.mem_ball,dist_zero_right,Pi.smul_apply] using hI J hj

theorem fst (F : Band T r) (hT : 0 ≤ T) (h : Summable F.hi.out) :
    F.total.1 = boost • ∑' k, F.hi.out k := by
  let p := ContinuousLinearMap.fst ℝ (H T) (H T)
  exact ((F.summable hT h).hasSum.map p p.continuous).unique (h.hasSum.const_smul _)

theorem snd (F : Band T r) (hT : 0 ≤ T) (h : Summable F.hi.out) :
    HasSum F.lo.out F.total.2 := by
  let p := ContinuousLinearMap.snd ℝ (H T) (H T)
  exact (F.summable hT h).hasSum.map p p.continuous

theorem sub_norm (F : Band T r) (G : Band T s) (hT : 0 ≤ T)
    (hf : Summable F.hi.out) (hg : Summable G.hi.out) :
    ‖F.total - G.total‖^2 = boost^2 * ‖∑' k, (F.hi.out k - G.hi.out k)‖^2 := by
  have hm : F.total - G.total ∈ chaos T 1 := (chaos T 1).sub_mem
    (chaos_mono T (show r ≤ 1 from r.property.2) (F.total_mem hT))
    (chaos_mono T (show s ≤ 1 from s.property.2) (G.total_mem hT))
  rw [chaos_fst hT hm,Prod.fst_sub,F.fst hT hf,G.fst hT hg,← smul_sub,norm_smul,
    mul_pow,Real.norm_eq_abs,sq_abs,hf.tsum_sub hg]

end Band
end KPZJT.Robin
