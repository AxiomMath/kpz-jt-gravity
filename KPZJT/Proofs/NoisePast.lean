import KPZJT.Proofs.Noise
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

def obs (S : Set Coord) (ω : Ω) (i : S) := W i.val ω
def info (S : Set Coord) := MeasurableSpace.comap (obs S) inferInstance
def pastSet (s : U) : Set Coord := {p | p.2 ≤ s}

variable {S R : Set Coord} {r s t : U} {k : ℕ}

theorem info_meas {p : Coord} (hp : p ∈ S) : Measurable[info S] (W p) :=
  (measurable_pi_apply (⟨p,hp⟩ : S)).comp (comap_measurable (obs S))

theorem info_le {m : MeasurableSpace Ω} (h : ∀ p ∈ S, Measurable[m] (W p)) : info S ≤ m :=
  (Measurable.of_eval (f := obs S) fun i => h _ i.property).comap_le

theorem info_mono (h : S ⊆ R) : info S ≤ info R :=
  info_le fun _ hp => info_meas (h hp)

theorem info_full (S : Set Coord) : info S ≤ (inferInstance : MeasurableSpace Ω) :=
  info_le fun p _ => W_meas p

theorem past_W (k : ℕ) (hs : s ≤ t) : Measurable[noisePast t] (W (k,s)) := by
  rw [measurable_iff_comap_le,noisePast]
  exact le_iSup_of_le k (le_iSup_of_le (⟨s,hs⟩ : {r : U // r ≤ t}) le_rfl)

theorem past_eq (s : U) : noisePast s = info (pastSet s) := by
  refine le_antisymm ?_ (info_le fun p hp => past_W p.1 hp)
  unfold noisePast
  exact iSup_le fun k => iSup_le fun t =>
    (info_meas (S := pastSet s) (p := (k,t.val)) t.property).comap_le

theorem past_mono (h : s ≤ t) : noisePast s ≤ noisePast t := by
  rw [past_eq,past_eq]
  exact info_mono fun _ hp => le_trans hp h

theorem past_full (s : U) : noisePast s ≤ (inferInstance : MeasurableSpace Ω) := by
  rw [past_eq]
  exact info_full _

theorem past_inc (k : ℕ) (hs : s ≤ r) (ht : t ≤ r) :
    Measurable[noisePast r] (inc k s t) := (past_W k ht).sub (past_W k hs)

theorem cov_inc_W (T : ℝ) (hst : s ≤ t) (p : Coord) (hp : k = p.1 → p.2 ≤ s) :
    cov[inc k s t,W p;noiseLaw T] = 0 := by
  change cov[fun ω => W (k,t) ω - W (k,s) ω,W p;noiseLaw T] = _
  rw [covariance_fun_sub_left (W_mem ..) (W_mem ..) (W_mem ..),cov_W,cov_W]
  by_cases h : k = p.1
  · have h1 := Subtype.coe_le_coe.mpr (hp h)
    have h2 := Subtype.coe_le_coe.mpr ((hp h).trans hst)
    simp only [h,min_eq_right h1,min_eq_right h2,ite_true,sub_self]
  simp [h]

theorem indep_incs (T : ℝ) {ι : Type*} (l : ι → ℕ) (a b : ι → U) (h : ∀ i, a i ≤ b i)
    (hp : ∀ i p, p ∈ S → l i = p.1 → p.2 ≤ a i) :
    IndepFun (obs S) (fun ω i => inc (l i) (a i) (b i) ω) (noiseLaw T) := by
  classical
  let X (p : S) := W p.val
  let Y (i : ι) := inc (l i) (a i) (b i)
  have H : IsGaussianProcess (Sum.elim X Y) (noiseLaw T) := by
    apply (gaussian_W T).of_isGaussianProcess
    rintro (p|i)
    · exact ⟨{p.val},ContinuousLinearMap.proj ⟨p.val,by simp⟩,fun _ => rfl⟩
    let q := (l i,b i)
    let p := (l i,a i)
    exact ⟨{q,p},ContinuousLinearMap.proj ⟨q,by simp⟩ - ContinuousLinearMap.proj ⟨p,by simp⟩,
      fun _ => rfl⟩
  refine H.indepFun_of_covariance_eq_zero (fun p => (W_meas _).aemeasurable)
    (fun i => (inc_meas ..).aemeasurable) fun p i => ?_
  rw [covariance_comm]
  exact cov_inc_W T (h i) p.val (hp i _ p.property)

theorem indep_inc (T : ℝ) {E : Type*} [MeasurableSpace E] {X : Ω → E}
    (hx : Measurable[info S] X) (hst : s ≤ t)
    (hp : ∀ p ∈ S, k = p.1 → p.2 ≤ s) : IndepFun X (inc k s t) (noiseLaw T) := by
  have h := indep_incs T (fun _ : Unit => k) (fun _ => s) (fun _ => t)
    (fun _ => hst) (fun _ => hp)
  exact indep_of_indep_of_le_left (h.comp measurable_id (measurable_pi_apply ())) hx.comap_le

theorem past_indep (T : ℝ) {E : Type*} [MeasurableSpace E] {X : Ω → E}
    (hx : Measurable[noisePast r] X) (k : ℕ) (hr : r ≤ s) (hst : s ≤ t) :
    IndepFun X (inc k s t) (noiseLaw T) := by
  rw [past_eq] at hx
  exact indep_inc T hx hst fun p hp _ => le_trans hp hr

end KPZJT.Robin
