import KPZJT.Proofs.NoisePhase
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


abbrev Control := ℕ → ℝ → ℝ

structure Drive (d : ℕ) (X : RV) (v : Control) : Prop where
  linear : LinearNoise X
  off : ∀ k, d ≤ k → v k = 0
  int : ∀ k, Integrable (v k)
  left : ∀ u : ℝ, ∀ᶠ z in 𝓝[<] u, ∀ k, v k z = v k u
  right : ∀ u : ℝ, ∃ c : ℕ → ℝ, ∀ᶠ z in 𝓝[>] u, ∀ k, v k z = c k
  covar : ∀ T : ℝ, 0 < T → ∀ k (s t : U), s ≤ t →
    cov[X,inc k s t;noiseLaw T] = T * ∫ z in Ioc (s:ℝ) t, v k z

def Cyl (X : RV) := ∃ d v, Drive d X v

variable {d e : ℕ} {X Y : RV} {v w : Control}

namespace Drive

theorem zero (d : ℕ) : Drive d 0 0 where
  linear := LinearNoise.zero
  off _ _ := rfl
  int _ := integrable_zero ..
  left _ := Eventually.of_forall fun _ _ => rfl
  right _ := ⟨0,Eventually.of_forall fun _ _ => rfl⟩
  covar _ _ _ _ _ _ := by simp [covariance_zero_left]

theorem mono (h : Drive d X v) (hde : d ≤ e) : Drive e X v :=
  { h with off := fun k hk => h.off k (hde.trans hk) }

theorem add (h : Drive d X v) (g : Drive d Y w) : Drive d (X+Y) (v+w) where
  linear := h.linear.add g.linear
  off k hk := by simp [h.off k hk,g.off k hk]
  int k := (h.int k).add (g.int k)
  left t := by
    filter_upwards [h.left t,g.left t] with s hs ht
    exact fun k => congrArg₂ (·+·) (hs k) (ht k)
  right t := by
    obtain ⟨p,hp⟩ := h.right t
    obtain ⟨q,hq⟩ := g.right t
    refine ⟨p+q,?_⟩
    filter_upwards [hp,hq] with s hs ht
    exact fun k => congrArg₂ (·+·) (hs k) (ht k)
  covar T hT k s t hst := by
    simp only [Pi.add_apply]
    rw [covariance_add_left (h.linear.mem T) (g.linear.mem T) (inc_mem ..),
      h.covar T hT _ _ _ hst,g.covar T hT _ _ _ hst,
      integral_add (h.int k).integrableOn (g.int k).integrableOn,mul_add]

theorem smul (h : Drive d X v) (c : ℝ) : Drive d (c • X) (c • v) where
  linear := h.linear.smul c
  off k hk := by simp [h.off k hk]
  int k := (h.int k).smul c
  left t := by
    filter_upwards [h.left t] with s hs
    exact fun k => congrArg (c * ·) (hs k)
  right t := by
    obtain ⟨p,hp⟩ := h.right t
    refine ⟨c • p,?_⟩
    filter_upwards [hp] with s hs
    exact fun k => congrArg (c * ·) (hs k)
  covar T hT k s t hst := by
    simp only [Pi.smul_apply,smul_eq_mul,covariance_smul_left,h.covar T hT k s t hst,integral_const_mul]
    ring

theorem sub (h : Drive d X v) (g : Drive d Y w) : Drive d (X-Y) (v-w) := by
  simpa [sub_eq_add_neg] using h.add (g.smul (-1))

end Drive

def pulse (p : Coord) (k : ℕ) (z : ℝ) :=
  if k = p.1 then (cut p.2).indicator (fun _ => (1:ℝ)) z else 0

theorem pulse_int (p : Coord) (k : ℕ) (s t : U) (hst : s ≤ t) :
    ∫ z in Ioc (s:ℝ) t, pulse p k z =
      if k = p.1 then min (t:ℝ) p.2 - min (s:ℝ) p.2 else 0 := by
  have hs := s.property.1
  have hst' := Subtype.coe_le_coe.mpr hst
  unfold pulse
  split_ifs
  · rw [cut,setIntegral_indicator measurableSet_Ioc,Ioc_inter_Ioc,max_eq_left hs,
      setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ioc]
    rcases le_total (s:ℝ) p.2 with h|h
    · rw [min_eq_left h,max_eq_left (sub_nonneg.mpr (le_min hst' h))]
    rw [min_eq_right (h.trans hst'),min_eq_right h,sub_self,max_eq_right (sub_nonpos.mpr h)]
  exact integral_zero _ _

theorem drive_W (p : Coord) : Drive (p.1+1) (W p) (pulse p) where
  linear := LinearNoise.coord _
  off k hk := by funext z;simp [pulse,show k ≠ p.1 by omega]
  int k := by
    unfold pulse
    split_ifs
    · exact IntegrableOn.integrable_indicator
        (integrableOn_const (by rw [cut,Real.volume_Ioc];simp)) measurableSet_Ioc
    exact integrable_zero ..
  left u := by
    have h (c : ℝ) : ∀ᶠ z in 𝓝[<] u, z ≤ c ↔ u ≤ c := by
      rcases le_or_gt u c with h|h
      · filter_upwards [self_mem_nhdsWithin] with z hz
        have hz : z < u := hz
        simp [hz.le.trans h,h]
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with z hz
      simp [not_le.mpr (show c < z from hz),not_le.mpr h]
    filter_upwards [h 0,h p.2] with z h0 h1
    have he : z ∈ cut p.2 ↔ u ∈ cut p.2 := by
      simp only [cut,mem_Ioc,← not_le,h0,h1]
    intro k
    unfold pulse
    by_cases h1 : z ∈ cut p.2
    · simp only [indicator_of_mem h1,indicator_of_mem (he.mp h1)]
    simp only [indicator_of_notMem h1,indicator_of_notMem (mt he.mpr h1)]
  right u := by
    have h (c : ℝ) : ∀ᶠ z in 𝓝[>] u, z ≤ c ↔ u < c := by
      rcases lt_or_ge u c with h|h
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with z hz
        simp [(show z < c from hz).le,h]
      filter_upwards [self_mem_nhdsWithin] with z hz
      simp [not_le.mpr (h.trans_lt (show u < z from hz)),not_lt.mpr h]
    refine ⟨fun k => if k = p.1 ∧ 0 ≤ u ∧ u < p.2 then 1 else 0,?_⟩
    filter_upwards [h 0,h p.2] with z h0 h1
    intro k
    simp only [pulse,indicator,cut,mem_Ioc,show 0 < z ↔ 0 ≤ u by simpa using not_congr h0,h1]
    split_ifs <;> simp_all
  covar T hT k s t hst := by
    rw [covariance_comm,pulse_int p k _ _ hst]
    change cov[fun ω => W (k,t) ω - W (k,s) ω,W p;noiseLaw T] = _
    rw [covariance_fun_sub_left (W_mem ..) (W_mem ..) (W_mem ..),cov_W,cov_W,
      Real.coe_toNNReal _ hT.le]
    split_ifs <;> ring

namespace Cyl

theorem zero : Cyl 0 := ⟨0,0,Drive.zero 0⟩
theorem coord (p : Coord) : Cyl (W p) := ⟨_,_,drive_W p⟩
theorem linear (h : Cyl X) : LinearNoise X := by obtain ⟨_,_,h⟩ := h; exact h.linear
theorem add (h : Cyl X) (g : Cyl Y) : Cyl (X+Y) := by
  obtain ⟨d,v,h⟩ := h
  obtain ⟨e,w,g⟩ := g
  exact ⟨max d e,_,(h.mono (le_max_left ..)).add (g.mono (le_max_right ..))⟩
theorem smul (h : Cyl X) (c : ℝ) : Cyl (c • X) := by
  obtain ⟨d,v,h⟩ := h
  exact ⟨d,_,h.smul c⟩
theorem sub (h : Cyl X) (g : Cyl Y) : Cyl (X-Y) := by
  simpa [sub_eq_add_neg] using h.add (g.smul (-1))

end Cyl
end KPZJT.Robin
