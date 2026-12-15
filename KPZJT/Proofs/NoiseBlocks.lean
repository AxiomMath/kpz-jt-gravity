import KPZJT.Proofs.NoiseSlice
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


variable {T R S s t u v : ℝ} {X Y : RV} {c : ℕ → ℝ}

theorem clip_diff (x : ℝ) (hu : u ∈ Icc 0 R) (hv : v ∈ Icc 0 R) :
    min (max 0 (min R x)) v - min (max 0 (min R x)) u = min x v - min x u := by
  rcases le_total x 0 with h|h
  · rw [max_eq_left ((min_le_right _ _).trans h),min_eq_left hv.1,min_eq_left hu.1,
      min_eq_left (h.trans hv.1),min_eq_left (h.trans hu.1),sub_self,sub_self]
  rw [max_eq_right (le_min (hu.1.trans hu.2) h)]
  rcases le_total R x with g|g
  · rw [min_eq_left g,min_eq_right hv.2,min_eq_right hu.2,min_eq_right (hv.2.trans g),
      min_eq_right (hu.2.trans g)]
  rw [min_eq_right g]

theorem insert_cov (hT : 0 < T) (hR : 0 < R) (hs : 0 ≤ s) (he : s+R ≤ T)
    (hu : u ∈ Icc s (s+R)) (hv : v ∈ Icc s (s+R)) (hx : Cyl X) (k : ℕ) :
    cov[X,inc k (posTime T u) (posTime T v);noiseLaw T] =
    cov[X ∘ insertBlock T s R,inc k (posTime R (u-s)) (posTime R (v-s));noiseLaw R] := by
  refine cov_lift (insert_cyl T s R) (inc_mem ..) (inc_mem ..) (fun p => ?_) hx
  have hu' : u-s ∈ Icc 0 R := ⟨sub_nonneg.mpr hu.1,by linarith [hu.2]⟩
  have hv' : v-s ∈ Icc 0 R := ⟨sub_nonneg.mpr hv.1,by linarith [hv.2]⟩
  change _ = cov[W (p.1,posTime R (T*p.2-s)),_;noiseLaw R]
  rw [cov_step hT p k ⟨hs.trans hu.1,hu.2.trans he⟩ ⟨hs.trans hv.1,hv.2.trans he⟩,
    cov_step hR _ k hu' hv']
  dsimp only
  rw [physical_clip hR,clip_diff _ hu' hv']
  split <;> simp [min_sub_sub_right] <;> ring

theorem reverse_cov (hT : 0 < T) (hR : 0 < R) (ht : t ≤ T) (he : R ≤ t)
    (hu : u ∈ Icc (t-R) t) (hv : v ∈ Icc (t-R) t) (hx : Cyl X) (k : ℕ) :
    cov[X,inc k (posTime T u) (posTime T v);noiseLaw T] =
    cov[X ∘ reverseBlock T t R,inc k (posTime R (t-v)) (posTime R (t-u));noiseLaw R] := by
  refine cov_lift (reverse_cyl T t R) (inc_mem ..) (inc_mem ..) (fun p => ?_) hx
  have hu' : t-u ∈ Icc 0 R := ⟨sub_nonneg.mpr hu.2,by linarith [hu.1]⟩
  have hv' : t-v ∈ Icc 0 R := ⟨sub_nonneg.mpr hv.2,by linarith [hv.1]⟩
  change _ = cov[W (p.1,1) - W (p.1,posTime R (t-T*p.2)),_;noiseLaw R]
  rw [cov_step hT p k ⟨(sub_nonneg.mpr he).trans hu.1,hu.2.trans ht⟩
      ⟨(sub_nonneg.mpr he).trans hv.1,hv.2.trans ht⟩,
    covariance_sub_left (W_mem ..) (W_mem ..) (inc_mem ..),
    cov_step hR _ k hv' hu',cov_step hR _ k hv' hu']
  dsimp only
  rw [physical_clip hR,clip_diff _ hv' hu',show ((1:U):ℝ)=1 from rfl,mul_one,
    min_eq_right hu'.2,min_eq_right hv'.2]
  split
  · simp only [min_def]
    split_ifs <;> linarith
  simp

theorem leftSlope.block (h : leftSlope T X u c) (hx : Cyl X)
    (hT : 0 < T) (hR : 0 < R) (hs : 0 ≤ s) (he : s+R ≤ T) (hu : u ∈ Ioc s (s+R)) :
    leftSlope R (X ∘ insertBlock T s R) (u-s) c := by
  filter_upwards [h,Ioo_mem_nhdsGT (sub_pos.mpr hu.1)] with δ hδ hd
  intro k
  rw [show u-s-δ=u-δ-s by ring,← insert_cov hT hR hs he
    ⟨by linarith [hd.2],(sub_le_self _ hd.1.le).trans hu.2⟩ ⟨hu.1.le,hu.2⟩ hx]
  exact hδ k

theorem leftSlope.reverse (h : leftSlope T X u c) (hx : Cyl X)
    (hT : 0 < T) (hR : 0 < R) (ht : t ≤ T) (he : R ≤ t) (hu : u ∈ Ioc (t-R) t) :
    rightSlope R (X ∘ reverseBlock T t R) (t-u) c := by
  filter_upwards [h,Ioo_mem_nhdsGT (sub_pos.mpr hu.1)] with δ hδ hd
  intro k
  rw [show t-u+δ=t-(u-δ) by ring,← reverse_cov hT hR ht he
    ⟨by linarith [hd.2],(sub_le_self _ hd.1.le).trans hu.2⟩ ⟨hu.1.le,hu.2⟩ hx]
  exact hδ k

end KPZJT.Robin
