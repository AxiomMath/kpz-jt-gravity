import KPZJT.Proofs.NoiseAverage
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

open Complex (I)

variable {T L a b t u : ℝ} {X : RV} {d : ℕ} {v : Control} {c : ℕ → ℝ} {F : Wave}

def posTime (T t : ℝ) := clamp (t/T)

theorem posTime_val (hT : 0 < T) (ht : t ∈ Icc 0 T) : (posTime T t : ℝ) = t/T :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (show t/T ∈ Icc (0:ℝ) 1 from
    ⟨div_nonneg ht.1 hT.le,(div_le_one hT).mpr ht.2⟩))

theorem posTime_zero (T : ℝ) : posTime T 0 = 0 := by simp [posTime,clamp,Geometry.clampUnit]

theorem posTime_end (hT : 0 < T) : posTime T T = 1 := by
  apply Subtype.ext
  rw [posTime_val hT ⟨hT.le,le_rfl⟩,div_self hT.ne']
  rfl

def leftSlope (T : ℝ) (X : RV) (t : ℝ) (c : ℕ → ℝ) :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ k,
    cov[X,inc k (posTime T (t-h)) (posTime T t);noiseLaw T] = h*c k

def rightSlope (T : ℝ) (X : RV) (t : ℝ) (c : ℕ → ℝ) :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ k,
    cov[X,inc k (posTime T t) (posTime T (t+h));noiseLaw T] = h*c k

theorem leftSlope_unique {c' : ℕ → ℝ} (hc : leftSlope T X t c) (hc' : leftSlope T X t c') :
    c = c' := by
  obtain ⟨h,h1,h2,h3⟩ := (hc.and (hc'.and self_mem_nhdsWithin)).exists
  exact funext fun k => mul_left_cancel₀ (ne_of_gt (show 0 < h from h3)) ((h1 k).symm.trans (h2 k))

theorem rightSlope_unique {c' : ℕ → ℝ} (hc : rightSlope T X t c) (hc' : rightSlope T X t c') :
    c = c' := by
  obtain ⟨h,h1,h2,h3⟩ := (hc.and (hc'.and self_mem_nhdsWithin)).exists
  exact funext fun k => mul_left_cancel₀ (ne_of_gt (show 0 < h from h3)) ((h1 k).symm.trans (h2 k))

theorem Drive.rate (hv : Drive d X v) (hT : 0 < T) (k : ℕ)
    (ht : 0 ≤ t) (htu : t < u) (hu : u ≤ T)
    (h : ∀ z ∈ Ioo (t/T) (u/T), v k z = c k) :
    cov[X,inc k (posTime T t) (posTime T u);noiseLaw T] = (u-t)*c k := by
  have ht' := posTime_val hT ⟨ht,htu.le.trans hu⟩
  have hu' := posTime_val hT ⟨ht.trans htu.le,hu⟩
  have htu' := div_lt_div_of_pos_right htu hT
  have hm : posTime T t ≤ posTime T u := Subtype.coe_le_coe.mp (by rw [ht',hu'];exact htu'.le)
  rw [hv.covar _ hT k _ _ hm,ht',hu',integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo (show EqOn (v k) (fun _ => c k) _ from h),
    setIntegral_const,smul_eq_mul,Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr htu'.le)]
  field_simp

def localLeft (T : ℝ) (v : Control) (t : ℝ) (c : ℕ → ℝ) :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), 0 ≤ t-h ∧ t-h < t ∧ t ≤ T ∧
    ∀ z ∈ Ioo ((t-h)/T) (t/T), ∀ k, v k z = c k

def localRight (T : ℝ) (v : Control) (t : ℝ) (c : ℕ → ℝ) :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), 0 ≤ t ∧ t < t+h ∧ t+h ≤ T ∧
    ∀ z ∈ Ioo (t/T) ((t+h)/T), ∀ k, v k z = c k

theorem Drive.local_left (hv : Drive d X v) (hT : 0 < T) (ht : t ∈ Ioc 0 T) :
    localLeft T v t (fun k => v k (t/T)) := by
  obtain ⟨w,hw,h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hv.left (t/T))
  have hw' := (lt_div_iff₀ hT).mp (show w < t/T from hw)
  filter_upwards [Ioo_mem_nhdsGT ht.1,Ioo_mem_nhdsGT (sub_pos.mpr hw')] with δ hδ hδ'
  refine ⟨sub_nonneg.mpr hδ.2.le,sub_lt_self _ hδ.1,ht.2,fun z hz => h ⟨?_,hz.2⟩⟩
  exact lt_trans ((lt_div_iff₀ hT).mpr (by linarith [hδ'.2])) hz.1

theorem Drive.local_right (hv : Drive d X v) (hT : 0 < T) (ht : t ∈ Ico 0 T) :
    ∃ c, localRight T v t c := by
  obtain ⟨c,hc⟩ := hv.right (t/T)
  obtain ⟨w,hw,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hc
  have hw' := (div_lt_iff₀ hT).mp (show t/T < w from hw)
  refine ⟨c,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.2),Ioo_mem_nhdsGT (sub_pos.mpr hw')] with δ hδ hδ'
  refine ⟨ht.1,lt_add_of_pos_right _ hδ.1,by linarith [hδ.2],fun z hz => h ⟨hz.1,?_⟩⟩
  exact lt_trans hz.2 ((div_lt_iff₀ hT).mpr (by linarith [hδ'.2]))

theorem localLeft.slope (h : localLeft T v t c) (hv : Drive d X v) (hT : 0 < T) :
    leftSlope T X t c := by
  filter_upwards [h] with δ hδ
  intro k
  simpa only [sub_sub_cancel] using hv.rate hT k hδ.1 hδ.2.1 hδ.2.2.1
    (c := c) (fun z hz => hδ.2.2.2 z hz k)

theorem localRight.slope (h : localRight T v t c) (hv : Drive d X v) (hT : 0 < T) :
    rightSlope T X t c := by
  filter_upwards [h] with δ hδ
  intro k
  simpa only [add_sub_cancel_left] using hv.rate hT k hδ.1 hδ.2.1 hδ.2.2.1
    (c := c) (fun z hz => hδ.2.2.2 z hz k)

theorem local_off {p q : ℝ} (hp : p < q) (hv : Drive d X v)
    (h : ∀ z ∈ Ioo p q, ∀ k, v k z = c k) : ∀ k, d ≤ k → c k = 0 := by
  obtain ⟨z,hz⟩ := exists_between hp
  intro k hk
  rw [← h z hz k,hv.off k hk]
  rfl

end KPZJT.Robin
