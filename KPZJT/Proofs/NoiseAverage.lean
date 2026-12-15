import KPZJT.Proofs.NoiseVolterra
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin
open Complex (I)


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem average_est {s t ε : ℝ} (hst : s < t) {g : ℝ → E} (hg : IntegrableOn g (Ioc s t))
    (x : E) (h : ∀ z ∈ Ioo s t, dist (g z) x ≤ ε) :
    dist ((t-s)⁻¹ • ∫ z in Ioc s t, g z) x ≤ ε := by
  have hm : volume (Ioc s t) < ∞ := by rw [Real.volume_Ioc];simp
  have hp := sub_pos.mpr hst
  have he : (t-s)⁻¹ • (∫ z in Ioc s t, g z - x) =
      ((t-s)⁻¹ • ∫ z in Ioc s t, g z) - x := by
    rw [integral_sub hg (integrableOn_const hm.ne),setIntegral_const,Real.volume_real_Ioc,
      max_eq_left hp.le,smul_sub,inv_smul_smul₀ hp.ne']
  rw [dist_eq_norm_sub,← he,norm_smul,Real.norm_of_nonneg (by positivity),integral_Ioc_eq_integral_Ioo,
    inv_mul_le_iff₀ hp]
  have hi : volume (Ioo s t) < ∞ := by rw [Real.volume_Ioo];simp
  apply le_trans (norm_setIntegral_le_of_norm_le_const hi
    (fun z hz => (dist_eq_norm_sub _ _).symm.trans_le (h z hz)))
  rw [Real.volume_real_Ioo,max_eq_left hp.le,mul_comm]

theorem average_limit {ι : Type*} {l : Filter ι} {p q : ι → ℝ} {t : ℝ}
    (hp : Tendsto p l (𝓝 t)) (hq : Tendsto q l (𝓝 t)) (h : ∀ᶠ i in l, p i < q i)
    {g : ℝ → ℝ → E} (hg : Continuous (Function.uncurry g)) :
    Tendsto (fun i => (q i-p i)⁻¹ • ∫ z in Ioc (p i) (q i), g (q i) z) l (𝓝 (g t t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuous_iff.mp hg (t,t) (ε/2) (by positivity)
  filter_upwards [h,(Metric.tendsto_nhds.mp hp δ hδ),(Metric.tendsto_nhds.mp hq δ hδ)]
    with i hi hp' hq'
  have hc : Continuous (g (q i)) := hg.comp (continuous_const.prodMk continuous_id)
  refine lt_of_le_of_lt (average_est hi (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (g t t) ?_) (half_lt_self hε)
  intro z hz
  apply (hd (q i,z) ?_).le
  rw [Prod.dist_eq]
  refine max_lt hq' ?_
  rw [Real.dist_eq,abs_lt] at hp' hq' ⊢
  constructor <;> linarith [hz.1,hz.2]

variable {T L a b t : ℝ} {X : RV} {d : ℕ} {v : Control} {F : Wave}

theorem slice_limit (hL : 0 < L) (a b T : ℝ) (F : Wave) {v : Control} (k : ℕ)
    {ι : Type*} {l : Filter ι} {p q : ι → ℝ} (hp : Tendsto p l (𝓝 t))
    (hq : Tendsto q l (𝓝 t)) (h : ∀ᶠ i in l, p i < q i) {c : ℝ}
    (hv : ∀ᶠ i in l, ∀ z ∈ Ioo (p i) (q i), v k z = c) :
    Tendsto (fun i => (q i-p i)⁻¹ • ∫ z in Ioc (p i) (q i), slice hL a b T v F k (q i) z)
      l (𝓝 (c • forcing L T F k t)) := by
  have hh := average_limit hp hq h (g := fun s z => c • shifted hL a b T F k s z)
    ((shifted_cont hL a b T F k).const_smul c)
  rw [show shifted hL a b T F k t t = forcing L T F k t by simp [shifted]] at hh
  apply hh.congr'
  filter_upwards [hv] with i hi
  rw [integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo (fun z hz => by rw [slice,hi z hz])

def drift (L : ℝ) (c : ℕ → ℝ) (x : U) := ∑' k, c k * tone L k x

theorem drift_eq {c : ℕ → ℝ} (h : ∀ k, d ≤ k → c k = 0) (L : ℝ) (x : U) :
    drift L c x = ∑ k ∈ Finset.range d, c k * tone L k x :=
  tsum_eq_sum (fun k hk => by rw [h k (le_of_not_gt (mt Finset.mem_range.mpr hk)),zero_mul])

def forceSum (L T : ℝ) (d : ℕ) (c : ℕ → ℝ) (F : Wave) (t : ℝ) :=
  ∑ k ∈ Finset.range d, c k • forcing L T F k t

theorem forceSum_apply (L T : ℝ) {c : ℕ → ℝ} (h : ∀ k, d ≤ k → c k = 0)
    (F : Wave) (t : ℝ) (x : U) : forceSum L T d c F t x =
      (I * T * drift L c x) * atTime F t x := by
  simp only [forceSum,ContinuousMap.sum_apply,forcing,harmonic,ContinuousMap.smul_apply,
    ContinuousMap.coe_mk,atTime,ContinuousMap.curry_apply,drift_eq h,
    Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul,Complex.real_smul,smul_eq_mul,Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Formula.limit (h : Formula L a b T d v F) (hL : 0 < L) (hT : 0 < T)
    (hv : Drive d X v) {ι : Type*} {l : Filter ι} {p q : ι → ℝ} (hp : Tendsto p l (𝓝 t))
    (hq : Tendsto q l (𝓝 t)) (hh : ∀ᶠ i in l, 0 ≤ p i ∧ p i < q i ∧ q i ≤ 1) {c : ℕ → ℝ}
    (hc : ∀ᶠ i in l, ∀ z ∈ Ioo (p i) (q i), ∀ k, v k z = c k) :
    Tendsto (fun i => (q i-p i)⁻¹ • (atTime F (q i) -
      evolve hL a b (T*(q i-p i)) (atTime F (p i))))
      l (𝓝 (forceSum L T d c F t)) := by
  have hs (k : ℕ) := slice_limit hL a b T F (v := v) k hp hq
    (hh.mono fun _ hi => hi.2.1) (c := c k) (hc.mono fun _ hi z hz => hi z hz k)
  apply (tendsto_finsetSum (Finset.range d) (fun k _ => hs k)).congr'
  filter_upwards [hh] with i hi
  rw [h.restart hL hT hv hi.1 hi.2.1.le hi.2.2,Finset.smul_sum]

end KPZJT.Robin
