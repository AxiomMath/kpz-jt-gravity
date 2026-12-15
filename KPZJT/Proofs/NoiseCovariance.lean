import KPZJT.Proofs.NoiseTick
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

variable {T : ℝ} {s t r u v : U} {X Y : H T}

theorem inc_zero (hT : 0 ≤ T) (k : ℕ) (hst : s ≤ t) :
    ∫ ω, inc k s t ω ∂noiseLaw T = 0 :=
  (inc_law hT k hst).integral_eq.trans integral_id_gaussianReal

theorem inc_cov (hT : 0 ≤ T) (k l : ℕ) (hut : u ≤ t) (huv : u ≤ v) :
    ∫ ω, inc k u t ω * inc l u v ω ∂noiseLaw T =
      if k = l then T * (min (t:ℝ) v - u) else 0 := by
  have he : cov[inc k u t,inc l u v;noiseLaw T] = ∫ ω, inc k u t ω * inc l u v ω ∂noiseLaw T := by
    simp only [covariance,inc_zero hT _ hut,inc_zero hT _ huv,sub_zero]
  rw [← he]
  change cov[fun ω => W (k,t) ω - W (k,u) ω,fun ω => W (l,v) ω - W (l,u) ω;noiseLaw T] = _
  rw [covariance_fun_sub_fun_sub (W_mem ..) (W_mem ..) (W_mem ..) (W_mem ..)]
  simp only [cov_W, Real.coe_toNNReal _ hT,min_eq_right (Subtype.coe_le_coe.mpr hut),
    min_eq_left (Subtype.coe_le_coe.mpr huv),min_self]
  split <;> ring

theorem past_indep_product {f : RV} (hf : AEStronglyMeasurable[noisePast u] f (noiseLaw T))
    (k l : ℕ) (hut : u ≤ t) (huv : u ≤ v) :
    IndepFun f (fun ω => inc k u t ω * inc l u v ω) (noiseLaw T) := by
  let m (i : Bool) := if i then k else l
  let b (i : Bool) := if i then t else v
  have hb (i : Bool) : u ≤ b i := by cases i; exact huv; exact hut
  have h := indep_incs T (S := pastSet u) m (fun _ => u) b hb (fun _ _ hp _ => hp)
  have hg : Measurable[info (pastSet u)] (hf.mk f) := by
    rw [← past_eq]
    exact hf.stronglyMeasurable_mk.measurable
  have hi : IndepFun (hf.mk f) (fun ω => inc k u t ω * inc l u v ω) (noiseLaw T) :=
    indep_of_indep_of_le_left
      (h.comp measurable_id ((measurable_pi_apply true).mul (measurable_pi_apply false))) hg.comap_le
  exact hi.congr hf.ae_eq_mk.symm EventuallyEq.rfl

theorem inner_H (X Y : H T) : inner ℝ X Y = ∫ ω, X ω * Y ω ∂noiseLaw T := by
  rw [L2.inner_def]
  simp only [Real.inner_apply]

theorem tick_orth (hT : 0 ≤ T) (k : ℕ) (hx : Adapt s X) (hy : Adapt s Y) (hst : s ≤ t) :
    inner ℝ X (tick k s t Y) = 0 := by
  have h : AEStronglyMeasurable[noisePast s] (fun ω => X ω * Y ω) (noiseLaw T) :=
    AEStronglyMeasurable.mul hx hy
  have hi := (past_indep T h.stronglyMeasurable_mk.measurable k le_rfl hst).congr
    h.ae_eq_mk.symm (EventuallyEq.rfl (f := inc k s t))
  rw [inner_H]
  calc
    _ = ∫ ω, (X ω * Y ω) * inc k s t ω ∂noiseLaw T := by
      apply integral_congr_ae
      filter_upwards [tick_ae hy k hst] with ω he
      rw [he,mul_assoc]
    _ = 0 := by
      rw [hi.integral_fun_mul_eq_mul_integral (h.mono (past_full s)) (inc_meas ..).aestronglyMeasurable,
        inc_zero hT k hst,mul_zero]

theorem tick_common (hT : 0 ≤ T) (k l : ℕ) (hx : Adapt u X) (hy : Adapt u Y)
    (hut : u ≤ t) (huv : u ≤ v) :
    inner ℝ (tick k u t X) (tick l u v Y) =
      if k = l then inner ℝ X Y * (T * (min (t:ℝ) v - u)) else 0 := by
  have h : AEStronglyMeasurable[noisePast u] (fun ω => X ω * Y ω) (noiseLaw T) :=
    AEStronglyMeasurable.mul hx hy
  have hi := past_indep_product h k l hut huv
  rw [inner_H,inner_H]
  calc
    _ = ∫ ω, (X ω * Y ω) * (inc k u t ω * inc l u v ω) ∂noiseLaw T := by
      apply integral_congr_ae
      filter_upwards [tick_ae hx k hut,tick_ae hy l huv] with ω h1 h2
      rw [h1,h2]
      ring
    _ = _ := by
      rw [hi.integral_fun_mul_eq_mul_integral (h.mono (past_full u))
        (by fun_prop),inc_cov hT k l hut huv]
      split <;> simp

theorem tick_adapt (hx : Adapt s X) (k : ℕ) (hst : s ≤ t) :
    Adapt t (tick k s t X) :=
  (AEStronglyMeasurable.mul (hx.mono hst)
    (past_inc k hst le_rfl).stronglyMeasurable.aestronglyMeasurable).congr (tick_ae hx k hst).symm

theorem tick_split (hx : Adapt s X) (k : ℕ) (hsu : s ≤ u) (hut : u ≤ t) :
    tick k s t X = tick k s u X + tick k u t X := by
  apply Lp.ext
  filter_upwards [tick_ae hx k (hsu.trans hut),tick_ae hx k hsu,tick_ae (hx.mono hsu) k hut,
    Lp.coeFn_add (tick k s u X) (tick k u t X)] with ω h h1 h2 h3
  simp only [h,h3,Pi.add_apply,h1,h2,inc]
  ring

def overlap (s t u v : U) := max (min (t:ℝ) v - max (s:ℝ) u) 0

theorem tick_inner_le (hT : 0 ≤ T) (k l : ℕ) (hx : Adapt s X) (hy : Adapt u Y)
    (hst : s ≤ t) (huv : u ≤ v) (hsu : s ≤ u) :
    inner ℝ (tick k s t X) (tick l u v Y) =
      if k = l then inner ℝ X Y * (T * overlap s t u v) else 0 := by
  rw [overlap,max_eq_right (Subtype.coe_le_coe.mpr hsu)]
  rcases le_total t u with htu|hut
  · rw [tick_orth hT l ((tick_adapt hx k hst).mono htu) hy huv,
      max_eq_right (sub_nonpos.mpr (le_trans (min_le_left _ _) (Subtype.coe_le_coe.mpr htu)))]
    simp
  rw [tick_split hx k hsu hut,inner_add_left,tick_orth hT l (tick_adapt hx k hsu) hy huv,zero_add,
    tick_common hT k l (hx.mono hsu) hy hut huv,max_eq_left (sub_nonneg.mpr
      (le_min (Subtype.coe_le_coe.mpr hut) (Subtype.coe_le_coe.mpr huv)))]

theorem tick_inner (hT : 0 ≤ T) (k l : ℕ) (hx : Adapt s X) (hy : Adapt u Y)
    (hst : s ≤ t) (huv : u ≤ v) :
    inner ℝ (tick k s t X) (tick l u v Y) =
      if k = l then inner ℝ X Y * (T * overlap s t u v) else 0 := by
  rcases le_total s u with h|h
  · exact tick_inner_le hT k l hx hy hst huv h
  rw [real_inner_comm,tick_inner_le hT l k hy hx huv hst h,real_inner_comm Y X,
    overlap,overlap,min_comm,max_comm (u:ℝ) _]
  by_cases e : k = l
  · simp [e]
  simp [e,Ne.symm e]

end KPZJT.Robin
