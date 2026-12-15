import KPZJT.Proofs.NoiseTime
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

def Signal (T : ℝ) := {p : U × (ℕ → U → H T) //
  (∀ k, Continuous (p.2 k)) ∧ ∀ k, Timed p.1 (p.2 k)}
  
variable {T : ℝ}

structure Ortho (T : ℝ) (A : ℕ → H T) (B : ℕ → ℝ → H T) : Prop where
  meas : ∀ k, StronglyMeasurable (B k)
  orth : ∀ k l, k ≠ l → inner ℝ (A k) (A l) = 0
  norm : ∀ k, ‖A k‖^2 = T * ∫ t, ‖B k t‖^2

namespace Signal

def r (F : Signal T) : U := F.val.1
def coeff (F : Signal T) := F.val.2
theorem cont (F : Signal T) (k : ℕ) : Continuous (F.coeff k) := F.property.1 k
theorem timed (F : Signal T) (k : ℕ) : Timed F.r (F.coeff k) := F.property.2 k

def data (F : Signal T) (k : ℕ) := (cut F.r).indicator (F.coeff k ∘ clamp)

def out (F : Signal T) (k : ℕ) := integralW k F.r (F.coeff k)

theorem strong (F : Signal T) (k : ℕ) : StronglyMeasurable (F.data k) :=
  ((F.cont k).comp continuous_projIcc).stronglyMeasurable.indicator measurableSet_Ioc

theorem cross_int (F G : Signal T) (k l : ℕ) :
    Integrable (fun x => inner ℝ (F.data k x) (G.data l x)) volume := by
  let h (x : ℝ) := inner ℝ (F.coeff k (clamp x)) (G.coeff l (clamp x))
  have hc : Continuous h := ((F.cont k).comp continuous_projIcc).inner
    ((G.cont l).comp continuous_projIcc)
  have hi : IntegrableOn h (cut F.r ∩ cut G.r) volume :=
    (hc.continuousOn.integrableOn_compact (isCompact_Icc (a := (0:ℝ)) (b := F.r))).mono_set
      (fun _ h => Ioc_subset_Icc_self h.1)
  apply (hi.integrable_indicator (measurableSet_Ioc.inter measurableSet_Ioc)).congr
  filter_upwards with x
  by_cases hf : x ∈ cut F.r <;> by_cases hg : x ∈ cut G.r <;> simp [data,hf,hg,h]

theorem cross_eq (F G : Signal T) (hT : 0 ≤ T) (k l : ℕ) :
    inner ℝ (F.out k) (G.out l) = (if k = l then T else 0) *
      ∫ x, inner ℝ (F.data k x) (G.data l x) := by
  rw [out,out,integralW_inner hT k l (F.cont k) (G.cont l) (F.timed k) (G.timed l),
    intervalIntegral.integral_of_le (le_min F.r.property.1 G.r.property.1),
    ← integral_indicator measurableSet_Ioc]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  have he : Ioc (0:ℝ) (min (F.r:ℝ) G.r) = cut F.r ∩ cut G.r := by simp [cut,Ioc_inter_Ioc]
  rw [he]
  by_cases hf : x ∈ cut F.r <;> by_cases hg : x ∈ cut G.r <;> simp [data,hf,hg]

theorem orth (F G : Signal T) (hT : 0 ≤ T) {k l : ℕ} (h : k ≠ l) :
    inner ℝ (F.out k) (G.out l) = 0 := by rw [F.cross_eq G hT,ite_eq_right h,zero_mul]

theorem clean (F : Signal T) (hT : 0 ≤ T) : Ortho T F.out F.data where
  meas := F.strong
  orth _ _ := F.orth F hT
  norm k := by simpa only [ite_true,real_inner_self_eq_norm_sq] using F.cross_eq F hT k k

theorem sub_linearity {f g h : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hh : Integrable h) (T : ℝ) :
    T * (∫ x, f x) - 2 * (T * ∫ x, h x) + T * (∫ x, g x) =
    T * ∫ x, f x - 2 * h x + g x := by
  rw [integral_add (f := fun x => f x - 2*h x) (hf.sub (hh.const_mul 2)) hg,
    integral_sub hf (hh.const_mul 2),integral_const_mul 2 h]
  ring

theorem sub_iso {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (f g : ℝ → E)
    (hx : ‖x‖^2 = T * ∫ t, ‖f t‖^2) (hy : ‖y‖^2 = T * ∫ t, ‖g t‖^2)
    (hxy : inner ℝ x y = T * ∫ t, inner ℝ (f t) (g t))
    (hf : Integrable (fun t => inner ℝ (f t) (f t)))
    (hg : Integrable (fun t => inner ℝ (g t) (g t)))
    (hfg : Integrable (fun t => inner ℝ (f t) (g t))) :
    ‖x-y‖^2 = T * ∫ t, ‖f t-g t‖^2 := by
  simp only [real_inner_self_eq_norm_sq] at hf hg
  simp_rw [norm_sub_sq_real]
  rw [hx,hy,hxy]
  exact sub_linearity hf hg hfg T

theorem sub (F G : Signal T) (hT : 0 ≤ T) :
    Ortho T (fun k => F.out k - G.out k) (fun k x => F.data k x - G.data k x) where
  meas k := (F.strong k).sub (G.strong k)
  orth k l h := by
    simp only [inner_sub_left,inner_sub_right,orth _ _ hT h,sub_zero]
  norm k := sub_iso _ _ (F.data k) (G.data k) ((F.clean hT).norm k)
    ((G.clean hT).norm k) (by simpa only [ite_true] using F.cross_eq G hT k k)
    (F.cross_int F k k) (G.cross_int G k k) (F.cross_int G k k)

end Signal

namespace Ortho
variable {A : ℕ → H T} {B : ℕ → ℝ → H T}

theorem fin_norm (h : Ortho T A B) (I : Finset ℕ) :
    ‖∑ i ∈ I, A i‖^2 = ∑ i ∈ I, ‖A i‖^2 := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum,Finset.sum_eq_single_of_mem i hi (fun j _ hji => h.orth i j hji.symm),
    real_inner_self_eq_norm_sq]

theorem summable (h : Ortho T A B) (hs : Summable (fun k => ‖A k‖^2)) : Summable A := by
  rw [summable_iff_vanishing] at hs ⊢
  intro S hS
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hS
  obtain ⟨I,hI⟩ := hs (Iio (ε^2)) (Iio_mem_nhds (by positivity))
  refine ⟨I,fun J hj => he ?_⟩
  rw [Metric.mem_ball,dist_zero_right,← sq_lt_sq₀ (norm_nonneg _) hε.le,h.fin_norm]
  exact hI J hj

theorem sum_eq (h : Ortho T A B) {e : ℝ → ℝ} (he : Integrable e)
    (hs : ∀ᵐ t, HasSum (fun k => ‖B k t‖^2) (e t)) :
    Summable A ∧ ‖∑' k, A k‖^2 = T * ∫ t, e t := by
  have hi : Integrable (fun t => ∑' k, ‖B k t‖^2) := he.congr (hs.mono fun t ht => ht.tsum_eq.symm)
  have H := hasSum_integral_of_dominated_convergence (fun k t => ‖B k t‖^2)
    (fun k => ((h.meas k).norm.pow 2).aestronglyMeasurable)
    (fun k => ae_of_all _ fun t => (Real.norm_of_nonneg (sq_nonneg _)).le)
    (hs.mono fun _ ht => ht.summable) hi hs
  have H' : HasSum (fun k => ‖A k‖^2) (T * ∫ t, e t) := by
    simp_rw [h.norm]
    exact H.mul_left _
  have ha := h.summable H'.summable
  refine ⟨ha,tendsto_nhds_unique (ha.hasSum.norm.pow 2) ?_⟩
  simp only [h.fin_norm]
  exact H'

end Ortho
end KPZJT.Robin
