import KPZJT.Proofs.NoiseDense
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] {μ : Measure Ω} {X : ι → RV} {Y : RV}

theorem poly_bd (X : ι → RV) (z : ι → ℂ) (ω : Ω) :
    ‖polynomial X z ω‖ ≤ ∑ i, ‖z i‖ := by
  apply (norm_sum_le _ _).trans
  simp

theorem poly_meas (h : ∀ i, Cyl (X i)) (z : ι → ℂ) : Measurable (polynomial X z) :=
  Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (phase_meas.comp (h i).linear.meas)

theorem neg_est (y : ℝ) (p : ℂ) :
    ‖p‖^2*y + (1/2:ℝ)*max (-y) 0 ≤ |y| * ‖p-(if y < 0 then 1 else 0)‖^2 := by
  by_cases h : y < 0
  · rw [if_pos h,max_eq_left (neg_nonneg.mpr h.le),abs_of_neg h]
    have he : 1/2 ≤ ‖p‖^2+‖p-1‖^2 := by
      have hh := norm_sub_le p (p-1)
      rw [sub_sub_cancel,norm_one] at hh
      nlinarith [sq_nonneg (‖p‖-‖p-1‖)]
    nlinarith only [mul_le_mul_of_nonneg_right he (neg_nonneg.mpr h.le)]
  have h' := not_lt.mp h
  rw [if_neg h,max_eq_right (neg_nonpos.mpr h'),abs_of_nonneg h',sub_zero]
  exact le_of_eq (by ring)

def negative (Y : RV) (ω : Ω) : ℂ := if Y ω < 0 then 1 else 0

theorem negative_meas (hy : Measurable Y) : Measurable (negative Y) :=
  Measurable.ite (measurableSet_lt hy measurable_const) measurable_const measurable_const

def absLaw (μ : Measure Ω) (Y : RV) := μ.withDensity (fun ω => ENNReal.ofReal |Y ω|)

theorem absLaw_eq (hy : Measurable Y) (g : Ω → ℝ) :
    ∫ ω, g ω ∂absLaw μ Y = ∫ ω, |Y ω| * g ω ∂μ := by
  rw [absLaw,integral_withDensity_eq_integral_toReal_smul (show Measurable (fun ω => |Y ω|) from continuous_abs.measurable.comp hy).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul]

theorem poly_est (hx : ∀ i, Cyl (X i)) (z : ι → ℂ) (hm : Measurable Y)
    (hy : Integrable Y μ) (hp : 0 ≤ ∫ ω, ‖polynomial X z ω‖^2 * Y ω ∂μ) :
    (1/2:ℝ) * (∫ ω, max (-Y ω) 0 ∂μ) ≤
      ∫ ω, ‖polynomial X z ω - negative Y ω‖^2 ∂absLaw μ Y := by
  let A := ∑ i, ‖z i‖
  have hi : Integrable (fun ω => ‖polynomial X z ω‖^2*Y ω) μ := by
    apply (hy.norm.const_mul (A^2)).mono' ((((poly_meas hx z).norm.pow_const 2).mul hm).aestronglyMeasurable)
    filter_upwards with ω
    rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (poly_bd ..) _) (norm_nonneg _)
  have hj : Integrable (fun ω => |Y ω| * ‖polynomial X z ω - negative Y ω‖^2) μ := by
    apply (hy.abs.mul_const ((A+1)^2)).mono' (((continuous_abs.measurable.comp hm).mul
      (((poly_meas hx z).sub (negative_meas hm)).norm.pow_const 2)).aestronglyMeasurable)
    filter_upwards with ω
    simp only [Pi.mul_apply,Function.comp_apply,Pi.sub_apply]
    rw [Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (poly_bd ..) (by unfold negative;split <;> simp))) 2
  rw [absLaw_eq hm]
  have h := integral_mono (hi.add (hy.neg_part.const_mul (1/2))) hj
    (fun ω => neg_est (Y ω) (polynomial X z ω))
  rw [integral_add' hi (hy.neg_part.const_mul (1/2)),integral_const_mul] at h
  exact (le_add_of_nonneg_left hp).trans h

theorem positive_of_quad (hm : Measurable Y) (hy : Integrable Y μ)
    (hp : ∀ (ι : Type) [Fintype ι] (X : ι → RV) (z : ι → ℂ), (∀ i, Cyl (X i)) →
      0 ≤ ∫ ω, ‖polynomial X z ω‖^2 * Y ω ∂μ) : ∀ᵐ ω ∂μ, 0 ≤ Y ω := by
  let ν := absLaw μ Y
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hy.abs.hasFiniteIntegral
  have hi : MemLp (negative Y) 2 ν :=
    (memLp_const (1:ℝ)).mono' (negative_meas hm).aestronglyMeasurable
      (ae_of_all _ fun ω => by unfold negative; split <;> simp)
  let F := hi.toLp _
  have he : F ∈ (trig ν).topologicalClosure := by rw [trig_dense];exact Submodule.mem_top
  obtain ⟨g,hg,hl⟩ := mem_closure_iff_seq_limit.mp he
  have hle (n : ℕ) : (1/2:ℝ)*(∫ ω, max (-Y ω) 0 ∂μ) ≤ ‖g n-F‖^2 := by
    obtain ⟨ι,fi,X,z,hx,he⟩ := hg n
    refine (poly_est hx z hm hy (hp ι X z hx)).trans_eq ?_
    rw [Lp.norm_def,toReal_eLpNorm]
    have H := lp_pow (by decide : 2 ≠ 0) (Lp.aestronglyMeasurable (g n-F))
    rw [Nat.cast_ofNat] at H
    rw [H]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (g n) F,hi.coeFn_toLp,he] with ω h1 h2 h3
    rw [h1,Pi.sub_apply,h3,h2]
  have hz : (1/2:ℝ)*(∫ ω, max (-Y ω) 0 ∂μ) ≤ 0 := by
    simpa using ge_of_tendsto ((tendsto_iff_norm_sub_tendsto_zero.mp hl).pow 2)
      (Eventually.of_forall hle)
  have hnn (ω : Ω) : 0 ≤ max (-Y ω) 0 := le_max_right .. 
  have h0 : (∫ ω, max (-Y ω) 0 ∂μ) = 0 := by linarith [integral_nonneg (μ := μ) hnn]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hnn) hy.neg_part).mp h0] with ω hw
  exact neg_nonpos.mp ((le_max_left ..).trans_eq hw)


open TopologicalSpace

variable {L T a b : ℝ} {f : Profile} {Z : SHEField}

theorem posTime_mul (hT : 0 < T) (s : U) : posTime T (T*s) = s := by
  apply Subtype.ext
  rw [posTime_val hT ⟨mul_nonneg hT.le s.2.1,mul_le_of_le_one_right hT.le s.2.2⟩,
    mul_div_cancel_left₀ _ hT.ne']

theorem Stable.nonneg (h : Stable L a b T f Z) (hL : 0 < L) (hT : 0 < T)
    (hf : ∀ x, 0 ≤ f x) : ∀ᵐ ω ∂noiseLaw T, ∀ s x, 0 ≤ Z ω s x := by
  have hn (p : U × U) : ∀ᵐ ω ∂noiseLaw T, 0 ≤ (Z ω).uncurry p := by
    refine positive_of_quad ((ContinuousMap.measurable_eval p.2).comp
      ((ContinuousMap.measurable_eval p.1).comp h.1.1)) (h.1.int ..) ?_
    intro ι fi X z hx
    have H := h.quadratic hL hT hf X z hx (t := T*p.1)
      ⟨mul_nonneg hT.le p.1.2.1,mul_le_of_le_one_right hT.le p.1.2.2⟩ p.2
    rw [posTime_mul hT] at H
    exact H
  filter_upwards [ae_all_iff.mpr (fun n => hn (denseSeq (U × U) n))] with ω hw
  intro s x
  exact (denseRange_denseSeq (U × U)).induction_on (s,x)
    (p := fun p => 0 ≤ (Z ω).uncurry p)
    (isClosed_le continuous_const (Z ω).uncurry.continuous) hw

end KPZJT.Robin
