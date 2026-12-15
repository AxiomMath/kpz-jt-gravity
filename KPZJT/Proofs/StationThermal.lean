import KPZJT.Proofs.StationGradient
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}


variable {t c : ℝ} {f g : Profile} {μ : Measure Point} [IsFiniteMeasure μ]
    {M G : Profile → Profile} {p : Point}

theorem gen_bound (hL : 0 < L) (a b : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ f g, Gen L a b f g →
      ‖t⁻¹ • (evolve hL a b t f - f)‖ ≤ A * ‖g‖ := by
  obtain ⟨A,hA,ha⟩ := act_bd (E := ℝ) hL a b zero_lt_one
  have hA' := zero_le_one.trans hA
  refine ⟨A,hA,fun t ht f g hg => ?_⟩
  apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ A*‖g‖)).mpr
  intro x
  rw [ContinuousMap.smul_apply,ContinuousMap.sub_apply,hg.evolve_eq hL ht.1,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr ht.1).le,inv_mul_le_iff₀ ht.1]
  refine le_trans (norm_integral_le_of_norm_le_const (C := A*‖g‖) ?_) ?_
  · filter_upwards [aet t] with r hr
    exact ha _ (hr.2.le.trans ht.2) _ _
  rw [dt,measureReal_restrict_apply_univ,Real.volume_real_Ioo,sub_zero,max_eq_left ht.1.le,mul_comm]

theorem overlap_evolve (hL : 0 < L) (a b : ℝ) (ht : 0 < t) (f g : Profile) :
    overlapSpace f (evolve hL a b t g) = overlapSpace (evolve hL a b t f) g := by
  have hk := K_cont hL a b ht
  let F (x y : U) := f x * (K L a b t x y * g y)
  have hc : Continuous (Function.uncurry F) :=
    (f.continuous.comp continuous_fst).mul (hk.mul (g.continuous.comp continuous_snd))
  have hi : Integrable (Function.uncurry F) (volume.prod volume) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [overlapSpace,evolve_apply,act_pos ht,smul_eq_mul,← integral_const_mul,← integral_mul_const]
  refine (integral_integral_swap hi).trans ?_
  apply integral_congr_ae
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [F]
  rw [K_symm hL a b ht]
  ring

def slopeTest (hL : 0 < L) (a b t : ℝ) (f u : Profile) :=
  overlapSpace (t⁻¹ • (evolve hL a b t u-u)) f

theorem slopeTest_eq (hL : 0 < L) (a b : ℝ) (ht : 0 < t) (f u : Profile) :
    slopeTest hL a b t f u = t⁻¹ * overlapSpace u (evolve hL a b t f - f) := by
  rw [slopeTest,overlap_scale,overlap_sub,← overlap_evolve hL a b ht,
    overlap_swap u (evolve _ _ _ _ _ - _),overlap_sub,overlap_swap (evolve _ _ _ _ _),overlap_swap f u]

theorem Gradient.squeeze (h : Gradient L a b μ M G c) (hL : 0 < L) (hf : Strict f) (ht : 0 < t) :
    heatStep hL a b μ f t ∈ Icc (slopeTest hL a b t f (M (evolve hL a b t f)))
      (slopeTest hL a b t f (M f)) := by
  let u := evolve hL a b t f
  have hu : Strict u := evolve_strict hL a b t hf
  rw [slopeTest_eq hL a b ht,slopeTest_eq hL a b ht,heatStep]
  refine ⟨mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr ht).le,
    mul_le_mul_of_nonneg_left (h.tangent f _ hf hu) (inv_pos.mpr ht).le⟩
  have he : averaging μ (f,u) = -averaging μ (u,f) := by
    rw [averaging,averaging,← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun z => (neg_sub ..).symm)
  have hh := h.tangent u f hu hf
  rw [he,← neg_sub u f,show -(u-f) = (-1:ℝ) • (u-f) by simp,overlap_swap,
    overlap_scale,overlap_swap (u-f),neg_one_mul,neg_le_neg_iff] at hh
  exact hh

theorem Gradient.heat_limit (h : Gradient L a b μ M G c) (hL : 0 < L) (hf : Strict f) :
    Tendsto (heatStep hL a b μ f) (𝓝[>] 0) (𝓝 (c+penalty L μ f)) := by
  rw [← h.drift f hf]
  have ht (u : ℝ → Profile) (hu : Tendsto u (𝓝[>] 0) (𝓝 f)) (hp : ∀ t, Strict (u t)) :
      Tendsto (fun t => slopeTest hL a b t f (M (u t))) (𝓝[>] 0)
        (𝓝 (overlapSpace (G f) f)) := by
    have hm := Gen.limit (s := fun t : ℝ => t) (l := 𝓝[>] (0:ℝ)) (g := G f) (a := a) (b := b) (u := fun t => M (u t)) (v := fun t => G (u t))
      hL (Eventually.of_forall (fun i => h.generator _ (hp i))) tendsto_id ((h.cont _ hf).tendsto.comp hu)
    have hc : Continuous (fun x : Profile => overlapSpace x f) :=
      overlap_cont.comp (continuous_id.prodMk continuous_const)
    unfold slopeTest
    exact (hc.tendsto (G f)).comp hm
  have hi := ht (fun t => evolve hL a b t f) (evolve_near hL a b f)
    (fun t => evolve_strict hL a b t hf)
  have hj := ht (fun _ => f) tendsto_const_nhds (fun _ => hf)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hi hj
    (eventually_mem_nhdsWithin.mono fun _ ht => (h.squeeze hL hf ht).1)
    (eventually_mem_nhdsWithin.mono fun _ ht => (h.squeeze hL hf ht).2)



theorem Gradient.heat_bound (h : Gradient L a b μ M G c) (hL : 0 < L) (hr : 1 ≤ R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ f, Fence R f → |heatStep hL a b μ f t| ≤ A := by
  obtain ⟨D,hD,hd⟩ := gen_bound hL a b
  obtain ⟨S,hS,hs⟩ := evolve_fence hL a b hr
  obtain ⟨A,hA,ha⟩ := h.bound _ hr
  obtain ⟨B,hB,hb⟩ := h.bound _ hS
  have hR : 0 < R := by linarith
  have hD' : 0 < D := by linarith
  refine ⟨D*max A B*R,by positivity,fun t ht f hf => ?_⟩
  have hu (u : Profile) (hp : Strict u) (hn : ‖G u‖ ≤ max A B) :
      |slopeTest hL a b t f (M u)| ≤ D*max A B*R :=
    (overlap_bound _ _).trans (mul_le_mul
      ((hd _ ht _ _ (h.generator u hp)).trans (by gcongr)) hf.norm (norm_nonneg _) (by positivity))
  have he := h.squeeze hL (hf.strict hR) ht.1
  exact abs_le.mpr ⟨(abs_le.mp (hu _ (evolve_strict hL a b t (hf.strict hR))
    ((hb _ (hs t ht f hf)).trans (le_max_right ..)))).1.trans he.1,
    he.2.trans (abs_le.mp (hu _ (hf.strict hR) ((ha _ hf).trans (le_max_left ..)))).2⟩

structure Stochastic (hL : 0 < L) (a b : ℝ) (μ : Measure Point) : Prop where
  limit : ∀ p, inside p → Tendsto (randStep hL a b μ p) (𝓝[>] 0)
    (𝓝 (penalty L μ p.2 - penalty L μ p.1))
  bound : ∀ R, 1 ≤ R → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t in 𝓝[>] 0,
    ∀ p, inBox R p → |randStep hL a b μ p t| ≤ A

theorem Gradient.flat (h : Gradient L a b μ M G c) (hL : 0 < L) (hs : Stochastic hL a b μ) :
    Flat hL a b (averaging μ) := by
  have eq (p : Point) (hp : inside p) (t : ℝ) :
      rate hL a b (averaging μ) t p =
        randStep hL a b μ p t + (heatStep hL a b μ p.1 t - heatStep hL a b μ p.2 t) := by
    rw [← detStep_eq hL a b μ hp,rate,randStep,detStep]
    ring
  constructor
  · intro p hp
    simp_rw [eq p hp]
    have ht := (hs.limit p hp).add ((h.heat_limit hL hp.1).sub (h.heat_limit hL hp.2))
    rw [show penalty L μ p.2 - penalty L μ p.1 +
      (c + penalty L μ p.1 - (c + penalty L μ p.2)) = 0 by ring] at ht
    exact ht
  intro R hr
  obtain ⟨A,hA,ha⟩ := hs.bound R hr
  obtain ⟨B,hB,hb⟩ := h.heat_bound hL hr
  have hR : 0 < R := by linarith
  refine ⟨A+(B+B),by positivity,?_⟩
  filter_upwards [ha,Ioc_mem_nhdsGT zero_lt_one] with t ht h1
  intro p hp
  rw [eq p ⟨hp.1.strict hR,hp.2.strict hR⟩]
  exact (abs_add_le ..).trans (add_le_add (ht p hp)
    ((abs_sub ..).trans (add_le_add (hb t h1 _ hp.1) (hb t h1 _ hp.2))))

end Station
end KPZJT.Robin
