import KPZJT.Proofs.NoiseExpected
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


variable {T L a b : ℝ} {f : Profile} {Z : SHEField}

def Stable (L a b T : ℝ) (f : Profile) (Z : SHEField) := Equation L a b T f Z ∧
  ∀ p : U × U, Tendsto (fun q : U × U =>
    ∫ ω, ‖Z ω q.1 q.2 - Z ω p.1 p.2‖ ∂noiseLaw T) (𝓝 p) (𝓝 0)

theorem process_stable (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (f : Profile) :
    Stable L a b T f (process hL a b hT f) := by
  let X := evalField hL a b hT f
  have hc : Continuous X := (solve hL a b hT f).val.continuous.snd
  refine ⟨process_equation ..,fun p => ?_⟩
  refine squeeze_zero (fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_
    (tendsto_iff_dist_tendsto_zero.mp (hc.tendsto p))
  intro q
  have he (p : U × U) : (fun ω => process hL a b hT f ω p.1 p.2) =ᵐ[noiseLaw T] X p :=
    process_ae hL a b hT f _ _
  have h := lp_one_le ((Lp.memLp (X q)).sub (Lp.memLp (X p)))
  simp only [Pi.sub_apply,(sq_int _ _).2,Real.sqrt_sq dist_nonneg] at h
  refine le_trans (le_of_eq (integral_congr_ae ?_)) h
  filter_upwards [he p,he q] with ω hp hq
  rw [hp,hq]

theorem stable_positive (hL : 0 < L) (hT : 0 < T) (h : Equation L a b T f Z)
    (hp : ∀ᵐ ω ∂noiseLaw T, ∀ r x, 0 < Z ω r x) :
    Stable L a b T f Z := by
  let X (p : U × U) (ω : Ω) := Z ω p.1 p.2
  have hi (p : U × U) : Integrable (X p) (noiseLaw T) := h.int p.1 p.2
  have hn (p : U × U) : (∫ ω, ‖X p ω‖ ∂noiseLaw T) = start L a b T f p := by
    refine (integral_congr_ae ?_).trans (h.mean hL hT p.1 p.2)
    filter_upwards [hp] with ω hw
    exact Real.norm_of_nonneg (hw _ _).le
  refine ⟨h,fun p => ?_⟩
  let g (q : U × U) (ω : Ω) := ‖X q ω‖ - ‖X q ω-X p ω‖
  have hg (q : U × U) : Integrable (g q) (noiseLaw T) :=
    (hi q).norm.sub ((hi q).sub (hi p)).norm
  have ht : Tendsto (fun q => ∫ ω, g q ω ∂noiseLaw T) (𝓝 p)
      (𝓝 (∫ ω, ‖X p ω‖ ∂noiseLaw T)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun ω => ‖X p ω‖)
      (Eventually.of_forall fun q => (hg q).aestronglyMeasurable) _ (hi p).norm
    · filter_upwards with ω
      have hx : Continuous (fun q => X q ω) := (Z ω).uncurry.continuous
      have hc : Continuous (fun q => g q ω) := hx.norm.sub (hx.sub continuous_const).norm
      simpa [g] using hc.tendsto p
    filter_upwards with q
    filter_upwards with ω
    simpa only [g,Real.norm_eq_abs,sub_sub_cancel] using abs_norm_sub_norm_le (X q ω) (X q ω-X p ω)
  rw [hn] at ht
  have he (q) : start L a b T f q - (∫ ω, g q ω ∂noiseLaw T) =
      ∫ ω, ‖X q ω-X p ω‖ ∂noiseLaw T := by
    unfold g
    rw [integral_sub (g := fun ω => ‖X q ω - X p ω‖) (hi q).norm ((hi q).sub (hi p)).norm,hn,sub_sub_cancel]
  have hh := ((start_cont hL a b T f).tendsto p).sub ht
  rw [sub_self] at hh
  exact hh.congr he

theorem Stable.norm_cont (h : Stable L a b T f Z) :
    Continuous (fun p : U × U => ∫ ω, ‖Z ω p.1 p.2‖ ∂noiseLaw T) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun q => norm_nonneg _) (fun q => ?_) (h.2 p)
  rw [← integral_sub (h.1.int q.1 q.2).norm (h.1.int p.1 p.2).norm]
  apply norm_integral_le_of_norm_le ((h.1.int q.1 q.2).sub (h.1.int p.1 p.2)).norm
  exact ae_of_all _ fun ω => abs_norm_sub_norm_le _ _

end KPZJT.Robin
