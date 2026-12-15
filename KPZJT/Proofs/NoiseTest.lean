import KPZJT.Proofs.NoiseDrive
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

open Complex (I)

variable {T L a b : ℝ} {X Y G : RV} {f : Profile} {Z : SHEField}

theorem phase_int (h : LinearNoise X) (T : ℝ) : Integrable (fun ω => phase (X ω)) (noiseLaw T) :=
  (integrable_const (1:ℝ)).mono' (phase_meas.comp h.meas).aestronglyMeasurable
    (ae_of_all _ fun _ => (phase_norm _).le)

theorem test_int (h : LinearNoise X) (hg : Integrable G (noiseLaw T)) :
    Integrable (fun ω => phase (X ω) * G ω) (noiseLaw T) := by
  apply hg.norm.mono'
    ((phase_meas.comp h.meas).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable))
  exact ae_of_all _ fun ω => by simp

theorem test_diff (h : LinearNoise X) (hy : Integrable Y (noiseLaw T))
    (hg : Integrable G (noiseLaw T)) :
    ‖test T X Y - test T X G‖ ≤ ∫ ω, ‖Y ω - G ω‖ ∂noiseLaw T := by
  rw [test,test,← integral_sub (test_int h hy) (test_int h hg)]
  apply norm_integral_le_of_norm_le (hy.sub hg).norm
  exact ae_of_all _ fun ω => by simp [← mul_sub,← Complex.ofReal_sub]

theorem test_limit (h : LinearNoise X) {F : ℕ → RV} (hf : MeanSquareLimit (noiseLaw T) F G) :
    Tendsto (fun n => test T X (F n)) atTop (𝓝 (test T X G)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (hf.2.1.mono fun n hn => test_diff h (hn.integrable (by norm_num))
      (hf.1.integrable (by norm_num))) (mean_l1 hf)

theorem test_sum (h : LinearNoise X) (F : ℕ → RV) (n : ℕ)
    (hi : ∀ i ∈ Finset.range n, Integrable (F i) (noiseLaw T)) :
    test T X (fun ω => ∑ i ∈ Finset.range n, F i ω) =
      ∑ i ∈ Finset.range n, test T X (F i) := by
  simp only [test,Complex.ofReal_sum,Finset.mul_sum]
  exact integral_finsetSum _ fun i hi' => test_int h (hi i hi')

theorem test_const (T : ℝ) (X : RV) (c : ℝ) : test T X (fun _ => c) = mass T X * c :=
  integral_mul_const ..

theorem test_sub_const (h : LinearNoise X) (hy : Integrable Y (noiseLaw T)) (c : ℝ) :
    test T X (fun ω => Y ω - c) = test T X Y - mass T X * c := by
  rw [← test_const]
  simp only [test,Complex.ofReal_sub,mul_sub]
  exact integral_sub (test_int h hy) (test_int h (integrable_const c))

def response (T : ℝ) (X : RV) (Z : SHEField) (p : U × U) :=
  test T X (fun ω => Z ω p.1 p.2)

theorem Stable.response_cont (h : Stable L a b T f Z) (hx : LinearNoise X) :
    Continuous (response T X Z) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun q =>
    test_diff hx (h.1.int q.1 q.2) (h.1.int p.1 p.2)) (h.2 p)

theorem Stable.response_zero (h : Stable L a b T f Z) (X : RV) (x : U) :
    response T X Z (0,x) = mass T X * f x := by
  refine (integral_congr_ae ?_).trans (test_const _ _ _)
  filter_upwards [h.1.2.2.1] with ω hω
  simp only [hω]

theorem Stable.int_weight (h : Stable L a b T f Z) (s : U) {w : U → ℝ} (hw : Continuous w) :
    Integrable (fun z : Ω × U => w z.2 * Z z.1 s z.2)
      ((noiseLaw T).prod volume) := by
  have hp := (ContinuousMap.measurable_eval s).comp h.1.1
  have hm : Measurable (fun z : Ω × U => Z z.1 s z.2) :=
    (continuous_eval (F := Profile)).measurable.comp ((hp.comp measurable_fst).prodMk measurable_snd)
  apply (integrable_prod_iff' (((hw.measurable.comp measurable_snd).mul hm).aestronglyMeasurable)).mpr
  refine ⟨ae_of_all _ fun y => (h.1.int s y).const_mul (w y),?_⟩
  simp only [Pi.mul_apply,Function.comp_apply,norm_mul,integral_const_mul]
  exact intU (hw.norm.mul (h.norm_cont.comp (continuous_const.prodMk continuous_id)))

theorem Stable.test_weight (h : Stable L a b T f Z) (hx : LinearNoise X) (s : U)
    {w : U → ℝ} (hw : Continuous w) :
    test T X (fun ω => ∫ y, w y * Z ω s y) = ∫ y, w y • response T X Z (s,y) := by
  let A (z : Ω × U) : ℂ := phase (X z.1) * (↑(w z.2 * Z z.1 s z.2) : ℂ)
  have hw' := h.int_weight s hw
  have hi : Integrable A ((noiseLaw T).prod volume) := by
    apply hw'.norm.mono'
      ((phase_meas.comp (hx.meas.comp measurable_fst)).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hw'.aestronglyMeasurable))
    exact ae_of_all _ fun z => by simp [A]
  calc
    _ = ∫ ω, ∫ y, A (ω,y) ∂volume ∂noiseLaw T := by
      simp only [test,A,integral_const_mul,integral_complex_ofReal]
    _ = ∫ y, ∫ ω, A (ω,y) ∂noiseLaw T := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [response,test,← integral_smul]
      exact integral_congr_ae (ae_of_all _ fun ω => by simp [A,Complex.real_smul];ring)

end KPZJT.Robin
