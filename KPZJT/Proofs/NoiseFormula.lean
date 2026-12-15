import KPZJT.Proofs.NoiseResponse
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

open Complex (I)

variable {T L a b : ℝ} {X : RV} {f : Profile} {Z : SHEField} {r : U} {d : ℕ} {v : Control}

theorem weighted_samples {g : ℝ → ℝ} (hg : Integrable g) (r : U)
    {F : U → ℂ} (hf : Continuous F) :
    Tendsto (fun n => ∑ j ∈ Finset.range n, (∫ z in cell r n j, g z) • F (grid r n j))
      atTop (𝓝 (∫ z in cut r, g z • F (clamp z))) := by
  have hi (n j : ℕ) : Integrable (fun z => g z • (cell r n j).indicator
      (fun _ => F (grid r n j)) z) := by
    simpa only [indicator_smul] using
      (hg.smul_const (F (grid r n j))).indicator (show MeasurableSet (cell r n j) from measurableSet_Ioc)
  have he (n) : (∑ j ∈ Finset.range n, (∫ z in cell r n j, g z) • F (grid r n j)) =
      ∫ z, g z • sample r F n z := by
    simp only [sample,Finset.smul_sum,integral_finsetSum _ (fun j _ => hi n j)]
    exact Finset.sum_congr rfl fun j _ => by
      rw [← integral_smul_const,← integral_indicator (show MeasurableSet (cell r n j) from
        measurableSet_Ioc),indicator_smul]
  simp_rw [he]
  rw [← integral_indicator (show MeasurableSet (cut r) from measurableSet_Ioc)]
  let w : C(U,ℂ) := ⟨F,hf⟩
  refine tendsto_integral_of_dominated_convergence (fun z => ‖g z‖ * ‖w‖)
    (fun n => ?_) (hg.norm.mul_const _) (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
  · simp only [sample,Finset.smul_sum]
    exact (integrable_finsetSum _ (fun j _ => hi n j)).aestronglyMeasurable
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (sample_bound r w n z) (norm_nonneg _)
  rw [indicator_smul_apply]
  exact (sample_limit r hf z).const_smul _

def frequency (L a b T : ℝ) (v : Control) (F : Wave) (r x : U) (k : ℕ) :=
  (I * T) * ∫ z in cut r, v k z • hit L a b T k F r x (clamp z)

def Formula (L a b T : ℝ) (d : ℕ) (v : Control) (F : Wave) : Prop :=
  ∀ r x : U, F (r,x) = act (K L a b) (T*r) (F.curry 0) x +
    ∑ k ∈ Finset.range d, frequency L a b T v F r x k

theorem Stable.test_mode (h : Stable L a b T f Z) (hL : 0 < L) (hT : 0 < T)
    (hx : Drive d X v) (x : U) (k : ℕ) (hr : 0 < (r:ℝ)) {Y : RV}
    (hy : MeanSquareLimit (noiseLaw T) (modeSum L a b T Z r x k) Y) :
    test T X Y = frequency L a b T v (h.wave hx.linear) r x k := by
  apply tendsto_nhds_unique (test_limit hx.linear hy)
  simp_rw [h.test_modeSum hL hT hx x k _ hr]
  exact (weighted_samples (hx.int k) r (hit_cont hL a b T k _ r x)).const_mul _

theorem Stable.response_initial (h : Stable L a b T f Z) (hT : 0 < T) (hx : LinearNoise X)
    (x : U) (hr : 0 < (r:ℝ)) :
    act (K L a b) (T*r) ((h.wave hx).curry 0) x = mass T X * start L a b T f (r,x) := by
  rw [act_pos (mul_pos hT hr),start,act_pos (mul_pos hT hr),← integral_complex_ofReal,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  change K L a b (T*r) x y • response T X Z (0,y) = _
  rw [h.response_zero,Complex.real_smul,smul_eq_mul,Complex.ofReal_mul]
  ring

theorem Stable.formula (h : Stable L a b T f Z) (hL : 0 < L) (hT : 0 < T)
    (hx : Drive d X v) : Formula L a b T d v (h.wave hx.linear) := by
  intro r x
  rcases r.property.1.eq_or_lt with hr|hr
  · rw [show r = 0 from Subtype.ext hr.symm]
    simp [frequency,cut,act]
  obtain ⟨Y,hy,hz⟩ := h.1.2.2.2 r x hr
  have hh := test_limit hx.linear hz
  have he : test T X (fun ω => Z ω r x - start L a b T f (r,x)) =
      ∑ k ∈ Finset.range d, test T X (Y k) := by
    apply tendsto_nhds_unique hh
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop d] with n hn
    rw [test_sum hx.linear Y _ (fun i _ => (hy i).1.integrable (by norm_num))]
    refine Finset.sum_subset (Finset.range_mono hn) (fun k _ hk => ?_)
    have hd := le_of_not_gt (mt Finset.mem_range.mpr hk)
    rw [h.test_mode hL hT hx x k hr (hy k)]
    simp [frequency,hx.off k hd]
  rw [test_sub_const hx.linear (h.1.int r x)] at he
  simp_rw [h.test_mode hL hT hx x _ hr (hy _)] at he
  rw [h.response_initial hT hx.linear x hr]
  exact sub_eq_iff_eq_add'.mp he

end KPZJT.Robin
