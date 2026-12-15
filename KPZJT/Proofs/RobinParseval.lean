import KPZJT.Proofs.RobinApprox
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KPZJT.Robin

variable {t : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def fourier (f : U → E) (n : ℕ) := ∫ y, mode n y • f y

theorem fourier_int {f : U → E} (hf : Continuous f) (n : ℕ) :
    Integrable (fun y => mode n y • f y) := intU ((mode_cont n).smul hf)


theorem coeff_bound (f : C(U,E)) (n : ℕ) : ‖fourier f n‖ ≤ 2 * ‖f‖ := by
  refine norm_intU fun x => ?_
  rw [norm_smul]
  exact mul_le_mul (mode_bound ..) (f.norm_coe_le_norm _) (norm_nonneg _) (by norm_num)

theorem abel_sum (ht : 0 < t) (f : C(U,E)) :
    Summable (fun n => decay 1 t n * ‖fourier f n‖^2) := by
  refine ((decay_sum zero_lt_one ht).mul_right ((2*‖f‖)^2)).of_norm_bounded fun n => ?_
  rw [norm_mul,Real.norm_of_nonneg (decay_pos ..).le,norm_pow,norm_norm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (coeff_bound f n) 2)
    (decay_pos ..).le

def diagN (f : C(U,E)) (t : ℝ) (x : U) :=
  ∫ y, N 1 t x y * inner ℝ (f x) (f y)

theorem abel_eq (ht : 0 < t) (f : C(U,E)) :
    (∑' n, decay 1 t n * ‖fourier f n‖^2) = ∫ x, diagN f t x := by
  have he (x : U) : diagN f t x =
      ∑' n, decay 1 t n * mode n x * inner ℝ (fourier f n) (f x) := by
    rw [diagN,N_transform zero_lt_one ht _ (continuous_const.inner f.continuous)]
    refine tsum_congr fun n => ?_
    rw [real_inner_comm (f x) (fourier f n),fourier,← integral_inner (fourier_int f.continuous n)]
    simp only [inner_smul_right,coeff]
  simp_rw [he]
  rw [integral_series (a := fun n => decay 1 t n * 2 * (2*‖f‖ * ‖f‖))]
  · refine tsum_congr fun n => ?_
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    simp_rw [← inner_smul_right]
    rw [integral_inner (fourier_int f.continuous n)]
    simp only [fourier,real_inner_self_eq_norm_sq]
  · intro n
    exact (continuous_const.mul (mode_cont n)).mul (continuous_const.inner f.continuous)
  · exact ((decay_sum zero_lt_one ht).mul_right _).mul_right _
  intro n x
  have := decay_pos 1 t n
  simp only [norm_mul,Real.norm_of_nonneg this.le]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (mode_bound ..) this.le)
    ((norm_inner_le_norm ..).trans (mul_le_mul (coeff_bound f n) (f.norm_coe_le_norm x)
      (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity)

theorem abel_tendsto (f : C(U,E)) :
    Tendsto (fun t => ∑' n, decay 1 t n * ‖fourier f n‖^2) (𝓝[>] 0) (𝓝 (∫ x, ‖f x‖ ^ 2)) := by
  have hc (t : ℝ) (ht : 0 < t) : Continuous (diagN f t) := by
    have hj : Continuous (Function.uncurry (fun x y => N 1 t x y * inner ℝ (f x) (f y))) := by
      rw [continuous_iff_continuousAt]
      exact fun p => (Regular.comp (regular_N zero_lt_one) continuousAt_const continuousAt_fst
        continuousAt_snd ht).mul (((f.continuous.comp continuous_fst).inner
          (f.continuous.comp continuous_snd)).continuousAt)
    unfold diagN
    simpa only [setIntegral_univ] using
      continuous_parametric_integral_of_continuous hj isCompact_univ (μ := volume)
  have hl : Tendsto (fun t => ∫ x, diagN f t x) (𝓝[>] 0) (𝓝 (∫ x, ‖f x‖ ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖ * ‖f‖)
      (eventually_mem_nhdsWithin.mono fun t ht => (hc t ht).aestronglyMeasurable)
      ?_ (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change 0 < t at ht
      filter_upwards with x
      have hi := intU (Regular.spatial (regular_N zero_lt_one) ht x)
      refine le_trans (norm_integral_le_of_norm_le (hi.mul_const (‖f‖ * ‖f‖)) ?_) ?_
      · filter_upwards with y
        rw [norm_mul,Real.norm_of_nonneg (N_pos zero_lt_one ht _ _).le]
        exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm ..).trans
          (mul_le_mul (f.norm_coe_le_norm _) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)))
          (N_pos zero_lt_one ht _ _).le
      rw [integral_mul_const,N_mass zero_lt_one ht,one_mul]
    filter_upwards with x
    let g : Profile := ⟨fun y => inner ℝ (f x) (f y),continuous_const.inner f.continuous⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [near_identity zero_lt_one g hε] with t h
    rw [dist_eq_norm_sub,← real_inner_self_eq_norm_sq]
    exact h x
  exact hl.congr' (eventually_mem_nhdsWithin.mono fun t ht => (abel_eq ht f).symm)

theorem mode_parseval (f : C(U,E)) : HasSum (fun n => ‖fourier f n‖ ^ 2) (∫ x, ‖f x‖ ^ 2) := by
  have hb (I : Finset ℕ) : ∑ n ∈ I, ‖fourier f n‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 := by
    have hl (i : ℕ) : Tendsto (fun t => decay 1 t i * ‖fourier f i‖ ^ 2)
        (𝓝[>] 0) (𝓝 (‖fourier f i‖ ^ 2)) := by
      have hc : Continuous (fun t => decay 1 t i * ‖fourier f i‖ ^ 2) := by unfold decay; fun_prop
      simpa only [decay,mul_zero,zero_mul,neg_zero,Real.exp_zero,one_mul] using
        (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    refine le_of_tendsto_of_tendsto (tendsto_finsetSum I fun i _ => hl i) (abel_tendsto f) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (abel_sum ht f).sum_le_tsum I fun i _ => mul_nonneg (decay_pos ..).le (sq_nonneg _)
  have hs := summable_of_sum_le (fun n => sq_nonneg ‖fourier f n‖) hb
  have he : (∑' n, ‖fourier f n‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
    apply le_antisymm
    · exact le_of_tendsto hs.hasSum (Eventually.of_forall hb)
    refine le_of_tendsto (abel_tendsto f) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine (abel_sum ht f).tsum_le_tsum (fun n => mul_le_of_le_one_left (sq_nonneg _) ?_) hs
    simpa [decay] using decay_anti zero_lt_one (le_of_lt (show 0 < t from ht)) n
  exact he ▸ hs.hasSum

end KPZJT.Robin
