import KPZJT.Proofs.RobinNeumann
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace KPZJT.Robin
variable {L t T : ℝ}

theorem comparison_ge (hL : 0 < L) (hT : 0 < T) : 1 ≤ comparison L T := by
  have h := N_compare hL hT le_rfl 0 0
  exact le_of_mul_le_mul_right (by rw [one_mul]; exact h.1.trans h.2) (gauss_pos hL hT _)

theorem comparison_pos (hL : 0 < L) (hT : 0 < T) : 0 < comparison L T :=
  zero_lt_one.trans_le (comparison_ge hL hT)

def coeffG (L : ℝ) := L / Real.sqrt (2*Real.pi)

theorem coeffG_pos (hL : 0 < L) : 0 < coeffG L := by unfold coeffG; positivity

theorem pref_eq (L : ℝ) (t : ℝ) : prefactor L t = coeffG L / Real.sqrt t := by
  rw [prefactor,Real.sqrt_mul (by positivity),coeffG]
  ring

theorem gauss_bound (hL : 0 < L) (ht : 0 < t) (z : ℝ) :
    gauss L t z ≤ coeffG L / Real.sqrt t := by
  rw [gauss_eq,← pref_eq]
  exact mul_le_of_le_one_right (prefactor_pos hL ht).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (scale_pos hL ht).le (sq_nonneg _))))

theorem gauss_moment (hL : 0 < L) (ht : 0 < t) (z : ℝ) :
    gauss L t z * z^2 ≤ 2 * coeffG L / L^2 * Real.sqrt t := by
  have h : Real.exp (-(scale L t * z^2)) * (scale L t * z^2) ≤ 1 := by
    rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
    linarith [Real.add_one_le_exp (scale L t * z^2)]
  have h' := mul_le_mul_of_nonneg_left h (div_pos (prefactor_pos hL ht) (scale_pos hL ht)).le
  rw [gauss_eq]
  convert h' using 1
  · field_simp [(scale_pos hL ht).ne']
  rw [pref_eq,scale]
  have hr := Real.sq_sqrt ht.le
  field_simp
  rw [hr]

theorem near_identity (hL : 0 < L) (f : Profile) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x : U, ‖(∫ y, N L t x y * f y) - f x‖ < ε := by
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε/3) (by positivity)
  let A := 2*‖f‖/δ^2
  have hA : 0 ≤ A := by unfold A; positivity
  have hfg (x y : U) : ‖f y - f x‖ ≤ ε/3 + A * ((x:ℝ)-y)^2 := by
    by_cases h : dist y x < δ
    · exact (dist_eq_norm_sub (f y) (f x) ▸ (hd h).le : ‖f y - f x‖ ≤ ε/3).trans
        (le_add_of_nonneg_right (mul_nonneg hA (sq_nonneg _)))
    have hh : δ^2 ≤ ((x:ℝ)-y)^2 := by
      rw [dist_comm, Subtype.dist_eq,Real.dist_eq] at h
      simpa using pow_le_pow_left₀ hδ.le (le_of_not_gt h) 2
    have h' := mul_le_mul_of_nonneg_left hh hA
    rw [show A*δ^2 = 2*‖f‖ by unfold A; field_simp] at h'
    linarith [norm_sub_le (f y) (f x),f.norm_coe_le_norm x,f.norm_coe_le_norm y]
  let B := A * comparison L 1 * (2 * coeffG L / L^2)
  have hl : Tendsto (fun t => B * Real.sqrt t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh : Continuous fun t => B * Real.sqrt t := by fun_prop
    simpa only [Real.sqrt_zero,mul_zero] using (hh.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num)),
    hl.eventually_lt_const (by linarith : 0 < ε/3)] with t ht ht1 hb
  change 0 < t at ht
  change t < 1 at ht1
  intro x
  have hc := Regular.spatial (regular_N hL) ht x
  have he : (∫ y, N L t x y * (f y - f x)) = (∫ y, N L t x y * f y) - f x := by
    simp_rw [mul_sub]
    rw [integral_sub (intU (f := fun y => N L t x y * f y) (hc.mul f.continuous)) ((intU hc).mul_const (f x)),
      integral_mul_const,N_mass hL ht,one_mul]
  rw [← he]
  apply (norm_integral_le_integral_norm _).trans_lt
  have hu : (∫ y, N L t x y * (ε/3) + B*Real.sqrt t) < ε := by
    rw [integral_add ((intU hc).mul_const (ε/3)) (integrable_const _),
      integral_mul_const,N_mass hL ht, integral_const]
    simp only [probReal_univ,one_smul,one_mul]
    linarith
  refine lt_of_le_of_lt (integral_mono (intU ((hc.mul (f.continuous.sub continuous_const)).norm))
    (intU ((hc.mul continuous_const).add continuous_const)) ?_) hu
  intro y
  simp only [Pi.add_apply,Pi.mul_apply,norm_mul,Real.norm_of_nonneg (N_pos hL ht x y).le]
  apply (mul_le_mul_of_nonneg_left (hfg x y) (N_pos hL ht x y).le).trans
  rw [mul_add]
  apply add_le_add le_rfl
  have h1 := mul_le_mul_of_nonneg_right (N_compare hL ht ht1.le x y).2
    (sq_nonneg ((x:ℝ)-y))
  rw [mul_assoc] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (gauss_moment hL ht _)
    (comparison_pos hL zero_lt_one).le)
  unfold B
  convert mul_le_mul_of_nonneg_left h2 hA using 1 <;> ring

end KPZJT.Robin
