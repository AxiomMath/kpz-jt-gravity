import KPZJT.Proofs.TestDomain

noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace KPZJT.FK

section Convergence

variable {E : Type*} [MeasureSpace E]

theorem norm_sq_rep (g : SpectralL2 E) {f : E → ℂ} (h : g =ᵐ[volume] f) :
    ‖g‖^2 = ∫ x, ‖f x‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← integral_complex_ofReal]
  change (RCLike.ofReal (K := ℂ) ‖g‖)^2 = _
  rw [← inner_self_eq_norm_sq_to_K, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

theorem tendsto_L2_compact {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {F : ι → SpectralL2 E} {g : SpectralL2 E} {f : ι → E → ℂ} {h : E → ℂ}
    (hF : ∀ i, F i =ᵐ[volume] f i) (hg : g =ᵐ[volume] h)
    (ht : ∀ x, Tendsto (fun i => f i x) l (𝓝 (h x)))
    {s : Set E} (hs : MeasurableSet s) (hs' : volume s ≠ ⊤)
    {C : ℝ} (hb : ∀ᶠ i in l, ∀ x, ‖f i x - h x‖ ≤ s.indicator (fun _ => C) x) :
    Tendsto F l (𝓝 g) := by
  have hr (i) : (F i - g : SpectralL2 E) =ᵐ[volume] fun x => f i x - h x :=
    (Lp.coeFn_sub ..).trans ((hF i).sub hg)
  have hi : Integrable (s.indicator (fun _ => C^2)) (volume : Measure E) :=
    (integrable_indicator_iff hs).mpr (integrableOn_const hs')
  have hlim : Tendsto (fun i => ∫ x, ‖f i x - h x‖^2) l (𝓝 (∫ _ : E, (0 : ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence _ _ _ hi
    · exact ae_of_all _ fun x => by
        simpa using (((ht x).sub_const (h x)).norm.pow 2)
    · exact Eventually.of_forall fun i =>
        (((Lp.aestronglyMeasurable _).congr (hr i)).norm.pow 2)
    · filter_upwards [hb] with i hi
      filter_upwards with x
      simpa [Set.indicator, apply_ite] using pow_le_pow_left₀ (norm_nonneg _) (hi x) 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [← norm_sq_rep _ (hr _), integral_zero] at hlim
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hlim.sqrt

end Convergence

namespace Test
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem compact_continuous {A : Type*} [MetricSpace A] [ProperSpace A]
    {f : A → Test E} (hc : Continuous (fun p : A × E => f p.1 p.2))
    (hs : ∀ a : A, ∃ K : Set E, IsCompact K ∧
      ∀ b ∈ Metric.closedBall a 1, ∀ x ∉ K, f b x = 0) :
    Continuous (fun a => (f a).vec) := by
  rw [continuous_iff_continuousAt]
  intro a
  obtain ⟨K,hK,h⟩ := hs a
  obtain ⟨C,hC⟩ := ((isCompact_closedBall a 1).prod hK).exists_bound_of_continuousOn hc.continuousOn
  refine tendsto_L2_compact (fun b => (f b).vec_ae) (f a).vec_ae
    (fun x => (hc.comp (continuous_id.prodMk (continuous_const (y := x)))).continuousAt)
      hK.measurableSet hK.measure_lt_top.ne (C := C+C) ?_
  have ha := Metric.mem_closedBall_self (x := a) zero_le_one
  filter_upwards [Metric.closedBall_mem_nhds a zero_lt_one] with b hb x
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
    exact (norm_sub_le _ _).trans (add_le_add (hC (b,x) ⟨hb,hx⟩) (hC (a,x) ⟨ha,hx⟩))
  simp [hx, h a ha _ hx, h b hb _ hx]

theorem vec_deriv {f g : ℝ → Test E} (t : ℝ)
    (hd : ∀ a x, HasDerivAt (fun b => f b x) (g a x) a)
    (hc : Continuous (fun p : ℝ × E => g p.1 p.2))
    {K : Set E} (hK : IsCompact K)
    (hs : ∀ a ∈ Metric.closedBall t 1, ∀ x ∉ K, g a x = 0) :
    HasDerivAt (fun a => (f a).vec) (g t).vec t := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall t 1).prod hK).exists_bound_of_continuousOn hc.continuousOn
  have hb (a) (ha : a ∈ Metric.closedBall t 1) (x : E) :
      ‖g a x‖ ≤ K.indicator (fun _ => C) x := by
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]; exact hC (a,x) ⟨ha,hx⟩
    simp [hx, hs a ha x hx]
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine tendsto_L2_compact (f := fun u x => u⁻¹ • (f (t+u) x - f t x))
    (fun u => (Lp.coeFn_smul ..).trans ?_) (g t).vec_ae
    (fun x => (hd t x).tendsto_slope_zero) hK.measurableSet hK.measure_lt_top.ne (C := C+C) ?_
  · filter_upwards [Lp.coeFn_sub (f (t+u)).vec (f t).vec, (f (t+u)).vec_ae, (f t).vec_ae]
      with x hx hx' hx''
    simp only [Pi.smul_apply, hx, Pi.sub_apply, hx', hx'']
  have ht := Metric.mem_closedBall_self (x := t) zero_le_one
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one)] with u hu hu' x
  have hu0 : u ≠ 0 := hu
  have hat : t+u ∈ Metric.closedBall t 1 := by simpa [Metric.mem_closedBall] using hu'
  have hm := (convex_closedBall t 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a _ => (hd a x).hasDerivWithinAt) (fun a ha => hb a ha x) ht hat
  rw [add_sub_cancel_left] at hm
  apply (norm_sub_le _ _).trans
  have he : ‖u⁻¹ • (f (t+u) x - f t x)‖ ≤ K.indicator (fun _ => C) x := by
    rw [norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hu0), mul_comm]
    exact hm
  apply (add_le_add he (hb t ht x)).trans
  by_cases hx : x ∈ K <;> simp [hx]

end Test
end KPZJT.FK
