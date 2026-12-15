import KPZJT.Proofs.StationIncrement
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}

variable {p : Point} {D : Point → ℝ} {M : ℝ}

theorem growth {F : ℝ → ℝ} (hT : 0 < T) (hc : ContinuousOn F (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ t in 𝓝[>] (0:ℝ), -ε < t⁻¹*(F (s+t)-F s)) :
    F 0 ≤ F T := by
  have he (s : ℝ) (hs : s ∈ Ioo 0 T) (ε : ℝ) (hε : 0 < ε) : F s+ε*s ≤ F T+ε*T := by
    let G (t : ℝ) := F t+ε*t
    have hg : ContinuousOn G (Icc s T) := (hc.mono (Icc_subset_Icc_left hs.1.le)).add
      (continuous_const.mul continuous_id).continuousOn
    obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hs.2.le) hg
    rcases hu.2.eq_or_lt with h|h
    · subst u
      exact hm ⟨le_rfl,hs.2.le⟩
    obtain ⟨t,ht,ht'⟩ := ((hd u ⟨hs.1.trans_le hu.1,h⟩ ε hε).and
      (Ioo_mem_nhdsGT (sub_pos.mpr h))).exists
    have hl : G (u+t) ≤ G u := hm (show u+t ∈ Icc s T from
      ⟨hu.1.trans (le_add_of_nonneg_right ht'.1.le),by linarith [ht'.2]⟩)
    have hh := (lt_inv_mul_iff₀ ht'.1).mp ht
    unfold G at hl
    linarith
  have hh : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) :=
    (hc 0 ⟨le_rfl,hT.le⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr
      (mem_of_superset (Ioo_mem_nhdsGT hT) Ioo_subset_Icc_self))
  have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h := le_of_tendsto_of_tendsto (hh.add (hi.mul hi))
    (tendsto_const_nhds.add (hi.mul_const T)) (show ∀ᶠ s in 𝓝[>] (0:ℝ), F s+s*s ≤ F T+s*T from
      by filter_upwards [Ioo_mem_nhdsGT hT] with s hs;exact he s hs s hs.1)
  simpa using h

theorem value_ge (hL : 0 < L) (a b : ℝ) (hd : Test D) (hh : Flat hL a b D)
    (hC : 1 ≤ C) (hp : valid C p) (hm : ∀ p, valid C p → |D p| ≤ M) (hr : 1 ≤ R) (hT : 0 < T) :
    pay D M R (origin p) ≤ value hL a b D M R p T := by
  rw [← value_zero hL a b]
  apply growth hT (value_cont hL a b hd hC hp hm R hT)
  intro s hs ε hε
  filter_upwards [(meanRate_zero hL a b hd hh hC hp hr hs.1).eventually
    (lt_mem_nhds (neg_neg_of_pos hε)),self_mem_nhdsWithin] with t ht ht'
  exact lt_of_lt_of_le ht (value_step hL a b hd hC hp hm hr hs.1 ht')

theorem pay_limit (hd : Test D) (hm : ∀ p, valid C p → |D p| ≤ M)
    (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (hC : 1 ≤ C) (hp : valid C p) :
    Tendsto (fun R => value hL a b D M R p T) atTop
      (𝓝 ((∫ ω, D (advance hL a b T p ω) ∂noiseLaw T) - M)) := by
  have hs := orbit_sound hL a b hT hC hp
  have hi := valid_int hd hm (advance_meas hL a b T p) (hs.mono fun _ h => h 1)
  have he : (∫ ω, D (advance hL a b T p ω)-M ∂noiseLaw T) =
      (∫ ω, D (advance hL a b T p ω) ∂noiseLaw T) - M := by
    rw [integral_sub hi (integrable_const M),integral_const,probReal_univ,one_smul]
  rw [← he]
  unfold value
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => M+‖M‖)
    (Eventually.of_forall fun R => (pay_int hd hm R (orbit_meas ..) hs).aestronglyMeasurable)
    (Eventually.of_forall fun R => hs.mono fun _ h => pay_est hm R h) (integrable_const _)
  filter_upwards [hs] with ω hw
  apply tendsto_const_nhds.congr'
  filter_upwards [hw.guard] with R hr
  rw [pay,hr,one_mul]
  rfl

theorem harmonic_le (hd : Test D) (hL : 0 < L) (a b : ℝ) (hh : Flat hL a b D)
    (hp : inside p) (hT : 0 < T) :
    D p ≤ ∫ ω, D (advance hL a b T p ω) ∂noiseLaw T := by
  obtain ⟨C,hC,hp'⟩ := compare_exists hp.1 hp.2
  have h : valid C p := ⟨hp,hp'⟩
  obtain ⟨M,_,hm⟩ := hd.bound _ hC
  apply (sub_le_sub_iff_right M).mp
  apply ge_of_tendsto (pay_limit hd hm hL a b hT hC h)
  have h0 : sound C (origin p) := fun _ => h
  filter_upwards [h0.guard,eventually_ge_atTop (1:ℝ)] with R hr hr'
  have hu := value_ge hL a b hd hh hC h hm hr' hT
  rw [pay,hr,one_mul] at hu
  exact hu

theorem harmonic (hd : Test D) (hL : 0 < L) (a b : ℝ) (hh : Flat hL a b D)
    (hp : inside p) (hT : 0 < T) :
    (∫ ω, D (advance hL a b T p ω) ∂noiseLaw T) = D p := by
  refine le_antisymm ?_ (harmonic_le hd hL a b hh hp hT)
  have he : (∫ ω, D (advance hL a b T p.swap ω) ∂noiseLaw T) =
      -(∫ ω, D (advance hL a b T p ω) ∂noiseLaw T) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [process_pos hL a b hT hp.1,process_pos hL a b hT hp.2] with ω hf hg
    simp only [advance,atPos,orbit,dite_eq_left hT]
    exact hd.antisym (_,_) ⟨hf 1,hg 1⟩
  have h := harmonic_le hd hL a b hh (p := p.swap) ⟨hp.2,hp.1⟩ hT
  rwa [hd.antisym p hp,he,neg_le_neg_iff] at h

end Station
end KPZJT.Robin
