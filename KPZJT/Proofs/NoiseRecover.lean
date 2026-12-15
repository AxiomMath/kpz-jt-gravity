import KPZJT.Proofs.NoiseJoin
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


variable {S T : ℝ} {X Y : RV}

theorem test_pull {A : Type*} [MeasurableSpace A] {μ : Measure A} {g : A → Ω} {j : Ω → A}
    (hg : MeasurePreserving g μ (noiseLaw T)) (hj : Measurable j) (hinv : j ∘ g =ᵐ[μ] id)
    {F : A → ℝ} (hy : Integrable Y (noiseLaw T)) (hf : Integrable F μ)
    (he : ∀ X, Cyl X → test T X Y = ∫ z, phase (X (g z)) * F z ∂μ) :
    Y ∘ g =ᵐ[μ] F := by
  have hm : MeasurePreserving j (noiseLaw T) μ := by
    refine ⟨hj,?_⟩
    rw [← hg.map_eq,Measure.map_map hj hg.measurable,Measure.map_congr hinv,Measure.map_id]
  have hh : Y =ᵐ[noiseLaw T] F ∘ j := by
    apply test_ext hy (hm.hasLaw.integrable_comp hf)
    intro X hx
    rw [he X hx]
    refine Eq.trans ?_ (hg.hasLaw.integral_comp
      (test_int hx.linear (hm.hasLaw.integrable_comp hf)).aestronglyMeasurable)
    apply integral_congr_ae
    filter_upwards [hinv] with z hz
    change j (g z) = z at hz
    simp only [Function.comp_apply,hz]
  exact EventuallyEq.trans (hg.quasiMeasurePreserving.ae hh) (hinv.fun_comp F)

theorem backward_inv (hT : 0 < T) : backward T ∘ backward T =ᵐ[noiseLaw T] id := by
  filter_upwards [W_zero T] with ω hw
  ext k r
  have ht : T-T*r ∈ Icc 0 T := ⟨sub_nonneg.mpr (mul_le_of_le_one_right hT.le r.2.2),
    sub_le_self _ (mul_nonneg hT.le r.2.1)⟩
  change (ω k 1 - ω k (posTime T (T-T*((1:U):ℝ)))) -
    (ω k 1 - ω k (posTime T (T-T*(posTime T (T-T*r):ℝ)))) = ω k r
  rw [show ((1:U):ℝ) = 1 from rfl,mul_one,sub_self,posTime_zero,hw,
    posTime_val hT ht,mul_div_cancel₀ _ hT.ne',sub_sub_cancel,posTime_mul hT]
  ring

def extract (S T : ℝ) (ω : Ω) : Ω × Ω :=
  (insertBlock S 0 (S+T) ω,fun k =>
    ⟨fun r => ω k (posTime (S+T) (S+T*r)) - ω k (posTime (S+T) S),
    ((ω k).continuous.comp (continuous_projIcc.comp (by fun_prop))).sub continuous_const⟩)

theorem extract_meas (S T : ℝ) : Measurable (extract S T) :=
  (block_meas (insert_cyl S 0 (S+T))).prodMk (Measurable.of_eval fun k =>
    ContinuousMap.measurable_iff_eval.mpr fun r => inc_meas _ _ _)

theorem extract_inv (hS : 0 < S) (hT : 0 < T) :
    extract S T ∘ concat S T =ᵐ[jointNoise S T] id := by
  have h := add_pos hS hT
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := noiseLaw S)).ae (W_zero T)] with p hp
  change ∀ k, p.2 k 0 = 0 at hp
  have he (k : ℕ) (t : ℝ) (ht : t ∈ Icc 0 (S+T)) :
      concat S T p k (posTime (S+T) t) = p.1 k (posTime S t) + p.2 k (posTime T (t-S)) := by
    change p.1 k (posTime S ((S+T)*(posTime (S+T) t:ℝ)-0)) +
      p.2 k (posTime T ((S+T)*(posTime (S+T) t:ℝ)-S)) = _
    rw [posTime_val h ht,mul_div_cancel₀ _ h.ne',sub_zero]
  apply Prod.ext
  · ext k r
    change concat S T p k (posTime (S+T) (S*r-0)) = p.1 k r
    have hu := mul_le_of_le_one_right hS.le r.2.2
    rw [sub_zero,he _ _ ⟨mul_nonneg hS.le r.2.1,by linarith⟩,posTime_mul hS,
      posTime_left hT (sub_nonpos.mpr hu),hp,add_zero]
  ext k r
  change concat S T p k (posTime (S+T) (S+T*r)) - concat S T p k (posTime (S+T) S) = p.2 k r
  have ht := mul_nonneg hT.le r.2.1
  rw [he _ _ ⟨by positivity,add_le_add_right (mul_le_of_le_one_right hT.le r.2.2) _⟩,
    he _ _ ⟨hS.le,le_add_of_nonneg_right hT.le⟩,posTime_right hS (le_add_of_nonneg_right ht),
    posTime_end hS,add_sub_cancel_left,posTime_mul hT,sub_self,posTime_zero,hp]
  ring

end KPZJT.Robin
