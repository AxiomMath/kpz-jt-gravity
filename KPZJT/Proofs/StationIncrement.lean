import KPZJT.Proofs.StationStep
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}

variable {p : Point} {w : Route} {D : Point → ℝ} {M : ℝ}

theorem valid_int {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    {X : A → Point} (hd : Test D) (hm : ∀ p, valid C p → |D p| ≤ M)
    (hx : Measurable X) (h : ∀ᵐ z ∂μ, valid C (X z)) : Integrable (fun z => D (X z)) μ :=
  (integrable_const M).mono' (hd.meas.comp hx).aestronglyMeasurable
    (h.mono fun _ he => hm _ he)

theorem value_join (hL : 0 < L) (a b : ℝ) (hd : Test D) (hC : 1 ≤ C)
    (hp : valid C p) (hm : ∀ p, valid C p → |D p| ≤ M) (hr : 1 ≤ R) (hS : 0 < S)
    (hT : 0 < T) :
    Integrable (fun ω => guardPair R (orbit hL a b S p ω) *
      ((∫ η, D (advance hL a b T (advance hL a b S p ω) η) ∂noiseLaw T) - M)) (noiseLaw S) ∧
    (∫ ω, guardPair R (orbit hL a b S p ω) *
      ((∫ η, D (advance hL a b T (advance hL a b S p ω) η) ∂noiseLaw T) - M) ∂noiseLaw S)
      ≤ value hL a b D M R p (S+T) := by
  let F := orbit hL a b S p
  let G := orbit hL a b (S+T) p ∘ concat S T
  let H (z : Ω × Ω) := advance hL a b T (advance hL a b S p z.1) z.2
  let P (z : Ω × Ω) := guardPair R (F z.1) * (D (H z)-M)
  have hμ := concat_law hS hT
  have hG : Measurable G := (orbit_meas ..).comp hμ.measurable
  have hh : ∀ᵐ z ∂jointNoise S T, sound C (G z) :=
    hμ.quasiMeasurePreserving.ae (orbit_sound hL a b (add_pos hS hT) hC hp)
  have he : ∀ᵐ z ∂jointNoise S T, atPos (G z) 1 = H z := orbit_last hL a b hS hT p
  have hi : Integrable P (jointNoise S T) := by
    have hH : Measurable H := (atPos_cont 1).measurable.comp (meas_joint (orbit_joint hL a b T)
      ((advance_meas hL a b S p).comp measurable_fst) measurable_snd)
    have hi := (valid_int hd hm ((atPos_cont 1).measurable.comp hG)
      (hh.mono fun _ hz => hz 1)).sub (integrable_const M)
    have hf : Measurable F := orbit_meas ..
    apply hi.norm.mono' ((((guardPair_cont R).measurable.comp (hf.comp measurable_fst)).mul
      ((hd.meas.comp hH).sub measurable_const)).aestronglyMeasurable)
    filter_upwards [he] with z hz
    simp only [Pi.sub_apply,Pi.mul_apply,Function.comp_apply,hz,norm_mul,
      Real.norm_of_nonneg (guardPair_mem ..).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (guardPair_mem ..).2
  have hj : (fun ω => ∫ η, P (ω,η) ∂noiseLaw T) =ᵐ[noiseLaw S]
      fun ω => guardPair R (F ω) * ((∫ η, D (H (ω,η)) ∂noiseLaw T) - M) := by
    filter_upwards [orbit_sound hL a b hS hC hp] with ω hw
    have hg : Integrable (fun η => D (H (ω,η))) (noiseLaw T) :=
      valid_int hd hm (advance_meas hL a b T (advance hL a b S p ω))
        ((orbit_sound hL a b hT hC (hw 1)).mono fun _ h => h 1)
    dsimp only [P]
    rw [integral_const_mul,integral_sub hg (integrable_const _),integral_const,probReal_univ,one_smul]
  refine ⟨hi.integral_prod_left.congr hj,?_⟩
  refine (integral_congr_ae hj).symm.trans_le ?_
  rw [← integral_prod _ hi,value,law_integral hμ (fun ω => pay D M R (orbit hL a b (S+T) p ω)) ((pay_meas hd M R).comp (orbit_meas ..))]
  apply integral_mono_ae hi (pay_int hd hm R hG hh)
  filter_upwards [hh,he,orbit_first hL a b hS hT p] with z hz he hf
  have hu : D (atPos (G z) 1) ≤ M := (le_abs_self _).trans (hm _ (hz 1))
  have hv := guardPair_step (show 0 ≤ R by linarith) (S+T) S (G z)
  change segment (S+T) S (G z) = F z.1 at hf
  rw [hf] at hv
  change guardPair R (F z.1) * (D (H z)-M) ≤ guardPair R (G z) * (D (atPos (G z) 1)-M)
  rw [← he]
  exact mul_le_mul_of_nonpos_right hv (sub_nonpos.mpr hu)

theorem value_step (hL : 0 < L) (a b : ℝ) (hd : Test D) (hC : 1 ≤ C)
    (hp : valid C p) (hm : ∀ p, valid C p → |D p| ≤ M) (hr : 1 ≤ R) (hS : 0 < S)
    (hT : 0 < T) :
    meanRate hL a b D R S p T ≤ T⁻¹ *
      (value hL a b D M R p (S+T) - value hL a b D M R p S) := by
  obtain ⟨hi,hj⟩ := value_join hL a b hd hC hp hm hr hS hT
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub hj le_rfl) (inv_pos.mpr hT).le)
  have hpay := pay_int hd hm R (orbit_meas hL a b S p) (orbit_sound hL a b hS hC hp)
  rw [value,← integral_sub hi hpay,← integral_const_mul]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with ω
  simp only [rate,pay,advance]
  ring

end Station
end KPZJT.Robin
