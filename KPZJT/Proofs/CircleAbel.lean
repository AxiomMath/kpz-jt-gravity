import KPZJT.Proofs.CircleTransform
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Real
namespace KPZJT.Geometry.PartitionMass

variable {σ a r t : ℝ}


instance circlePos : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

instance rotation_prob : IsProbabilityMeasure uniformRotation :=
  inferInstanceAs (IsProbabilityMeasure (AddCircle.haarAddCircle (T := 1)))

instance rotation_haar : uniformRotation.IsAddHaarMeasure :=
  inferInstanceAs (Measure.IsAddHaarMeasure (AddCircle.haarAddCircle (T := 1)))

def epsilon (σ a : ℝ) := 2*(π^2-a^2)/σ

theorem epsilon_pos (hσ : 0 < σ) (ha : a ∈ Ioo (0:ℝ) π) : 0 < epsilon σ a :=
  div_pos (mul_pos (by norm_num) (sub_pos.mpr (pow_lt_pow_left₀ ha.2 ha.1.le (by decide)))) hσ

theorem epsilon_limit (hσ : 0 < σ) :
    Tendsto (epsilon σ) (𝓝[<] π) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have hc : Continuous (epsilon σ) := by unfold epsilon;fun_prop
    simpa [epsilon] using (hc.tendsto π).mono_left (nhdsWithin_le_nhds (s := Iio π))
  filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with a ha
  exact epsilon_pos hσ ha

def cutoff (t : ℝ) (φ : CircleDiffeomorphism) := ENNReal.ofReal (Real.exp (-t*circleEnergy φ))

def regulator (t : ℝ) (φ : CircleDiffeomorphism) := ENNReal.ofReal t * cutoff t φ

theorem cutoff_meas (t : ℝ) : Measurable (cutoff t) :=
  (continuous_const.mul continuous_circleEnergy).rexp.measurable.ennreal_ofReal

theorem regulator_meas (t : ℝ) : Measurable (regulator t) :=
  measurable_const.mul (cutoff_meas t)

theorem cutoff_integral (hσ : 0 < σ) (ha : a ∈ Ioo (0:ℝ) π) :
    (∫⁻ φ, cutoff (epsilon σ a) φ ∂unquotientedSchwarzian σ) =
      ENNReal.ofReal ((Real.sqrt (2*π*σ))⁻¹ * (a / Real.sin a * Real.exp (2*a^2/σ))) := by
  have hc : Measurable circleClock :=
    (continuous_snd.prodMk (continuous_pinProfile.comp continuous_fst)).measurable
  have hw := (continuous_const (y := thermalCoefficient σ) |>.mul
    continuous_circleEnergy).rexp.measurable.ennreal_ofReal.comp hc
  have he : Measurable (fun p => ENNReal.ofReal
      (Real.exp (thermalCoefficient σ * circleEnergy (circleClock p)))) := hw
  rw [unquotientedSchwarzian,lintegral_smul_measure,lintegral_map (cutoff_meas _) hc,
    lintegral_withDensity_eq_lintegral_mul _ he (show Measurable (fun p => cutoff (epsilon σ a) (circleClock p)) from (cutoff_meas _).comp hc),smul_eq_mul,
    ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← enhance_lintegral hσ ha]
  let F (η : Profile) := ENNReal.ofReal (Real.exp (a^2*energy σ η))
  have hf : Measurable F := (continuous_const.mul (energy_cont σ)).rexp.measurable.ennreal_ofReal
  have hh : (∫⁻ p : Profile × UnitCircle, F p.1 ∂(bridgeLaw 1 σ 0).prod uniformRotation) =
      ∫⁻ η, F η ∂bridgeLaw 1 σ 0 := measurePreserving_fst.lintegral_comp hf
  refine Eq.trans ?_ hh
  apply lintegral_congr_ae
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (bridgeLaw_endpoints 1 σ 0)] with p hp
  simp only [Pi.mul_apply,cutoff,F,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
    (circleClock_identities zero_lt_one p.1 hp.1 hp.2 p.2).2.2]
  unfold energy epsilon thermalCoefficient
  congr 2
  ring

theorem sin_ratio : Tendsto (fun a => Real.sin a / (π-a)) (𝓝[<] π) (𝓝 1) := by
  have ht : Tendsto (fun a => π-a) (𝓝[<] π) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa [Pi.sub_def] using ((continuous_const (y := π)).sub continuous_id).continuousAt.tendsto
        (x := π) |>.mono_left (nhdsWithin_le_nhds (s := Iio π))
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (sub_pos.mpr ha).ne'
  simpa only [Function.comp_def,Real.sin_pi_sub] using Real.tendsto_sin_div_nhdsNE_zero.comp ht

theorem partition_eq (hσ : 0 < σ) : circlePartition σ =
    2*(π+π)/σ * ((Real.sqrt (2*π*σ))⁻¹ * (π / 1 * Real.exp (2*π^2/σ))) := by
  have h := Real.pi_pos
  rw [circlePartition,Real.rpow_div_two_eq_sqrt _ (by positivity),show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,
    Real.rpow_natCast,Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity : 0 < 2*π).le]
  have h1 := Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2*π)
  have h2 := Real.sq_sqrt hσ.le
  field_simp
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,h1,h2]
  ring

theorem regularized_limit (hσ : 0 < σ) :
    Tendsto (fun a => ∫⁻ φ, regulator (epsilon σ a) φ ∂unquotientedSchwarzian σ)
      (𝓝[<] π) (𝓝 (ENNReal.ofReal (circlePartition σ))) := by
  have ht : Tendsto (fun a => a) (𝓝[<] π) (𝓝 π) := nhdsWithin_le_nhds
  have hh := ((((ht.const_add π).const_mul 2).div_const σ).mul
    (((ht.div sin_ratio one_ne_zero).mul (((ht.pow 2).const_mul 2).div_const σ).rexp).const_mul
      (Real.sqrt (2*π*σ))⁻¹))
  rw [partition_eq hσ]
  refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with a ha
  simp only [regulator,lintegral_const_mul _ (cutoff_meas _),cutoff_integral hσ ha,
    ← ENNReal.ofReal_mul (epsilon_pos hσ ha).le,Function.comp_apply]
  congr 1
  unfold epsilon
  rw [Pi.div_apply,div_div_eq_mul_div]
  ring

end KPZJT.Geometry.PartitionMass
