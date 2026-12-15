import KPZJT.Proofs.CircleRadius
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Real
namespace KPZJT.Geometry.PartitionMass

variable {σ a r t : ℝ}

def energy (σ : ℝ) (η : Profile) := 2/σ * (quadraticArea 1 η / (pathArea 1 η)^2)

theorem energy_cont (σ : ℝ) : Continuous (energy σ) :=
  continuous_const.mul ((continuous_quadraticArea 1).div ((continuous_pathArea 1).pow 2)
    fun η => pow_ne_zero 2 (area_pos zero_lt_one η).ne')

theorem energy_nonneg (hσ : 0 < σ) (η : Profile) : 0 ≤ energy σ η := by
  have hq : 0 ≤ quadraticArea 1 η := mul_nonneg zero_le_one
    (intervalIntegral.integral_nonneg zero_le_one fun _ _ => (Real.exp_pos _).le)
  unfold energy
  positivity

def damp (σ a : ℝ) (η : Profile) := Real.exp (-(a^2)*energy σ η)

theorem damp_cont (σ a : ℝ) : Continuous (damp σ a) :=
  (continuous_const.mul (energy_cont σ)).rexp

theorem damp_bound (hσ : 0 < σ) (a : ℝ) (η : Profile) : ‖damp σ a η‖ ≤ 1 := by
  rw [damp,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (energy_nonneg hσ _)

theorem damp_osc (σ a : ℝ) (η : Profile) :
    oscillatorPathWeight 1 σ (selectedFrequency a (pathArea 1 η,pathEnd η)) η = damp σ a η := by
  simp only [oscillatorPathWeight,selectedFrequency,ite_eq_left (area_pos zero_lt_one η),damp,energy]
  congr 1
  ring

theorem selected_endpoint (hσ : 0 < σ) (ha : 0 < a) :
    ((wienerLaw 1 σ).withDensity (fun η => ENNReal.ofReal (damp σ a η))).map pathEnd =
      volume.withDensity (fun b => ENNReal.ofReal (marginal σ a b)) := by
  have hl := selectedAreaEndpointLaw_of_oscillator zero_lt_one hσ ha
    (oscillatorAreaEndpointLaw zero_lt_one hσ)
  simp_rw [damp_osc] at hl
  let d := fun p => ENNReal.ofReal (select σ a p)
  have hd := (select_meas hσ ha).ennreal_ofReal
  have hm : Measurable (fun η => (pathArea 1 η,pathEnd η)) :=
    (continuous_pathArea 1).measurable.prodMk (continuous_eval_const _).measurable
  have he : ((wienerLaw 1 σ).withDensity (fun η => ENNReal.ofReal (damp σ a η))).map pathEnd =
      ((volume.prod volume).withDensity d).map Prod.snd := by
    exact (Measure.map_map measurable_snd hm).symm.trans (congrArg (Measure.map Prod.snd) hl)
  rw [he]
  ext U hU
  rw [Measure.map_apply measurable_snd hU,withDensity_apply _ (measurable_snd hU),
    ← lintegral_indicator (measurable_snd hU),lintegral_prod_symm _
      ((hd.indicator (measurable_snd hU)).aemeasurable),withDensity_apply _ hU,
    ← lintegral_indicator hU]
  apply lintegral_congr
  intro b
  by_cases hb : b ∈ U
  · simpa [indicator,hb,d] using select_lintegral hσ ha b
  simp [indicator, hb]

def pinned (σ a b : ℝ) := ∫ η, damp σ a (bridgeChart b η) ∂bridgeLaw 1 σ 0

theorem pinned_cont (hσ : 0 < σ) (a : ℝ) : Continuous (pinned σ a) := by
  have hc := (damp_cont σ a).comp bridgeChart_joint
  apply continuous_iff_continuousAt.mpr
  intro b
  refine continuousAt_of_dominated (F := fun b η => damp σ a (bridgeChart b η))
    (bound := fun _ => 1) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun b => (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun b => ae_of_all _ fun η => damp_bound hσ a _
  exact ae_of_all _ fun η => (hc.comp (continuous_id.prodMk continuous_const)).continuousAt

theorem pinned_lintegral (hσ : 0 < σ) (a b : ℝ) :
    (∫⁻ η, ENNReal.ofReal (damp σ a (bridgeChart b η)) ∂bridgeLaw 1 σ 0) =
      ENNReal.ofReal (pinned σ a b) := by
  have hc := (damp_cont σ a).comp (bridgeChart_continuous b)
  exact (ofReal_integral_eq_lintegral_ofReal
    (Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun _ => damp_bound hσ a _))
    (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm

theorem endpoint_pinned (hσ : 0 < σ) (a : ℝ) :
    ((wienerLaw 1 σ).withDensity (fun η => ENNReal.ofReal (damp σ a η))).map pathEnd =
      (gaussianReal 0 σ.toNNReal).withDensity (fun b => ENNReal.ofReal (pinned σ a b)) := by
  let G := gaussianReal 0 σ.toNNReal
  let μ := bridgeLaw 1 σ 0
  let F (p : ℝ × Profile) := bridgeChart p.1 p.2
  let D (η : Profile) := ENNReal.ofReal (damp σ a η)
  have hF : Measurable F := bridgeChart_joint.measurable
  have hD : Measurable D := (damp_cont σ a).measurable.ennreal_ofReal
  have he : (G.prod μ).map F = wienerLaw 1 σ := by
    simpa only [mul_one] using bridge_disintegration 1 σ
  have hx : pathEnd ∘ F = Prod.fst := by ext p;simp [pathEnd,F,bridgeChart]
  have hw : ((G.prod μ).withDensity (D ∘ F)).map F = (wienerLaw 1 σ).withDensity D := by
    change ((G.prod μ).withDensity (fun p => D (F p))).map F = _
    rw [map_withDensity_of_ae_eq hF hD (ae_of_all _ fun _ => rfl),he]
  change ((wienerLaw 1 σ).withDensity D).map pathEnd = _
  rw [← hw,Measure.map_map (show Measurable pathEnd from (continuous_eval_const _).measurable) hF,
    hx,map_fst_withDensity_prod _ _ (hD.comp hF)]
  exact congrArg G.withDensity (funext fun b => pinned_lintegral hσ a b)

end KPZJT.Geometry.PartitionMass
