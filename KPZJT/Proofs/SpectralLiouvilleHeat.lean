import KPZJT.Proofs.SpectralHeatKernel
import KPZJT.Proofs.GeometryHartmanWatsonPositive
import KPZJT.Proofs.GeometryMarkov
import KPZJT.Proofs.GeometryAreaEndpointLaw
import KPZJT.Proofs.Wiener
import KPZJT.Proofs.Bridge
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace KPZJT

set_option maxHeartbeats 1000000

private theorem besselImag_neg_parameter (p r : ℝ) : besselImag (-p) r = besselImag p r := by
  unfold besselImag
  simp_rw [mul_neg,neg_mul,Real.cos_neg]

/-- The joint area density, integrated against the Liouville killing weight. -/
def hartmanWatsonLiouvilleKernel (t a b : ℝ) : ℝ :=
  let x := 2*Real.exp (-a/2)
  let y := 2*Real.exp (-b/2)
  (1/2) * ∫ v : ℝ, Real.exp (-Real.exp v/2-(x^2+y^2)*Real.exp (-v)/2) *
    Geometry.hartmanWatson (x*y*Real.exp (-v)) (t/2)

theorem hartmanWatsonLiouvilleKernel_spectral {t a b : ℝ} (ht : 0 < t) :
    hartmanWatsonLiouvilleKernel t a b =
      (2*Real.pi^2)⁻¹ * (∫ s : ℝ, Real.exp (-(t/4)*s^2)*Real.sinh (Real.pi*s)*s *
        (besselImag (s/2) (2*Real.exp (-a/2))*besselImag (s/2) (2*Real.exp (-b/2)))) := by
  let x := 2*Real.exp (-a/2)
  let y := 2*Real.exp (-b/2)
  let K := fun s : ℝ => Real.exp (-(t/4)*s^2)*Real.sinh (Real.pi*s)*s *
    (besselImag (s/2) x * besselImag (s/2) y)
  have h := (hartmanWatson_macdonald_kernel (x := x) (y := y) (t := t/2)
    (by unfold x; positivity) (by unfold y; positivity) (half_pos ht)).2.2
  have hK (s : ℝ) : K (-s) = K s := by
    unfold K
    rw [neg_div, besselImag_neg_parameter, besselImag_neg_parameter, neg_sq,
      mul_neg (Real.pi) s, Real.sinh_neg]
    ring
  have hAbs (s : ℝ) : K |s| = K s := by
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs]
    · rw [abs_of_nonpos hs,hK]
  have hfull : (∫ s, K s) = 2 * ∫ s in Ioi (0 : ℝ), K s := by
    simpa only [hAbs] using integral_comp_abs (f := K)
  have he (s : ℝ) : Real.exp (-((t/2)/2)*s^2)*Real.sinh (Real.pi*s)*s *
      besselImag (s/2) x * besselImag (s/2) y = K s := by
    unfold K
    rw [show (t/2)/2 = t/4 by ring]
    ring
  simp_rw [he] at h
  unfold hartmanWatsonLiouvilleKernel
  change (1/2) * (∫ v : ℝ, Real.exp (-Real.exp v/2-(x^2+y^2)*Real.exp (-v)/2) *
    Geometry.hartmanWatson (x*y*Real.exp (-v)) (t/2)) = (2*Real.pi^2)⁻¹ * ∫ s, K s
  rw [h,hfull]
  field_simp [Real.pi_ne_zero]

private theorem continuous_hartmanWatsonLiouvilleKernel {t : ℝ} (ht : 0 < t) (a : ℝ) :
    Continuous (hartmanWatsonLiouvilleKernel t a) := by
  let x := 2*Real.exp (-a/2)
  let y := fun b : ℝ => 2*Real.exp (-b/2)
  let B := x^2/2
  let H := fun (b v : ℝ) => Real.exp (-Real.exp v/2-(x^2+(y b)^2)*Real.exp (-v)/2) *
    Geometry.hartmanWatson (x*y b*Real.exp (-v)) (t/2)
  have hx : 0 < x := by unfold x; positivity
  have hy (b : ℝ) : 0 < y b := by unfold y; positivity
  have hB : 0 < B := by unfold B; positivity
  have hyc : Continuous y := by unfold y; fun_prop
  have hm (b : ℝ) : Measurable (H b) := by
    have hW := (Geometry.measurable_hartmanWatson (t/2)).comp
      (show Measurable (fun v : ℝ => x*y b*Real.exp (-v)) by fun_prop)
    exact (show Measurable (fun v : ℝ => Real.exp (-Real.exp v/2-(x^2+(y b)^2)*Real.exp (-v)/2)) by
      fun_prop).mul hW
  have hi : Integrable (fun v : ℝ => Real.exp (-v) * Real.exp (-B * Real.exp (-v))) := by
    have h := (integrable_comp_exp (fun r : ℝ => Real.exp (-B*r))).mpr
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hB) 0)
    change Integrable (fun v : ℝ => Real.exp v * Real.exp (-B*Real.exp v)) at h
    change Integrable ((fun v : ℝ => Real.exp v * Real.exp (-B*Real.exp v)) ∘ (fun v : ℝ => -v))
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable
      (g := fun v : ℝ => Real.exp v * Real.exp (-B*Real.exp v)) h
  obtain ⟨C,hC,hW⟩ := Geometry.hartmanWatson_large_bound (half_pos ht)
  have hc : Continuous (fun b => ∫ v, H b v) := continuous_iff_continuousAt.mpr fun b => by
    apply continuousAt_of_dominated (bound := fun v => (C*x*(y b+1))*
      (Real.exp (-v) * Real.exp (-B * Real.exp (-v))))
      (Eventually.of_forall fun b => (hm b).aestronglyMeasurable) _ (hi.const_mul _) _
    · filter_upwards [hyc.continuousAt.eventually (gt_mem_nhds (show y b < y b+1 by linarith))] with b' hbb
      refine ae_of_all _ fun v => ?_
      have hr : 0 ≤ x*y b'*Real.exp (-v) := by positivity
      rw [show H b' v = _ from rfl, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]
      have hexp : Real.exp (-Real.exp v/2-(x^2+(y b')^2)*Real.exp (-v)/2) ≤
          Real.exp (-B*Real.exp (-v)) := by
        apply Real.exp_le_exp.mpr
        dsimp only [B]
        nlinarith only [sq_nonneg (y b'), mul_nonneg (sq_nonneg (y b')) (Real.exp_nonneg (-v)), Real.exp_nonneg v]
      have hW' : |Geometry.hartmanWatson (x*y b'*Real.exp (-v)) (t/2)| ≤
          C*x*(y b+1)*Real.exp (-v) := by
        refine (hW _ hr).trans ?_
        refine (mul_le_of_le_one_right (mul_nonneg hC hr) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr))).trans ?_
        have := mul_le_mul_of_nonneg_right hbb.le (mul_nonneg (mul_nonneg hC hx.le) (Real.exp_nonneg (-v)))
        linarith [show C*(x*y b'*Real.exp (-v)) = y b'*(C*x*Real.exp (-v)) by ring,
          show C*x*(y b+1)*Real.exp (-v) = (y b+1)*(C*x*Real.exp (-v)) by ring]
      exact (mul_le_mul hexp hW' (abs_nonneg _) (Real.exp_nonneg _)).trans_eq (by ring)
    · refine ae_of_all _ fun v => ?_
      have hr : Continuous (fun b : ℝ => x*y b*Real.exp (-v)) :=
        (continuous_const.mul hyc).mul continuous_const
      have he : Continuous (fun b : ℝ => Real.exp (-Real.exp v/2-(x^2+(y b)^2)*Real.exp (-v)/2)) := by
        unfold y
        fun_prop
      have hw : ContinuousAt (fun r => Geometry.hartmanWatson r (t/2)) (x*y b*Real.exp (-v)) :=
        (Geometry.continuousOn_hartmanWatson (half_pos ht)).continuousAt
          (Ici_mem_nhds (show 0 < x*y b*Real.exp (-v) by positivity))
      have hwc : ContinuousAt (fun b => Geometry.hartmanWatson (x*y b*Real.exp (-v)) (t/2)) b :=
        ContinuousAt.comp (g := fun r => Geometry.hartmanWatson r (t/2))
          (f := fun b : ℝ => x*y b*Real.exp (-v)) hw hr.continuousAt
      exact he.continuousAt.mul hwc
  exact hc.const_mul (1/2)

private abbrev varianceTwoAreaEndpointDensity (t r z : ℝ) : ℝ :=
  Geometry.areaEndpointDensity_variance_two t (r,z)

private theorem measurable_varianceTwoAreaEndpointDensity (t : ℝ) :
    Measurable (fun q : ℝ × ℝ => varianceTwoAreaEndpointDensity t q.1 q.2) := by
  have hw := (Geometry.measurable_hartmanWatson (t/2)).comp
    (show Measurable (fun q : ℝ × ℝ => 2*Real.exp (q.2/2)/q.1) by fun_prop)
  exact ((show Measurable (fun q : ℝ × ℝ => (2*q.1)⁻¹*Real.exp (-(1+Real.exp q.2)/q.1)) by
    fun_prop).mul hw).ite (measurableSet_lt measurable_const measurable_fst) measurable_const

private theorem varianceTwoAreaEndpointDensity_nonneg {t : ℝ} (ht : 0 < t) (r z : ℝ) :
    0 ≤ varianceTwoAreaEndpointDensity t r z := by
  unfold varianceTwoAreaEndpointDensity Geometry.areaEndpointDensity_variance_two
  split_ifs with hr
  · exact mul_nonneg (by positivity) (Geometry.hartmanWatson_nonneg (by positivity) (half_pos ht))
  · exact le_rfl

private theorem hartmanWatsonLiouvilleKernel_eq_marginal {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    let F := fun r : ℝ => Real.exp (-(Real.exp (-a))*r) * varianceTwoAreaEndpointDensity t r (a-b)
    IntegrableOn F (Ioi 0) ∧ (∫ r in Ioi (0 : ℝ), F r) = hartmanWatsonLiouvilleKernel t a b := by
  let F := fun r : ℝ => Real.exp (-(Real.exp (-a))*r) * varianceTwoAreaEndpointDensity t r (a-b)
  let c := a-Real.log 2
  let x := 2*Real.exp (-a/2)
  let y := 2*Real.exp (-b/2)
  have hp (v : ℝ) : Real.exp (v+c) = Real.exp v*Real.exp a/2 := by
    rw [Real.exp_add,show c = a-Real.log 2 from rfl,Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ)<2)]
    ring
  have hx : x^2 = 4*Real.exp (-a) := by
    rw [show x = 2*Real.exp (-a/2) from rfl,mul_pow, ← Real.exp_nat_mul]
    norm_num
    ring
  have hy : y^2 = 4*Real.exp (-b) := by
    rw [show y = 2*Real.exp (-b/2) from rfl,mul_pow, ← Real.exp_nat_mul]
    norm_num
    ring
  have hPt (v : ℝ) : Real.exp (v+c) • F (Real.exp (v+c)) =
      (1/2)* (Real.exp (-Real.exp v/2-(x^2+y^2)*Real.exp (-v)/2) *
        Geometry.hartmanWatson (x*y*Real.exp (-v)) (t/2)) := by
    simp only [F,varianceTwoAreaEndpointDensity,Geometry.areaEndpointDensity_variance_two,
      ite_eq_left (Real.exp_pos _),smul_eq_mul]
    have h₁ : -Real.exp (-a)*Real.exp (v+c) = -Real.exp v/2 := by
      rw [hp,Real.exp_neg]
      field_simp [ne_of_gt (Real.exp_pos a)]
    have h₂ : -(1+Real.exp (a-b)) / Real.exp (v+c) = -(x^2+y^2)*Real.exp (-v)/2 := by
      rw [hx,hy,hp,Real.exp_sub,Real.exp_neg,Real.exp_neg,Real.exp_neg]
      field_simp [ne_of_gt (Real.exp_pos a),ne_of_gt (Real.exp_pos b),ne_of_gt (Real.exp_pos v)]
      ring
    have h₃ : 2*Real.exp ((a-b)/2)/Real.exp (v+c) = x*y*Real.exp (-v) := by
      have hExp : Real.exp ((a-b)/2) = Real.exp a*(Real.exp (-a/2)*Real.exp (-b/2)) := by
        rw [← Real.exp_add,← Real.exp_add]
        congr 1
        ring
      rw [hp, hExp, Real.exp_neg]
      dsimp only [x,y]
      field_simp [ne_of_gt (Real.exp_pos a),ne_of_gt (Real.exp_pos v)]
    rw [h₁,h₂,h₃, Real.exp_sub]
    rw [show -(x^2+y^2)*Real.exp (-v)/2 = -((x^2+y^2)*Real.exp (-v)/2) by ring,Real.exp_neg]
    field_simp [ne_of_gt (Real.exp_pos (v+c))]
  change IntegrableOn F (Ioi 0) ∧ (∫ r in Ioi (0 : ℝ), F r) = _
  refine ⟨?_, ?_⟩
  · apply (integrable_comp_exp F).mp
    let H := fun v : ℝ => Real.exp v • F (Real.exp v)
    have hm : AEStronglyMeasurable H volume := by
      have hD := (measurable_varianceTwoAreaEndpointDensity t).comp
        (show Measurable (fun v : ℝ => (Real.exp v,a-b)) by fun_prop)
      exact ((by fun_prop : Measurable (fun v : ℝ => Real.exp v)).smul
        ((by fun_prop : Measurable (fun v : ℝ => Real.exp (-(Real.exp (-a))*Real.exp v))).mul hD)).aestronglyMeasurable
    apply ((measurePreserving_add_right (volume : Measure ℝ) c).integrable_comp hm).mp
    have h := (hartmanWatson_macdonald_kernel (t := t/2) (x := x) (y := y)
      (by unfold x; positivity) (by unfold y; positivity) (half_pos ht)).1
    exact (h.const_mul (1/2 : ℝ)).congr (ae_of_all _ fun v => (hPt v).symm)
  · rw [← integral_comp_exp F, ← integral_add_right_eq_self
      (f := fun v : ℝ => Real.exp v • F (Real.exp v)) c]
    simp_rw [hPt, integral_const_mul, hartmanWatsonLiouvilleKernel]
    rfl

private theorem wienerLaw_map_neg (t variance : ℝ) :
    (wienerLaw t variance).map (fun f : Profile => -f) = wienerLaw t variance := by
  let P := wienerLaw t variance
  let R : Profile × Profile →L[ℝ] Profile × Profile := ContinuousLinearMap.rotation Real.pi
  have hh := congrArg (fun m : Measure (Profile × Profile) => m.map Prod.fst)
    (wiener_rotation t variance Real.pi)
  change ((P.prod P).map R).map Prod.fst = (P.prod P).map Prod.fst at hh
  rw [Measure.map_map measurable_fst R.continuous.measurable] at hh
  have hF : Prod.fst ∘ R = (fun f : Profile => -f) ∘ Prod.fst := by
    funext p
    simp [R,ContinuousLinearMap.rotation_apply]
  rw [hF, ← Measure.map_map continuous_neg.measurable measurable_fst] at hh
  simpa only [Measure.map_fst_prod, measure_univ, one_smul,P] using hh

private def killingWeight (t a : ℝ) (f : Profile) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(Real.exp (-a))*pathArea t f))

private theorem killingWeight_measurable (t a : ℝ) : Measurable (killingWeight t a) :=
  (Real.continuous_exp.comp ((Geometry.continuous_pathArea t).const_mul (-(Real.exp (-a))))).measurable.ennreal_ofReal

private def killedEndpointMeasure (t a : ℝ) : Measure ℝ :=
  ((wienerLaw t 2).withDensity (killingWeight t a)).map (fun f => -pathEnd f)

private def conditionalKillingWeight (t a z : ℝ) : ℝ≥0∞ :=
  ∫⁻ f, killingWeight t a (-bridgeChart z f) ∂bridgeLaw t 2 0

private theorem conditionalKillingWeight_measurable (t a : ℝ) :
    Measurable (conditionalKillingWeight t a) := by
  have hF : Measurable (fun p : ℝ × Profile => -bridgeChart p.1 p.2) := bridgeChart_joint.neg.measurable
  exact ((killingWeight_measurable t a).comp hF).lintegral_prod_right'

private theorem killedEndpointMeasure_gaussian (t a : ℝ) :
    killedEndpointMeasure t a = (gaussianReal 0 (2*t).toNNReal).withDensity (conditionalKillingWeight t a) := by
  let μ := gaussianReal 0 (2*t).toNNReal
  let ν := bridgeLaw t 2 0
  let C : ℝ × Profile → Profile := fun p => bridgeChart p.1 p.2
  let F : ℝ × Profile → Profile := fun p => -C p
  let W := killingWeight t a
  let E : Profile → ℝ := fun f => -pathEnd f
  have hF : Measurable F := bridgeChart_joint.neg.measurable
  have hE : Measurable E := (continuous_eval_const (1 : unitInterval)).neg.measurable
  have hW : Measurable W := killingWeight_measurable t a
  have hmap : (μ.prod ν).map F = wienerLaw t 2 := by
    change (μ.prod ν).map ((fun f : Profile => -f) ∘ C) = _
    rw [← Measure.map_map continuous_neg.measurable bridgeChart_joint.measurable]
    exact (congrArg (fun m : Measure Profile => m.map (fun f => -f)) (bridge_disintegration t 2)).trans
      (wienerLaw_map_neg t 2)
  have hEF : E ∘ F = Prod.fst := by
    funext p
    simp [E,F,C,pathEnd,bridgeChart]
  rw [killedEndpointMeasure, ← hmap, ← Geometry.map_withDensity_of_ae_eq hF hW (ae_of_all _ fun _ => rfl),
    Measure.map_map hE hF,hEF]
  change ((μ.prod ν).withDensity (W ∘ F)).map Prod.fst = _
  exact Geometry.map_fst_withDensity_prod _ _ (hW.comp hF)

private theorem conditionalKillingWeight_eq {t : ℝ} (ht : 0 < t) (a z : ℝ) :
    conditionalKillingWeight t a z = ENNReal.ofReal
      (∫ f, Real.exp (-(Real.exp (-a))*pathArea t (-bridgeChart z f)) ∂wienerLaw t 2) := by
  have hm : Measurable (fun f => killingWeight t a (-bridgeChart z f)) :=
    (killingWeight_measurable t a).comp (bridgeChart_continuous z).neg.measurable
  unfold conditionalKillingWeight bridgeLaw
  rw [lintegral_map hm (bridgeChart_continuous 0).measurable]
  have hb (f : Profile) : bridgeChart z (bridgeChart 0 f) = bridgeChart z f := by
    ext s
    simp [bridgeChart]
  simp_rw [hb]
  have hi := bridgeSurvival_integrable ht a (a+z)
  rw [show a+z-a = z by ring] at hi
  exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => Real.exp_nonneg _)).symm

private theorem gaussianPDFReal_varianceTwoHeatDensity {t : ℝ} (ht : 0 < t) (a z : ℝ) :
    gaussianPDFReal 0 (2*t).toNNReal z = varianceTwoHeatDensity t a (a+z) := by
  rw [gaussianPDFReal,varianceTwoHeatDensity,Real.coe_toNNReal (2*t) (by positivity)]
  have h₁ : 2*Real.pi*(2*t) = 4*Real.pi*t := by ring
  have h₂ : a+z-a = z := by ring
  simp only [h₁,h₂,sub_zero]
  ring

private theorem killedEndpointMeasure_kernel {t : ℝ} (ht : 0 < t) (a : ℝ) :
    killedEndpointMeasure t a = volume.withDensity (fun z => ENNReal.ofReal (liouvilleKernel t a (a+z))) := by
  have hvar : (2*t).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (mul_pos two_pos ht)).ne'
  rw [killedEndpointMeasure_gaussian,gaussianReal_of_var_ne_zero _ hvar,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (conditionalKillingWeight_measurable t a)]
  congr 1
  funext z
  simp only [Pi.mul_apply,gaussianPDF_def,gaussianPDFReal_varianceTwoHeatDensity ht a,
    conditionalKillingWeight_eq ht a]
  rw [← ENNReal.ofReal_mul (varianceTwoHeatDensity_pos ht a (a+z)).le,liouvilleKernel_bridge,
    show a+z-a = z by ring]

private theorem killedEndpointMeasure_hartmanWatson
    {t : ℝ} (ht : 0 < t) (a : ℝ) :
    killedEndpointMeasure t a = volume.withDensity (fun z => ENNReal.ofReal (hartmanWatsonLiouvilleKernel t a (a+z))) := by
  let J : Profile → ℝ × ℝ := fun f => (pathArea t f,pathEnd f)
  let S : ℝ × ℝ → ℝ × ℝ := fun q => (-q.2,q.1)
  let W : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (Real.exp (-(Real.exp (-a))*q.1))
  let D : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (varianceTwoAreaEndpointDensity t q.1 q.2)
  let H : ℝ → ℝ → ℝ := fun z r => Real.exp (-(Real.exp (-a))*r) * varianceTwoAreaEndpointDensity t r (-z)
  let E : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (H q.1 q.2)
  have hJ : Measurable J := (Geometry.continuous_pathArea t).measurable.prodMk (continuous_eval_const _).measurable
  have hS : Measurable S := measurable_snd.neg.prodMk measurable_fst
  have hW : Measurable W := by unfold W; fun_prop
  have hD : Measurable D := (measurable_varianceTwoAreaEndpointDensity t).ennreal_ofReal
  have hE : Measurable E := by
    have h := (measurable_varianceTwoAreaEndpointDensity t).comp
      (measurable_snd.prodMk (measurable_fst.neg) (α := ℝ × ℝ))
    exact ((show Measurable (fun q : ℝ × ℝ => Real.exp (-(Real.exp (-a))*q.2)) by fun_prop).mul h).ennreal_ofReal
  have hS_pres : MeasurePreserving S (volume.prod volume) (volume.prod volume) := by
    have hNeg : MeasurePreserving (fun z : ℝ => -z) volume volume := Measure.measurePreserving_neg volume
    exact (hNeg.prod (MeasurePreserving.id (volume : Measure ℝ))).comp Measure.measurePreserving_swap
  have hDS : (D * W) =ᵐ[volume.prod volume] fun q => E (S q) := by
    refine ae_of_all _ fun q => ?_
    change ENNReal.ofReal (varianceTwoAreaEndpointDensity t q.1 q.2) *
      ENNReal.ofReal (Real.exp (-(Real.exp (-a))*q.1)) = ENNReal.ofReal
        (Real.exp (-(Real.exp (-a))*q.1) * varianceTwoAreaEndpointDensity t q.1 (- -q.2))
    rw [neg_neg,mul_comm,← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hK (z : ℝ) : (∫⁻ r, E (z,r)) = ENNReal.ofReal (hartmanWatsonLiouvilleKernel t a (a+z)) := by
    have hH := hartmanWatsonLiouvilleKernel_eq_marginal ht a (a+z)
    rw [show a-(a+z) = -z by ring] at hH
    change IntegrableOn (H z) (Ioi 0) ∧ (∫ r in Ioi (0 : ℝ), H z r) = _ at hH
    rw [← hH.2,ofReal_integral_eq_lintegral_ofReal hH.1 (ae_of_all _ fun r =>
      mul_nonneg (Real.exp_nonneg _) (varianceTwoAreaEndpointDensity_nonneg ht _ _)), ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun r => ?_
    by_cases hr : 0 < r
    · rw [indicator_of_mem (show r ∈ Ioi 0 from hr)]
    · rw [indicator_of_notMem (show r ∉ Ioi 0 from hr)]
      simp [E,H,varianceTwoAreaEndpointDensity,Geometry.areaEndpointDensity_variance_two,hr]
  change ((wienerLaw t 2).withDensity (fun x => W (J x))).map ((Prod.fst ∘ S) ∘ J) = _
  rw [← Measure.map_map (measurable_fst.comp hS) hJ,
    Geometry.map_withDensity_of_ae_eq hJ hW (ae_of_all _ fun _ => rfl),
    show (wienerLaw t 2).map J = (volume.prod volume).withDensity D from Geometry.areaEndpointLaw_variance_two t ht,
    ← withDensity_mul _ hD hW, ← Measure.map_map measurable_fst hS,
    Geometry.map_withDensity_of_ae_eq hS hE hDS, hS_pres.map_eq,
    Geometry.map_fst_withDensity_prod _ _ hE]
  simp_rw [hK]

/-- The unweighted joint Brownian density identifies the bridge Liouville kernel. -/
theorem liouvilleKernel_eq_hartmanWatson {t : ℝ}
    (ht : 0 < t) (a b : ℝ) : liouvilleKernel t a b = hartmanWatsonLiouvilleKernel t a b := by
  have hc : Continuous (fun z : ℝ => (a,a+z)) := by fun_prop
  have h₁ : Continuous (fun z : ℝ => liouvilleKernel t a (a+z)) :=
    Continuous.comp (g := fun q : ℝ × ℝ => liouvilleKernel t q.1 q.2)
      (f := fun z : ℝ => (a,a+z)) (continuous_liouvilleKernel ht) hc
  have h₂ : Continuous (fun z : ℝ => hartmanWatsonLiouvilleKernel t a (a+z)) :=
    (continuous_hartmanWatsonLiouvilleKernel ht a).comp (continuous_const.add continuous_id)
  have hM := (killedEndpointMeasure_kernel ht a).symm.trans (killedEndpointMeasure_hartmanWatson ht a)
  have hAE := (withDensity_eq_iff_of_sigmaFinite h₁.measurable.ennreal_ofReal.aemeasurable
    h₂.measurable.ennreal_ofReal.aemeasurable).mp hM
  have hEQ : (fun z : ℝ => liouvilleKernel t a (a+z)) = fun z => hartmanWatsonLiouvilleKernel t a (a+z) := by
    apply (h₁.ae_eq_iff_eq h₂ (μ := volume)).mp
    filter_upwards [hAE] with z hz
    have hN : 0 ≤ hartmanWatsonLiouvilleKernel t a (a+z) := by
      rw [← (hartmanWatsonLiouvilleKernel_eq_marginal ht a (a+z)).2]
      exact integral_nonneg (fun _ => mul_nonneg (Real.exp_nonneg _) (varianceTwoAreaEndpointDensity_nonneg ht _ _))
    have h := congrArg ENNReal.toReal hz
    rwa [ENNReal.toReal_ofReal (liouvilleKernel_pos ht a (a+z)).le, ENNReal.toReal_ofReal hN] at h
  simpa only [add_sub_cancel] using congrFun hEQ (b-a)

end KPZJT
