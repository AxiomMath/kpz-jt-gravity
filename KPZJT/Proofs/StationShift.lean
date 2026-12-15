import KPZJT.Proofs.StationStochastic
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}


def tent (x : U) : Profile := ⟨fun y => min (x:ℝ) (y:ℝ),by fun_prop⟩

theorem tent_cont : Continuous tent :=
  ContinuousMap.continuous_of_continuous_uncurry _
    ((continuous_subtype_val.comp continuous_fst).min (continuous_subtype_val.comp continuous_snd))

theorem tent_norm (x : U) : ‖tent x‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  intro y
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ tent x y from le_min x.2.1 y.2.1)]
  exact (min_le_left ..).trans x.2.2

def slide (c : ℝ) (x : U) (f : Profile) := f + c • tent x

theorem slide_cont (c : ℝ) : Continuous (Function.uncurry (slide c)) :=
  continuous_snd.add ((continuous_const (y := c)).smul (tent_cont.comp continuous_fst))

def scaledTent (x : U) : Profile := (x:ℝ)⁻¹ • tent x

def residual (x : U) (f : Profile) := f - f x • scaledTent x

theorem independent_residual (L : ℝ) {x : U} (hx : 0 < (x:ℝ)) :
    IndepFun (fun f : Profile => f x) (residual x) (wienerLaw L 1) := by
  classical
  let X : Unit → Profile → ℝ := fun _ f => f x
  let Y : U → Profile → ℝ := fun t f => f t - scaledTent x t * f x
  have hgp : IsGaussianProcess (Sum.elim X Y) (wienerLaw L 1) := by
    apply (gaussian_wiener L 1).of_isGaussianProcess
    rintro (_ | t)
    · exact ⟨{x}, { toFun := fun z => z ⟨x, by simp⟩
                    map_add' := by simp
                    map_smul' := by simp }, fun _ => rfl⟩
    · refine ⟨{t,x}, { toFun := fun z => z ⟨t, by simp⟩ - scaledTent x t * z ⟨x, by simp⟩
                       map_add' := by intros; simp; ring
                       map_smul' := by intros; simp; ring }, fun _ => rfl⟩
  have hw := isWienerMeasure_wienerMeasure (1 * L).toNNReal
  have hind : IndepFun (fun f t => X t f) (fun f t => Y t f) (wienerLaw L 1) := by
    apply hgp.indepFun_of_covariance_eq_zero
    · intro t; exact (continuous_eval_const x).aemeasurable
    · intro t; unfold Y; fun_prop
    intro u t
    unfold X Y wienerLaw
    rw [covariance_fun_sub_right (hw.hasGaussianLaw_eval x).memLp_two
      (hw.hasGaussianLaw_eval t).memLp_two ((hw.hasGaussianLaw_eval x).memLp_two.const_mul _),
      covariance_const_mul_right,hw.covariance_eval,hw.covariance_eval,min_self]
    simp only [scaledTent,ContinuousMap.smul_apply,smul_eq_mul,tent,ContinuousMap.coe_mk]
    field_simp
    ring
  have h := hind.comp (measurable_pi_apply ()) measurable_id
  have hy : (fun f t => Y t f) = fun f t => residual x f t := by
    ext f t
    simp [Y,residual,mul_comm]
  rw [hy] at h
  unfold IndepFun Kernel.IndepFun
  rw [profile_comap (residual x)]
  exact h

def shiftWeight (v d y : ℝ) := Real.exp (d*y - d^2*v/2)

theorem gaussian_shift {v : ℝ≥0} (hv : 0 < v) (d : ℝ) :
    (gaussianReal 0 v).withDensity (fun y => ENNReal.ofReal (shiftWeight v d y)) =
      (gaussianReal 0 v).map (fun y => y + d*v) := by
  have hm : Measurable (fun y => ENNReal.ofReal (shiftWeight v d y)) := by
    unfold shiftWeight
    fun_prop
  rw [gaussianReal_map_add_const,zero_add,gaussianReal_of_var_ne_zero _ hv.ne',
    gaussianReal_of_var_ne_zero _ hv.ne',← withDensity_mul _ (measurable_gaussianPDF ..) hm]
  congr 1
  ext y
  rw [Pi.mul_apply,gaussianPDF,gaussianPDF,← ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..),
    gaussianPDFReal,gaussianPDFReal,shiftWeight,mul_assoc,← Real.exp_add]
  have hv' : 0 < (v:ℝ) := hv
  congr 3
  field_simp
  ring

theorem wiener_slide (hL : 0 < L) (d : ℝ) {x : U} (hx : 0 < (x:ℝ)) :
    (wienerLaw L 1).withDensity (fun f => ENNReal.ofReal (shiftWeight (L*x) d (f x))) =
      (wienerLaw L 1).map (slide (d*L) x) := by
  let P := wienerLaw L 1
  let v : ℝ≥0 := (1*L).toNNReal * ⟨x,x.2.1⟩
  have hv : (v:ℝ) = L*x := by rw [show (v:ℝ) = ((1*L).toNNReal:ℝ)*x from rfl,one_mul,Real.coe_toNNReal L hL.le]
  have hv' : 0 < v := show 0 < (v:ℝ) by rw [hv]; exact mul_pos hL hx
  let E (f : Profile) := f x
  let F (f : Profile) := (E f,residual x f)
  let G (p : ℝ × Profile) := p.2 + p.1 • scaledTent x
  let H (y : ℝ) := ENNReal.ofReal (shiftWeight (L*x) d y)
  have he : Measurable E := ContinuousMap.measurable_eval x
  have hr : Measurable (residual x) := measurable_id.sub (he.smul measurable_const)
  have hf : Measurable F := he.prodMk hr
  have hg : Measurable G := measurable_snd.add (measurable_fst.smul measurable_const)
  have hh : Measurable H := by unfold H shiftWeight;fun_prop
  have h1 : P.map F = (gaussianReal 0 v).prod (P.map (residual x)) := by
    have ha := (independent_residual L hx).map_prod_eq_prod_map_map he.aemeasurable hr.aemeasurable
    exact ha.trans (congrArg (·.prod (P.map (residual x))) (map_eval_wienerMeasure _ x))
  have h2 : (P.withDensity (fun f => H (E f))).map F =
      ((gaussianReal 0 v).withDensity H).prod (P.map (residual x)) := by
    have : IsProbabilityMeasure (P.map (residual x)) := (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).mpr (wienerLaw_prob ..)
    rw [prod_withDensity_left hh,← h1]
    ext S hS
    rw [Measure.map_apply hf hS,withDensity_apply _ (hf hS),withDensity_apply _ hS,
      setLIntegral_map hS (show Measurable (fun a : ℝ × Profile => H a.1) from hh.comp measurable_fst) hf]
  have h3 : (gaussianReal 0 v).withDensity H = (gaussianReal 0 v).map (fun y => y+d*v) := by
    unfold H
    rw [← hv,gaussian_shift hv']
  let k (y : ℝ) := y+d*v
  have hk : Measurable k := measurable_id.add_const _
  have h4 : (P.withDensity (fun f => H (E f))).map F = (P.map F).map (Prod.map k id) := by
    rw [h2,h3,h1,← Measure.map_prod_map _ _ hk measurable_id,Measure.map_id]
  have h5 : G ∘ F = id := by ext f t;simp [G,F,residual,E]
  have h6 : (G ∘ Prod.map k id) ∘ F = slide (d*L) x := by
    ext f t
    simp only [Function.comp_apply,G,F,E,Prod.map_apply,id_eq,residual,k,slide,
      ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,
      scaledTent,hv]
    field_simp
    ring
  have h7 := congrArg (Measure.map G) h4
  rw [Measure.map_map hg hf,h5,Measure.map_id,Measure.map_map hg (hk.prodMap measurable_id),
    Measure.map_map (hg.comp (hk.prodMap measurable_id)) hf,h6] at h7
  exact h7



def move (L d e : ℝ) (x : U) : Point → Point := Prod.map (slide (d*L) x) (slide (e*L) x)

def charge (d e : ℝ) (x : U) (z : Point) := Real.exp (d*z.1 x + e*z.2 x)

def scale (L d e : ℝ) := (d^2+e^2)*L/2

theorem move_cont (L d e : ℝ) : Continuous (Function.uncurry (move L d e)) :=
  ((slide_cont (d*L)).comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
    ((slide_cont (e*L)).comp (continuous_fst.prodMk continuous_snd.snd))

theorem charge_cont (d e : ℝ) : Continuous (Function.uncurry (charge d e)) :=
  ((continuous_const.mul (continuous_snd.fst.eval continuous_fst)).add
    (continuous_const.mul (continuous_snd.snd.eval continuous_fst))).rexp

theorem slide_integral (hL : 0 < L) (d e : ℝ) {x : U} (hx : 0 < (x:ℝ))
    {F : Point → ℝ} (hf : Measurable F) :
    (∫ z, charge d e x z * F z ∂layerLaw L) =
      ∫ z, Real.exp (scale L d e * x) * F (move L d e x z) ∂layerLaw L := by
  have hm (d : ℝ) : Measurable (slide (d*L) x) :=
    ((slide_cont (d*L)).comp (continuous_const.prodMk continuous_id)).measurable
  let W (d : ℝ) (f : Profile) := ENNReal.ofReal (shiftWeight (L*x) d (f x))
  have hw (d : ℝ) : Measurable (W d) := by
    exact (show Continuous (fun f : Profile => shiftWeight (L*x) d (f x)) by unfold shiftWeight;fun_prop).measurable.ennreal_ofReal
  let G (z : Point) := W d z.1 * W e z.2
  have hg : Measurable G := ((hw d).comp measurable_fst).mul ((hw e).comp measurable_snd)
  have he : (layerLaw L).map (move L d e x) = (layerLaw L).withDensity G := by
    rw [layerLaw,move,← Measure.map_prod_map _ _ (hm d) (hm e),← wiener_slide hL d hx,
      ← wiener_slide hL e hx]
    exact prod_withDensity (hw d) (hw e)
  have hfin : ∀ᵐ z ∂layerLaw L, G z < ∞ := ae_of_all _ fun z =>
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  rw [integral_const_mul,← integral_map (show Measurable (move L d e x) from (hm d).prodMap (hm e)).aemeasurable hf.aestronglyMeasurable,he,
    integral_withDensity_eq_integral_toReal_smul₀ hg.aemeasurable hfin,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [G,W,shiftWeight,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le,
    smul_eq_mul,← mul_assoc,← Real.exp_add,charge,scale]
  congr 2
  ring

end Station
end KPZJT.Robin
