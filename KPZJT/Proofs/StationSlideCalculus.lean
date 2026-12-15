import KPZJT.Proofs.StationTail
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}

variable {f : Profile} {x : ℝ}

theorem slide_exp_deriv (hx : x ∈ Ioo (0:ℝ) 1) (c : ℝ) :
    HasDerivAt (fun r => Real.exp (c*(clamp r:ℝ))) (c*Real.exp (c*(clamp x:ℝ))) x := by
  simpa only [mul_one,mul_comm] using ((clamp_deriv hx).const_mul c).exp

theorem slide_tailInt_deriv (hx : x ∈ Ioo (0:ℝ) 1) (c : ℝ) (f z : Profile) :
    HasDerivAt (fun r => tailInt f (slide c (clamp r) z) (clamp r))
      (c*tailInt f (slide c (clamp x) z) (clamp x) -
        f (clamp x) * Real.exp (slide c (clamp x) z (clamp x))) x := by
  simp_rw [tailInt_slide,slide_app,min_self,Real.exp_add]
  convert (slide_exp_deriv hx c).mul (tailInt_deriv hx f z) using 1
  ring

theorem slide_mass_deriv (hx : x ∈ Ioo (0:ℝ) 1) (c : ℝ) (f z : Profile) :
    HasDerivAt (fun r => mass f (slide c (clamp r) z))
      (c*tailInt f (slide c (clamp x) z) (clamp x)) x := by
  let H (y : ℝ) := f (clamp y) * Real.exp (z (clamp y) + c*y)
  have hc : Continuous H := (f.continuous.comp clamp_cont).mul
    ((z.continuous.comp clamp_cont).add (continuous_const.mul continuous_id)).rexp
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he := hd.add (slide_tailInt_deriv hx c f z)
  have hh : H x = f (clamp x) * Real.exp (slide c (clamp x) z (clamp x)) := by
    rw [slide_app,min_self,clamp_real (Ioo_subset_Icc_self hx)]
  rw [hh,add_sub_cancel] at he
  apply he.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  simp only [Pi.add_apply,H,mass_slide,tailInt_slide,clamp_real (Ioo_subset_Icc_self hy)]

theorem slide_inv_deriv (hx : x ∈ Ioo (0:ℝ) 1) (c : ℝ) (hf : Strict f) (z : Profile) :
    HasDerivAt (fun r => (mass f (slide c (clamp r) z))⁻¹)
      ((mass f (slide c (clamp x) z))⁻¹ * (-c * tail f (slide c (clamp x) z) (clamp x))) x := by
  refine ((slide_mass_deriv hx c f z).inv (mass_pos hf _).ne').congr_deriv ?_
  unfold tail
  simp only [div_eq_mul_inv,← inv_pow]
  ring

theorem slide_tail_deriv (hx : x ∈ Ioo (0:ℝ) 1) (c : ℝ) (hf : Strict f) (z : Profile) :
    HasDerivAt (fun r => tail f (slide c (clamp r) z) (clamp r))
      (c*(tail f (slide c (clamp x) z) (clamp x) - tail f (slide c (clamp x) z) (clamp x)^2) -
        dens f (slide c (clamp x) z) (clamp x)) x := by
  refine ((slide_inv_deriv hx c hf z).mul (slide_tailInt_deriv hx c f z)).congr_deriv ?_
  unfold tail dens
  ring

theorem moved_gap (L d e : ℝ) (x : U) (z : Point) :
    -gap (move L d e x z) = slide ((e-d)*L) x (-gap z) := by
  ext y
  simp only [move,gap,Prod.map,ContinuousMap.neg_apply,ContinuousMap.sub_apply,slide_app]
  ring

theorem moved_end (L d e : ℝ) (x : U) (z : Point) :
    pathEnd (gap (move L d e x z)) = pathEnd (gap z) + (d-e)*L*x := by
  simp only [pathEnd,move,gap,Prod.map,ContinuousMap.sub_apply,slide_app,show ((1:U):ℝ) = 1 from rfl,
    min_eq_left x.2.2]
  ring

theorem slide_area_deriv (hx : x ∈ Ioo (0:ℝ) 1) (L d e : ℝ) (z : Point) :
    HasDerivAt (fun r => pathArea L (-gap (move L d e (clamp r) z)))
      (pathArea L (-gap (move L d e (clamp x) z)) *
        ((e-d)*L * tail 1 (-gap (move L d e (clamp x) z)) (clamp x))) x := by
  simp_rw [moved_gap,area_mass]
  refine ((slide_mass_deriv hx ((e-d)*L) 1 (-gap z)).const_mul L).congr_deriv ?_
  unfold tail
  have hm := mass_pos strict_one (slide ((e-d)*L) (clamp x) (-gap z))
  generalize mass 1 (slide ((e-d)*L) (clamp x) (-gap z)) = M at *
  field_simp

theorem slide_rho_deriv (hx : x ∈ Ioo (0:ℝ) 1) (hL : 0 < L) (u v d e : ℝ) (z : Point) :
    HasDerivAt (fun r => rho L u v (move L d e (clamp r) z))
      (rho L u v (move L d e (clamp x) z) *
        ((d-e)*L * (-v+(u+v)*tail 1 (-gap (move L d e (clamp x) z)) (clamp x)))) x := by
  have h1 := (slide_area_deriv hx L d e z).rpow_const (p := -(u+v))
    (Or.inl (area_pos hL _).ne')
  have h2 : HasDerivAt (fun r => pathEnd (gap (move L d e (clamp r) z))) ((d-e)*L) x := by
    simp_rw [moved_end]
    simpa only [mul_one] using ((clamp_deriv hx).const_mul ((d-e)*L)).const_add (pathEnd (gap z))
  refine ((h1.mul (h2.const_mul (-v)).exp).div_const (brownianZ L u v)).congr_deriv ?_
  unfold rho layerWeight
  have hp := area_pos hL (-gap (move L d e (clamp x) z))
  rw [Real.rpow_sub_one hp.ne']
  field_simp
  ring

end Station
end KPZJT.Robin
