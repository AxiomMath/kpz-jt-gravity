import KPZJT.Proofs.StationBalance
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}

variable {H : Scene} {f : Profile}

theorem Nice.int_space (h : Nice H) (hf : Strict f) (z : Point) :
    Integrable (fun x => H f x z) :=
  intU ((h.joint hf).comp (continuous_id.prodMk continuous_const))

theorem Nice.int_layer (h : Nice H) (hf : Strict f) (L : ℝ) :
    Integrable (fun z => ∫ x, H f x z) (layerLaw L) :=
  (h.int_prod hf L).integral_prod_right

theorem Nice.swap (h : Nice H) (hf : Strict f) (L : ℝ) :
    (∫ z, ∫ x, H f x z ∂volume ∂layerLaw L) = ∫ x, h.chart L f x := by
  simp_rw [h.apply_chart hf]
  exact (integral_integral_swap (h.int_prod hf L)).symm

theorem correction_eq (L u v : ℝ) (f : Profile) (z : Point) :
    (∫ x, correction L u v f x z) = rho L u v z * (costAt L f (expo z.1) / 2) := by
  have h (x : U) : correction L u v f x z =
      rho L u v z * (((expo z.1 x * f x)^2 / (L * (overlapSpace f (expo z.1))^2))/2) := by
    simp only [correction,dens,expo_apply,mass,div_eq_mul_inv,mul_inv,inv_pow]
    ring
  simp_rw [h,integral_const_mul,integral_div,costAt]

theorem integrated_balance (hL : 0 < L) (u v : ℝ) (hf : Strict f) (z : Point) :
    (∫ x, thermal L u v f x z * f x) =
      (u+v)/(2*L) * (∫ x, shear L u v f x z) +
      (-potential u v 1 1 / 2) * rho L u v z + (∫ x, correction L u v f x z) := by
  obtain ⟨hi,he⟩ := slope_int u v hf z
  have h1 := ((nice_shear hL u v).int_space hf z).const_mul ((u+v)/(2*L))
  have h2 := hi.const_mul (rho L u v z / 2)
  have h3 := (nice_correction hL u v).int_space hf z
  simp_rw [balance hL u v]
  rw [integral_add (f := fun x => (u+v)/(2*L) * shear L u v f x z +
    rho L u v z / 2 * slopeAt u v f x z) (h1.add h2) h3,integral_add h1 h2,
    integral_const_mul,integral_const_mul,he]
  ring

def boundary (L u v : ℝ) :=
  ∫ z, charge (-1) 1 0 z * (rho L u v z * (mass 1 (-gap z))⁻¹) ∂layerLaw L

theorem shear_total (hL : 0 < L) (u v : ℝ) (hf : Strict f) :
    (∫ z, ∫ x, shear L u v f x z ∂volume ∂layerLaw L) = -boundary L u v := by
  have hd := (current_jet hL u v).diff hL (nice_current hL u v) (nice_flux hL u v) hf
  rw [(nice_shear hL u v).swap hf]
  refine hd.integral.trans ?_
  rw [Nice.apply_chart _ hf,Nice.apply_chart _ hf]
  simp [current,tail_zero hf,boundary]

def constantDrift (L u v : ℝ) :=
  (u+v)/(2*L) * (-boundary L u v) +
    (-potential u v 1 1 / 2) * (∫ z, rho L u v z ∂layerLaw L)

theorem drift_eq (hL : 0 < L) (u v : ℝ) (hf : Strict f) :
    overlapSpace ((nice_thermal hL u v).chart L f) f =
      constantDrift L u v + penalty L (tiltedLayerLaw L u v) f := by
  have h1 := ((nice_shear hL u v).int_layer hf L).const_mul ((u+v)/(2*L))
  have h2 := ((integrable_layerWeight hL u v).div_const (brownianZ L u v)).const_mul
    (-potential u v 1 1 / 2)
  have h3 := (nice_correction hL u v).int_layer hf L
  rw [Nice.chart_pair _ hf]
  simp_rw [integrated_balance hL u v hf]
  rw [integral_add (f := fun z => (u+v)/(2*L) * (∫ x, shear L u v f x z) +
      (-potential u v 1 1 / 2) * rho L u v z) (h1.add h2) h3,
    integral_add (g := fun z => (-potential u v 1 1 / 2) * rho L u v z) h1 h2,
    integral_const_mul,integral_const_mul,shear_total hL u v hf,constantDrift,
    penalty,tilt_integral hL u v]
  simp_rw [correction_eq]

end Station
end KPZJT.Robin
