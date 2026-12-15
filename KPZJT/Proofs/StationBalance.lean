import KPZJT.Proofs.StationJets
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}


def potential (u v P Q : ℝ) :=
  -P*((1/2-v)^2 - 2*v*(u+v)*Q + (u+v)*(u+v+1)*Q^2) +
  (1-v+(u+v)*Q)*P^2 - 2/3*P^3

def slopePoly (u v P Q p q : ℝ) :=
  p*((1/2-v+(u+v)*Q-P)^2+(u+v)*(Q^2-Q)-P+P^2) -
    (u+v)*q*(2*v*P-2*(u+v+1)*Q*P+P^2)

theorem potential_deriv {x : ℝ} {P Q : ℝ → ℝ} {p q : ℝ}
    (hp : HasDerivAt P (-p) x) (hq : HasDerivAt Q (-q) x) (u v : ℝ) :
    HasDerivAt (fun x => potential u v (P x) (Q x)) (slopePoly u v (P x) (Q x) p q) x := by
  have h1 := ((hq.const_mul (2*v*(u+v))).const_sub ((1/2-v)^2)).add
    ((hq.pow 2).const_mul ((u+v)*(u+v+1)))
  have h2 := ((hq.const_mul (u+v)).const_add (1-v)).mul (hp.pow 2)
  refine (((hp.neg.mul h1).add h2).sub ((hp.pow 3).const_mul (2/3))).congr_deriv ?_
  simp only [slopePoly,Pi.add_apply,Pi.pow_apply,Pi.neg_apply]
  ring

variable {f g : Profile}

def slopeAt (u v : ℝ) : Scene := fun f x z =>
  slopePoly u v (tail f z.1 x) (tail 1 (-gap z) x) (dens f z.1 x) (dens 1 (-gap z) x)

theorem slope_int (u v : ℝ) (hf : Strict f) (z : Point) :
    Integrable (fun x => slopeAt u v f x z) ∧
      (∫ x, slopeAt u v f x z) = -potential u v 1 1 := by
  have hp : Continuous (tail f z.1) :=
    tail_cont continuous_const continuous_const continuous_id (fun _ => hf)
  have hq : Continuous (tail 1 (-gap z)) :=
    tail_cont continuous_const continuous_const continuous_id (fun _ => strict_one)
  have hd : Continuous (dens f z.1) :=
    dens_cont continuous_const continuous_const continuous_id (fun _ => hf)
  have he : Continuous (dens 1 (-gap z)) :=
    dens_cont continuous_const continuous_const continuous_id (fun _ => strict_one)
  let A : Profile := ⟨fun x => potential u v (tail f z.1 x) (tail 1 (-gap z) x), by
    unfold potential;fun_prop⟩
  let B : Profile := ⟨fun x => slopeAt u v f x z,by unfold slopeAt slopePoly;fun_prop⟩
  have hh : D1 A B := fun x hx => potential_deriv (tail_deriv hx f z.1) (tail_deriv hx 1 (-gap z)) u v
  refine ⟨intU B.continuous,hh.integral.trans ?_⟩
  simp only [A,ContinuousMap.coe_mk,tail_zero hf,tail_zero strict_one,tail_one]
  simp [potential]

def thermal (L u v : ℝ) : Scene := fun f x z =>
  (2*L^2)⁻¹ * (charge 1 0 x z * second L u v f x z)

def correction (L u v : ℝ) : Scene := fun f x z =>
  (2*L)⁻¹ * (rho L u v z * dens f z.1 x ^ 2)

def shear (L u v : ℝ) : Scene := fun f x z => charge (-1) 1 x z * flux L u v f x z

theorem nice_thermal (hL : 0 < L) (u v : ℝ) : Nice (thermal L u v) :=
  ((nice_second hL u v).weighted 1 0).coeff _

theorem nice_correction (hL : 0 < L) (u v : ℝ) : Nice (correction L u v) :=
  ((Nice.law hL u v).mul Nice.pd.sq).coeff _

theorem nice_shear (hL : 0 < L) (u v : ℝ) : Nice (shear L u v) :=
  (nice_flux hL u v).weighted (-1) 1

theorem thermal_eq (hL : 0 < L) (u v : ℝ) (f : Profile) (x : U) (z : Point) :
    thermal L u v f x z * f x =
      (2*L)⁻¹ * (rho L u v z * (dens f z.1 x * curvature L u v f x z)) := by
  simp only [thermal,charge,one_mul,zero_mul,add_zero,second,base,dens]
  field_simp

theorem shear_eq (L u v : ℝ) (f : Profile) (x : U) (z : Point) :
    shear L u v f x z = rho L u v z * dens 1 (-gap z) x *
      (L*(2*v*tail f z.1 x - 2*(u+v+1)*tail 1 (-gap z) x * tail f z.1 x + tail f z.1 x ^ 2) -
      dens f z.1 x) := by
  have he : -1*z.1 x + 1*z.2 x = (-gap z) x := by simp [gap];ring
  simp only [shear,charge,he,flux,dens,ContinuousMap.one_apply]
  ring

theorem balance (hL : 0 < L) (u v : ℝ) (f : Profile) (x : U) (z : Point) :
    thermal L u v f x z * f x = (u+v)/(2*L) * shear L u v f x z +
      rho L u v z / 2 * slopeAt u v f x z + correction L u v f x z := by
  rw [thermal_eq hL,shear_eq]
  unfold slopeAt slopePoly curvature bias correction
  field_simp
  ring

end Station
end KPZJT.Robin
