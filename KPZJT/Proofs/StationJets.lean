import KPZJT.Proofs.StationDifferential
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}


def bias (u v : ℝ) : Scene := fun f x z => 1/2-v+(u+v)*tail 1 (-gap z) x-tail f z.1 x

def curvature (L u v : ℝ) : Scene := fun f x z =>
  L*(bias u v f x z ^ 2 + (u+v)*(tail 1 (-gap z) x ^ 2 - tail 1 (-gap z) x) -
    tail f z.1 x + tail f z.1 x ^ 2) - (u+v)*dens 1 (-gap z) x + dens f z.1 x

def base (L u v : ℝ) : Scene := fun f _ z => rho L u v z * (mass f z.1)⁻¹

def firstField (L u v : ℝ) : Scene := fun f x z => L * base L u v f x z * bias u v f x z

def second (L u v : ℝ) : Scene := fun f x z => L * base L u v f x z * curvature L u v f x z

def current (L u v : ℝ) : Scene := fun f x z =>
  rho L u v z * (mass 1 (-gap z))⁻¹ * tail f z.1 x

def flux (L u v : ℝ) : Scene := fun f x z =>
  rho L u v z * (mass 1 (-gap z))⁻¹ *
    (L*(2*v*tail f z.1 x - 2*(u+v+1)*tail 1 (-gap z) x * tail f z.1 x + tail f z.1 x ^ 2) -
    dens f z.1 x)

theorem nice_bias (u v : ℝ) : Nice (bias u v) :=
  ((Nice.const (1/2-v)).add (Nice.qt.coeff (u+v))).sub Nice.pt

theorem nice_curvature (L u v : ℝ) : Nice (curvature L u v) :=
  ((((((nice_bias u v).sq.add ((Nice.qt.sq.sub Nice.qt).coeff (u+v))).sub Nice.pt).add
    Nice.pt.sq).coeff L).sub (Nice.qd.coeff (u+v))).add Nice.pd

theorem nice_base (hL : 0 < L) (u v : ℝ) : Nice (base L u v) :=
  (Nice.law hL u v).mul Nice.ip

theorem nice_first (hL : 0 < L) (u v : ℝ) : Nice (firstField L u v) :=
  ((nice_base hL u v).coeff L).mul (nice_bias u v)

theorem nice_second (hL : 0 < L) (u v : ℝ) : Nice (second L u v) :=
  ((nice_base hL u v).coeff L).mul (nice_curvature L u v)

theorem nice_current (hL : 0 < L) (u v : ℝ) : Nice (current L u v) :=
  ((Nice.law hL u v).mul Nice.iq).mul Nice.pt

theorem nice_flux (hL : 0 < L) (u v : ℝ) : Nice (flux L u v) :=
  ((Nice.law hL u v).mul Nice.iq).mul
    (((((Nice.pt.coeff (2*v)).sub ((Nice.qt.coeff (2*(u+v+1))).mul Nice.pt)).add
      Nice.pt.sq).coeff L).sub Nice.pd)

theorem move_fst (L d e : ℝ) (x : U) (z : Point) :
    (move L d e x z).1 = slide (d*L) x z.1 := rfl

theorem base_jet (hL : 0 < L) (u v : ℝ) : Jet L 1 0 (base L u v) (firstField L u v) := by
  intro f hf z x hx
  have hh := (slide_rho_deriv hx hL u v 1 0 z).mul (slide_inv_deriv hx (1*L) hf z.1)
  refine hh.congr_deriv ?_
  simp only [firstField,base,bias,scale,move_fst]
  ring

theorem bias_deriv (L u v : ℝ) {f : Profile} (hf : Strict f) (z : Point)
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => bias u v f (clamp t) (move L 1 0 (clamp t) z))
      (curvature L u v f (clamp x) (move L 1 0 (clamp x) z) -
        L * bias u v f (clamp x) (move L 1 0 (clamp x) z)^2) x := by
  have hq := slide_tail_deriv hx ((0-1)*L) strict_one (-gap z)
  have hp := slide_tail_deriv hx (1*L) hf z.1
  refine (((hq.const_mul (u+v)).const_add (1/2-v)).sub hp).congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · filter_upwards with t
    simp only [Pi.sub_apply,bias,moved_gap,move_fst]
  simp only [curvature,bias,moved_gap,move_fst]
  ring

theorem first_jet (hL : 0 < L) (u v : ℝ) : Jet L 1 0 (firstField L u v) (second L u v) := by
  intro f hf z x hx
  refine ((((base_jet hL u v) _ hf z x hx).const_mul L).mul (bias_deriv L u v hf z hx)).congr_deriv ?_
  unfold firstField second
  ring

theorem current_jet (hL : 0 < L) (u v : ℝ) : Jet L (-1) 1 (current L u v) (flux L u v) := by
  intro f hf z x hx
  have hq := slide_inv_deriv hx ((1- -1)*L) strict_one (-gap z)
  have hp := slide_tail_deriv hx (-1*L) hf z.1
  simp_rw [current,flux,moved_gap,move_fst]
  have hh := ((slide_rho_deriv hx hL u v (-1) 1 z).mul hq).mul hp
  refine hh.congr_deriv ?_
  simp only [moved_gap,scale,Pi.mul_apply]
  ring

end Station
end KPZJT.Robin
