import KPZJT.Proofs.OperatorEquality
import KPZJT.Proofs.FlowKernel

noncomputable section
open MeasureTheory Filter
open scoped Topology LinearPMap ContDiff NNReal
namespace KPZJT.FK

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [FiniteDimensional ℝ E]

theorem potential_eq (F : Frame E) (f : Test E) :
    ((f.times (W F.ℓ) (smoothW F.ℓ)).times (W F.ℓ) (smoothW F.ℓ)).vec = F.potential f := by
  apply Lp.ext
  filter_upwards [((f.times (W F.ℓ) (smoothW F.ℓ)).times (W F.ℓ) (smoothW F.ℓ)).vec_ae,
    (f.times (V F.ℓ) (smoothV F.ℓ)).vec_ae] with x hx hy
  rw [hx,Frame.potential,hy]
  simp only [Test.times,← mul_assoc,← Complex.ofReal_mul,W_sq]

theorem derivative_zero (f : Test E) : (f.D 0).vec = 0 := by
  apply Lp.ext
  filter_upwards [(f.D 0).vec_ae, Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x hx hy
  rw [hx,hy]
  simp [Test.D]

theorem line_generator : line.generator 0 = -liouvilleHamiltonian := by
  apply generator_eq_base (fun _ : Fin 1 => (1 : ℝ)) (W line.ℓ) (smoothW line.ℓ)
  intro f
  rw [Test.ham, potential_eq, Fin.sum_univ_one,Frame.infinitesimal,Frame.laplace]
  change (2*(0 : ℝ)^2) • f.vec + (-2*(0 : ℝ)) • line.grad f +
    (((f.D 1).D 1).vec + ((f.D 0).D 0).vec - line.potential f) = _
  simp [derivative_zero]

theorem plane_ham (f : Test Plane) :
    Test.ham jtDirections (W plane.ℓ) (smoothW plane.ℓ) f =
      plane.potential f - plane.laplace f := by
  rw [Test.ham,potential_eq,Fin.sum_univ_two]
  rfl

theorem plane_generator : plane.generator 0 = -jtHamiltonian := by
  apply generator_eq_base jtDirections (W plane.ℓ) (smoothW plane.ℓ)
  intro f
  rw [plane_ham,Frame.infinitesimal]
  simp

def drift (k : ℝ) :
    schrodingerFormDomain jtDirections jtWeight continuous_jtWeight →L[ℂ] SpectralL2 Plane :=
  let U := schrodingerFormDomain jtDirections jtWeight continuous_jtWeight
  let inclusion := schrodingerEmbedding jtDirections jtWeight continuous_jtWeight
  let g : U →L[ℂ] PiLp 2 (fun _ : Fin 3 => SpectralL2 Plane) :=
    (WithLp.sndL 2 ℂ _ _).comp U.subtypeL
  let dPhi := (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 3 => SpectralL2 Plane) 0).comp g
  let dXi := (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 3 => SpectralL2 Plane) 1).comp g
  (2 * (k : ℂ)) • (dPhi + dXi) - (2 * (k : ℂ)^2) • inclusion

theorem drift_lift (k : ℝ) (f : Test Plane) :
    drift k (Test.domainLift jtDirections (W plane.ℓ) (smoothW plane.ℓ) f) =
      (2*k) • plane.grad f - (2*k^2) • f.vec := by
  change (2*(k : ℂ)) •
    (Test.slots jtDirections (W plane.ℓ) (smoothW plane.ℓ) f (0 : Fin 2).castSucc +
      Test.slots jtDirections (W plane.ℓ) (smoothW plane.ℓ) f (1 : Fin 2).castSucc) -
        (2*(k : ℂ)^2) • f.vec = _
  rw [Test.slots,Fin.lastCases_castSucc,Test.slots,Fin.lastCases_castSucc]
  have hs (c : ℝ) (v : SpectralL2 Plane) : (c : ℂ) • v = c • v :=
    IsScalarTower.algebraMap_smul ℂ c v
  have he (x y : SpectralL2 Plane) :
      (2*(k : ℂ)) • x - (2*(k : ℂ)^2) • y = (2*k) • x - (2*k^2) • y := by
    rw [← hs,← hs (2*k^2)]
    push_cast
    rfl
  exact he (plane.grad f) f.vec

theorem plane_tilted_generator (k : ℝ) : plane.generator k = -jtTiltedHamiltonian k := by
  apply generator_eq_drift jtDirections (W plane.ℓ) (smoothW plane.ℓ) (drift k)
  intro f
  erw [plane_ham,drift_lift k f,Frame.infinitesimal]
  module

theorem line_semigroup (t : ℝ≥0) (f : SpectralL2 ℝ) :
    line.average 0 t f = liouvilleSemigroup t f :=
  semigroup_eq_base (fun _ : Fin 1 => (1 : ℝ)) (W line.ℓ) (smoothW line.ℓ)
    line line_generator t f

theorem plane_semigroup (t : ℝ≥0) (f : SpectralL2 Plane) :
    plane.average 0 t f = jtSemigroup t f :=
  semigroup_eq_base jtDirections (W plane.ℓ) (smoothW plane.ℓ) plane plane_generator t f

end KPZJT.FK

namespace KPZJT
open FK

theorem feynmanKacClaim : FeynmanKacClaim := by
  intro t ht
  constructor
  · intro f hc hs
    have he : compactL2 f hc hs =ᵐ[volume] f :=
      (hc.memLp_of_hasCompactSupport hs).coeFn_toLp
    rw [← line_semigroup]
    refine (line_kernel ht _).trans (ae_of_all _ fun x => integral_congr_ae ?_)
    filter_upwards [he] with y hy
    rw [hy]
    rfl
  · intro f hc hs
    have he : compactL2 f hc hs =ᵐ[volume] f :=
      (hc.memLp_of_hasCompactSupport hs).coeFn_toLp
    rw [← plane_semigroup]
    refine (plane_kernel 0 ht _).trans (ae_of_all _ fun x => integral_congr_ae ?_)
    filter_upwards [he] with y hy
    simp [hy,tiltedJtKernel]

theorem jtTiltedAction_eq (k : ℝ) (t : ℝ≥0) (f : SpectralL2 Plane) :
    plane.average k t f =ᵐ[volume] jtTiltedHeatAction k t f := by
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with h|h
  · subst t
    simp [Frame.average_zero]
    filter_upwards with z
    simp [jtTiltedHeatAction]
  have ht : (0 : ℝ) < t := h
  filter_upwards [plane_kernel k ht f] with x hx
  rw [hx,jtTiltedHeatAction,if_neg ht.ne']

theorem tiltedSemigroupClaim (k : ℝ) : TiltedSemigroupClaim k :=
  ⟨plane.semigroup k, plane.complexLinear k, plane_tilted_generator k, jtTiltedAction_eq k⟩

theorem amplitudeClaim : AmplitudeClaim := amplitudeClaim_of_fk feynmanKacClaim
end KPZJT
