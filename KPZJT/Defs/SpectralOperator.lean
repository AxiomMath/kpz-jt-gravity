module

public import KPZJT.Defs.SpectralForm
public import KPZJT.Defs.SpectralKernel

/-! Liouville and JT operators and their Brownian-bridge Feynman–Kac kernels. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace LinearPMap NNReal

namespace KPZJT

/-- `eq:intro-H`, L527–535. The reference measure on the JT plane is the product
of the two coordinate Lebesgue measures. -/
scoped instance jtVolumeHaar : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure volume volume

/-- `eq:intro-HH`, L524–526, and `eq:continuum-form`, L3962–3967. Square-root potential. -/
def liouvilleWeight (phi : ℝ) : ℝ := Real.exp (-phi / 2)

/-- `eq:intro-HH`, L524–526. Continuity of the square-root potential in the form domain. -/
theorem continuous_liouvilleWeight : Continuous liouvilleWeight := by
  unfold liouvilleWeight
  fun_prop

/-- `eq:intro-HH`, L524–526. The self-adjoint operator associated to the one-dimensional form. -/
def liouvilleHamiltonian : SpectralL2 ℝ →ₗ.[ℂ] SpectralL2 ℝ :=
  schrodingerOperator (fun _ : Fin 1 => (1 : ℝ)) liouvilleWeight continuous_liouvilleWeight

/-- `eq:intro-HH`, L524–526. Self-adjointness of the form-defined Liouville Hamiltonian. -/
theorem liouvilleHamiltonian_selfAdjoint : IsSelfAdjoint liouvilleHamiltonian :=
  schrodingerOperator_selfAdjoint _ _ _

/-- `eq:intro-HH`, L524–535. The one-dimensional form semigroup. -/
def liouvilleSemigroup (t : ℝ≥0) : SpectralL2 ℝ →L[ℂ] SpectralL2 ℝ :=
  schrodingerSemigroup (fun _ : Fin 1 => (1 : ℝ)) liouvilleWeight continuous_liouvilleWeight t

/-- `eq:intro-H`, L527–531, and `eq:continuum-form`, L3962–3967. The two coordinate directions. -/
def jtDirections : Fin 2 → ℝ × ℝ := ![(1, 0), (0, 1)]

/-- `eq:intro-H`, L527–531, and `eq:continuum-form`, L3962–3967. The square-root potential. -/
def jtWeight (z : ℝ × ℝ) : ℝ := liouvilleWeight z.1

/-- `eq:intro-H`, L527–535. Continuity of the square-root potential in the form domain. -/
theorem continuous_jtWeight : Continuous jtWeight := continuous_liouvilleWeight.comp continuous_fst

/-- `eq:intro-H`, L527–535, and `eq:continuum-form`, L3962–3967. The auxiliary two-dimensional
Hamiltonian with its free second coordinate. -/
def jtHamiltonian : SpectralL2 (ℝ × ℝ) →ₗ.[ℂ] SpectralL2 (ℝ × ℝ) :=
  schrodingerOperator jtDirections jtWeight continuous_jtWeight

/-- `eq:intro-H`, L527–535, and `eq:continuum-form`, L3962–3967. -/
theorem jtHamiltonian_selfAdjoint : IsSelfAdjoint jtHamiltonian :=
  schrodingerOperator_selfAdjoint _ _ _

/-- `eq:intro-H`, L527–535. The form semigroup on the auxiliary two-dimensional space. -/
def jtSemigroup (t : ℝ≥0) : SpectralL2 (ℝ × ℝ) →L[ℂ] SpectralL2 (ℝ × ℝ) :=
  schrodingerSemigroup jtDirections jtWeight continuous_jtWeight t

/-- `thm:bulk-mosco`, L3988–4009. The positive-shift resolvent of the JT Hamiltonian. -/
def jtResolvent (a : ℝ) (ha : 0 < a) : SpectralL2 (ℝ × ℝ) →L[ℂ] SpectralL2 (ℝ × ℝ) :=
  schrodingerResolvent jtDirections jtWeight continuous_jtWeight a ha

/-- eq:bulk-tilted-H, L4087–4103. The continuum drift form on the same form domain
as the untilted JT Hamiltonian. The height tilt λ corresponds to κ = -λ/2. -/
def jtTiltedHamiltonian (kappa : ℝ) : SpectralL2 (ℝ × ℝ) →ₗ.[ℂ] SpectralL2 (ℝ × ℝ) :=
  let V := schrodingerFormDomain jtDirections jtWeight continuous_jtWeight
  let inclusion := schrodingerEmbedding jtDirections jtWeight continuous_jtWeight
  let grad : V →L[ℂ] PiLp 2 (fun _ : Fin 3 => SpectralL2 (ℝ × ℝ)) :=
    (WithLp.sndL 2 ℂ _ _).comp V.subtypeL
  let dPhi := (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 3 => SpectralL2 (ℝ × ℝ)) 0).comp grad
  let dXi := (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 3 => SpectralL2 (ℝ × ℝ)) 1).comp grad
  let drift := (2 * (kappa : ℂ)) • (dPhi + dXi) - (2 * (kappa : ℂ)^2) • inclusion
  schrodingerAssociatedOperator jtDirections jtWeight continuous_jtWeight
    (schrodingerForm jtDirections jtWeight continuous_jtWeight + (innerSL ℂ).bilinearComp inclusion drift)

/-- eq:bulk-tilted-H, L4087–4103. Tilted semigroup action on representatives
via the actual heat kernel. At time zero it has the identity action. -/
def jtTiltedHeatAction (kappa t : ℝ) (f : SpectralL2 (ℝ × ℝ)) (z : ℝ × ℝ) : ℂ :=
  if t = 0 then f z else ∫ y, tiltedJtKernel (-2 * (kappa : ℂ)) t z y * f y

end KPZJT
