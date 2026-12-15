import KPZJT.Proofs.Semigroup
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KPZJT.FK
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

theorem Test.D_linear (f : Test E) (e d : E) (a b : ℝ) :
    (f.D (a • e + b • d)).vec = a • (f.D e).vec + b • (f.D d).vec := by
  apply Lp.ext
  filter_upwards [(f.D (a • e + b • d)).vec_ae, (f.D e).vec_ae, (f.D d).vec_ae,
    Lp.coeFn_add (a • (f.D e).vec) (b • (f.D d).vec), Lp.coeFn_smul a (f.D e).vec,
    Lp.coeFn_smul b (f.D d).vec] with x h h₁ h₂ h₃ h₄ h₅
  simp only [h, h₃, Pi.add_apply, h₄, h₅, Pi.smul_apply, h₁, h₂]
  simp only [D, map_add, map_smul]

theorem Test.DD_linear (f : Test E) (e d z : E) (a b : ℝ) :
    ((f.D (a • e + b • d)).D z).vec =
      a • ((f.D e).D z).vec + b • ((f.D d).D z).vec := by
  have he : (f.D (a • e + b • d)).fn = a • (f.D e).fn + b • (f.D d).fn := by
    ext x
    simp only [D,map_add,map_smul,Pi.add_apply,Pi.smul_apply]
  apply Lp.ext
  filter_upwards [((f.D (a • e + b • d)).D z).vec_ae, ((f.D e).D z).vec_ae,
    ((f.D d).D z).vec_ae, Lp.coeFn_add (a • ((f.D e).D z).vec) (b • ((f.D d).D z).vec),
    Lp.coeFn_smul a ((f.D e).D z).vec, Lp.coeFn_smul b ((f.D d).D z).vec]
    with x h h₁ h₂ h₃ h₄ h₅
  simp only [h, h₃, Pi.add_apply, h₄, h₅, Pi.smul_apply, h₁, h₂]
  change fderiv ℝ (f.D (a • e + b • d)).fn x z =
    a • fderiv ℝ (f.D e).fn x z + b • fderiv ℝ (f.D d).fn x z
  rw [he, (((f.D e).differentiable x).hasFDerivAt.const_smul a |>.add
    (((f.D d).differentiable x).hasFDerivAt.const_smul b)).fderiv]
  rfl

namespace Frame

variable (F : Frame E)

def d1 (f : Test E) (b : Sample) : SpectralL2 E := (f.D (F.shift b)).vec
def d2 (f : Test E) (b : Sample) : SpectralL2 E := ((f.D (F.shift b)).D (F.shift b)).vec

theorem d1_eq (f : Test E) (b : Sample) :
    F.d1 f b = pathEnd b.1 • (f.D F.e).vec + pathEnd b.2 • (f.D F.d).vec := f.D_linear .. 

theorem d2_eq (f : Test E) (b : Sample) :
    F.d2 f b =
      (pathEnd b.1)^2 • ((f.D F.e).D F.e).vec +
      (pathEnd b.2)^2 • ((f.D F.d).D F.d).vec +
      (pathEnd b.1*pathEnd b.2) • (((f.D F.e).D F.d).vec + ((f.D F.d).D F.e).vec) := by
  unfold d2 shift
  rw [Test.DD_linear,Test.D_linear,Test.D_linear]
  module

@[fun_prop] theorem continuous_d1 (f : Test E) : Continuous (F.d1 f) := by
  simp_rw [funext (F.d1_eq f)]
  unfold pathEnd
  fun_prop

@[fun_prop] theorem continuous_d2 (f : Test E) : Continuous (F.d2 f) := by
  simp_rw [funext (F.d2_eq f)]
  unfold pathEnd
  fun_prop

end Frame

theorem size_end (b : Sample) : |pathEnd b.1| ≤ bothSize b ∧ |pathEnd b.2| ≤ bothSize b :=
  ⟨(b.1.norm_coe_le_norm _).trans (le_add_of_nonneg_right (norm_nonneg _)),
    (b.2.norm_coe_le_norm _).trans (le_add_of_nonneg_left (norm_nonneg _))⟩

theorem bound_combination (b : Sample) (x y : SpectralL2 E) :
    ‖pathEnd b.1 • x + pathEnd b.2 • y‖ ≤ bothSize b * (‖x‖+‖y‖) := by
  rw [mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]; exact mul_le_mul_of_nonneg_right (size_end b).1 (norm_nonneg _)
  · rw [norm_smul]; exact mul_le_mul_of_nonneg_right (size_end b).2 (norm_nonneg _)

namespace Frame

variable (F : Frame E)
def firstSize (f : Test E) := ‖(f.D F.e).vec‖ + ‖(f.D F.d).vec‖
def secondSize (f : Test E) := F.firstSize (f.D F.e) + F.firstSize (f.D F.d)

theorem d1_bound (f : Test E) (b : Sample) :
    ‖F.d1 f b‖ ≤ bothSize b * F.firstSize f := by
  rw [F.d1_eq]; exact bound_combination .. 

theorem d2_bound (f : Test E) (b : Sample) :
    ‖F.d2 f b‖ ≤ bothSize b ^ 2 * F.secondSize f := by
  have h : F.d2 f b = pathEnd b.1 • F.d1 (f.D F.e) b + pathEnd b.2 • F.d1 (f.D F.d) b :=
    f.DD_linear .. 
  rw [h, secondSize, sq, mul_assoc, mul_add (bothSize b) (F.firstSize _) _]
  exact (bound_combination ..).trans (mul_le_mul_of_nonneg_left
    (add_le_add (F.d1_bound _ _) (F.d1_bound _ _)) (bothSize_nonneg _))

end Frame
end KPZJT.FK
