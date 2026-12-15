import KPZJT.Proofs.FlowGenerator
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff NNReal
namespace KPZJT.FK
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Test

def pot (ℓ : E →L[ℝ] ℝ) (f : Test E) : Test E := f.times (V ℓ) (smoothV ℓ)

theorem D_move (f : Test E) (ℓ : E →L[ℝ] ℝ) (a : ℝ) (z v x : E) :
    (f.move ℓ a z).D v x = (f.D v).move ℓ a z x +
      (a * ℓ v * Real.exp (ℓ z)) • ((f.pot ℓ).move ℓ a z x) := by
  have hd : HasFDerivAt (V ℓ) (Real.exp (-ℓ x) • (-ℓ)) x :=
    ℓ.hasFDerivAt.neg.exp
  have hh := Complex.ofRealCLM.hasFDerivAt.comp x (hd.const_mul (-a)).exp
  have hf := (f.differentiable (x+z)).hasFDerivAt.comp x ((hasFDerivAt_id _).add_const z)
  have h : HasFDerivAt (f.move ℓ a z).fn _ x := hh.mul hf
  have he : Real.exp (ℓ z) * V ℓ (x+z) = V ℓ x := by
    rw [V_add, mul_left_comm, show V ℓ z = Real.exp (-ℓ z) from rfl,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  change fderiv ℝ (f.move ℓ a z).fn x v = _
  rw [h.fderiv, move_apply, move_apply, Complex.real_smul]
  simp only [Function.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, neg_apply,
    smul_eq_mul, Complex.ofRealCLM_apply, shift, D, pot,
    times, survival, ← show V ℓ x = Real.exp (-ℓ x) from rfl]
  rw [← he]
  push_cast
  ring

theorem DD_move (f : Test E) (ℓ : E →L[ℝ] ℝ) (a : ℝ) (z v x : E) :
    ((f.move ℓ a z).D v).D v x = ((f.D v).move ℓ a z).D v x +
      (a * ℓ v * Real.exp (ℓ z)) • (((f.pot ℓ).move ℓ a z).D v x) := by
  let A := (f.D v).move ℓ a z
  let B := (f.pot ℓ).move ℓ a z
  let c := a * ℓ v * Real.exp (ℓ z)
  have he : ((f.move ℓ a z).D v).fn = A.fn + c • B.fn := funext (D_move f ℓ a z v)
  change fderiv ℝ ((f.move ℓ a z).D v).fn x v = _
  rw [he, ((A.differentiable x).hasFDerivAt.add ((B.differentiable x).hasFDerivAt.const_smul c)).fderiv]
  rfl

theorem pot_move (f : Test E) (ℓ : E →L[ℝ] ℝ) (a : ℝ) (z x : E) :
    (f.move ℓ a z).pot ℓ x = Real.exp (ℓ z) • ((f.pot ℓ).move ℓ a z x) := by
  have he : Real.exp (ℓ z) * V ℓ (x+z) = V ℓ x := by
    rw [V_add, mul_left_comm, show V ℓ z = Real.exp (-ℓ z) from rfl,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  change (V ℓ x : ℂ) * ((survival ℓ a x : ℂ) * f (x+z)) =
    Real.exp (ℓ z) • ((survival ℓ a x : ℂ) * ((V ℓ (x+z) : ℂ) * f (x+z)))
  rw [← he, Complex.real_smul, Complex.ofReal_mul]
  ring

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

theorem vec_add_smul (f g h : Test E) (c : ℝ) (he : ∀ x, f x = g x + c • h x) :
    f.vec = g.vec + c • h.vec := by
  apply Lp.ext
  filter_upwards [f.vec_ae,g.vec_ae,h.vec_ae,Lp.coeFn_add g.vec (c • h.vec),
    Lp.coeFn_smul c h.vec] with x hx hy hz h₁ h₂
  simp only [hx, h₁, Pi.add_apply, hy, h₂, Pi.smul_apply, hz, he]

theorem vec_pot_move (f : Test E) (ℓ : E →L[ℝ] ℝ) (a : ℝ) (z : E) :
    ((f.move ℓ a z).pot ℓ).vec = Real.exp (ℓ z) • ((f.pot ℓ).move ℓ a z).vec := by
  apply Lp.ext
  filter_upwards [((f.move ℓ a z).pot ℓ).vec_ae, ((f.pot ℓ).move ℓ a z).vec_ae,
    Lp.coeFn_smul (Real.exp (ℓ z)) ((f.pot ℓ).move ℓ a z).vec] with x hx hy hz
  rw [hx, hz, Pi.smul_apply,hy,pot_move]

end Test
end KPZJT.FK
