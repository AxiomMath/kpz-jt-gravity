import KPZJT.Proofs.BarnesDescent
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace KPZJT

variable {d : ℕ}

namespace BarnesDescent

def dummy : ℝ → ℂ := (Ioc (0:ℝ) 1).indicator (fun _ => 1)

theorem dummy_int : Integrable dummy := by
  rw [dummy,integrable_indicator_iff measurableSet_Ioc]
  exact integrableOn_const (by simp)

theorem dummy_mass : (∫ t, dummy t) = 1 := by
  rw [dummy,integral_indicator measurableSet_Ioc]
  simp [Measure.real]

def collapse (i : Fin (d+1)) (f : (Fin (d+1) → ℝ) → ℂ) (s : Fin (d+1) → ℝ) :=
  dummy (s i) * ∫ t : ℝ, f (Function.update s i t)

theorem collapse_integral (i : Fin (d+1)) {f : (Fin (d+1) → ℝ) → ℂ} (hf : Integrable f) :
    Integrable (collapse i f) ∧ (∫ s, collapse i f s) = ∫ s, f s := by
  let e : ℝ × (Fin d → ℝ) ≃ᵐ (Fin (d+1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have hem : MeasurePreserving e := (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm _
  have hf' := hem.integrable_comp_of_integrable hf
  rw [Measure.volume_eq_prod] at hf'
  have he (p : ℝ × (Fin d → ℝ)) (t : ℝ) : Function.update (e p) i t = e (t,p.2) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply]
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Function.update_of_ne hj]
  have hc : collapse i f ∘ e = fun p => dummy p.1 * (∫ t : ℝ, (f ∘ e) (t,p.2)) := by
    funext p
    have hi : e p i = p.1 := by simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp only [Function.comp_apply,collapse,he,hi]
  constructor
  · rw [← hem.integrable_comp_emb e.measurableEmbedding,hc,Measure.volume_eq_prod]
    exact dummy_int.mul_prod hf'.integral_prod_right
  rw [← hem.integral_comp' (collapse i f),← hem.integral_comp' f,Measure.volume_eq_prod]
  change (∫ p, (collapse i f ∘ e) p ∂volume.prod volume) =
    ∫ p, (f ∘ e) p ∂volume.prod volume
  rw [hc]
  refine (integral_prod_mul dummy (fun s => ∫ t : ℝ, (f ∘ e) (t,s))).trans ?_
  rw [dummy_mass,one_mul,integral_prod_symm _ hf']

end BarnesDescent
end KPZJT
