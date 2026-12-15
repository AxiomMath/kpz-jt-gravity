import KPZJT.Proofs.SpectralBromwichBounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section

open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace KPZJT

theorem BarnesContourFamily.point_update_of_lt {n : ℕ} (C : BarnesContourFamily n)
    (s : Fin n → ℝ) {i j : Fin n} (h : j < i) (t : ℝ) :
    C.point (Function.update s i t) j = C.point s j := by
  rw [BarnesContourFamily.point, BarnesContourFamily.point, Function.update_of_ne h.ne]
  congr 2
  funext k
  exact C.point_update_of_lt s (k.2.trans h) t
termination_by j.val
decreasing_by exact k.2

theorem BarnesContourFamily.slice_update_of_le {n : ℕ} (C : BarnesContourFamily n)
    (s : Fin n → ℝ) {i j : Fin n} (h : j ≤ i) (t : ℝ) :
    C.slice (Function.update s i t) j = C.slice s j := by
  unfold BarnesContourFamily.slice
  have hp : (fun k : {k : Fin n // k < j} => C.point (Function.update s i t) k.1) =
      (fun k => C.point s k.1) :=
    funext fun k => C.point_update_of_lt s (k.2.trans_le h) t
  rw [hp]

theorem BarnesContourFamily.point_update_same {n : ℕ} (C : BarnesContourFamily n)
    (s : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    C.point (Function.update s i t) i = C.slice s i t := by
  rw [show C.point (Function.update s i t) i = C.slice (Function.update s i t) i (Function.update s i t i) by
    rw [BarnesContourFamily.point,BarnesContourFamily.slice],Function.update_self,C.slice_update_of_le s le_rfl]

theorem BarnesContourFamily.derivative_ae_agrees {d : ℕ}
    {tau : Fin (d+1) → ℝ} {q : BarnesParams (d+1)} {C : BarnesContourFamily (d+1)}
    (hC : BarnesAdmissible tau q C) (s : Fin (d+1) → ℝ) (i : Fin (d+1)) :
    ∀ᵐ t : ℝ, C.derivative i (fun j => C.point s j.1,t) = deriv (C.slice s i) t := by
  obtain ⟨_,_,hγ,_,_,_⟩ := hC.separation s i
  exact hγ.ae_differentiableAt.mono fun t ht => (hC.derivative_agrees s i t ht).deriv.symm

/-- Replacing one coordinate by another integrable section with the same integral preserves
the integral over the whole product. -/
theorem integral_eq_of_integral_update_eq {n : ℕ} (i : Fin (n+1))
    {f g : (Fin (n+1) → ℝ) → ℂ} (hf : Integrable f) (hg : Integrable g)
    (h : ∀ s, (∫ t : ℝ, f (Function.update s i t)) = ∫ t : ℝ, g (Function.update s i t)) :
    (∫ s, f s) = ∫ s, g s := by
  let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n+1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have hem : MeasurePreserving e := (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm _
  have hf' := hem.integrable_comp_of_integrable hf
  have hg' := hem.integrable_comp_of_integrable hg
  rw [← hem.integral_comp' f, ← hem.integral_comp' g,Measure.volume_eq_prod] at *
  change (∫ x, (f ∘ e) x ∂volume.prod volume) = ∫ x, (g ∘ e) x ∂volume.prod volume
  rw [integral_prod_symm _ hf',integral_prod_symm _ hg']
  apply integral_congr_ae
  apply ae_of_all
  intro s
  have hE (t : ℝ) : e (t,s) = Function.update (e (0,s)) i t := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply]
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
      simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Function.update_of_ne hj]
  exact (integral_congr_ae (ae_of_all _ fun t => congrArg f (hE t))).trans
    ((h (e (0,s))).trans (integral_congr_ae (ae_of_all _ fun t => congrArg g (hE t).symm)))

end KPZJT
