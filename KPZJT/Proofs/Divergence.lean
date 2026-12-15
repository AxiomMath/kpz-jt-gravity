import KPZJT.Proofs.Kernel

noncomputable section

open MeasureTheory
open scoped ENNReal
namespace KPZJT

variable {L : ℝ} {d : ℕ}

theorem continuous_amplitudeVertices (i : Fin (d+1)) :
    Continuous (fun w : AmplitudePoints d => amplitudeVertices w i) := by
  cases i using Fin.cases with
  | zero => simp only [amplitudeVertices, Fin.cons_zero]; fun_prop
  | succ i => simp only [amplitudeVertices, Fin.cons_succ]; fun_prop

theorem continuous_amplitudeIntegrand (p : Partition L d) (u v : ℂ) (lam : Fin d → ℂ) :
    Continuous (amplitudeIntegrand p u v lam) := by
  let z := fun i (w : AmplitudePoints d) => amplitudeVertices w i
  have hc (i : Fin d) :
      Continuous (fun w => tiltedJtKernel (lam i) (p.width i) (z i.castSucc w) (z i.succ w)) :=
    (continuous_tiltedJtKernel (p.width_pos i) (lam i)).comp
      (f := fun w => (z i.castSucc w, z i.succ w))
      ((continuous_amplitudeVertices _).prodMk (continuous_amplitudeVertices _))
  have hf : Continuous (fun w : AmplitudePoints d =>
      Complex.exp (-u * w.1 - v * (amplitudeVertices w (Fin.last d)).1)) := by
    have he := continuous_amplitudeVertices (Fin.last d)
    fun_prop
  exact hf.mul (continuous_finsetProd _ fun i _ => hc i)

def amplitudeShift (d : ℕ) : AmplitudePoints d := (1, fun _ => (1,0))

theorem amplitudeVertices_shift (w : AmplitudePoints d) (i : Fin (d+1)) :
    amplitudeVertices (w + amplitudeShift d) i = amplitudeVertices w i + (1,0) := by
  cases i using Fin.cases with
  | zero => simp [amplitudeVertices, amplitudeShift]
  | succ i => simp [amplitudeVertices, amplitudeShift]

theorem amplitude_norm_shift (p : Partition L (d+1)) (u v : ℂ) (lam : Fin (d+1) → ℂ)
    (hs : (u+v).re ≤ 0) (w : AmplitudePoints (d+1)) :
    ‖amplitudeIntegrand p u v lam w‖ <
      ‖amplitudeIntegrand p u v lam (w + amplitudeShift (d+1))‖ := by
  simp only [amplitudeIntegrand, norm_mul, Complex.norm_exp, norm_prod, amplitudeVertices_shift]
  apply mul_lt_mul_of_le_of_lt_of_pos_of_nonneg
  · apply Real.exp_le_exp.mpr
    simp [amplitudeShift, Complex.mul_re] at hs ⊢
    linarith
  · exact Finset.prod_lt_prod_of_nonempty₀
      (fun i _ => tiltedJtKernel_norm_pos (p.width_pos i) _ _ _)
      (fun i _ => tiltedJtKernel_shift (p.width_pos i) _ _ _) Finset.univ_nonempty
  · exact Real.exp_pos _
  · exact Finset.prod_nonneg fun i _ => norm_nonneg _

theorem amplitude_mass_infinite (p : Partition L (d+1)) (u v : ℂ) (lam : Fin (d+1) → ℂ)
    (hs : (u+v).re ≤ 0) : amplitudeMass p u v lam = ⊤ := by
  by_contra hn
  have hi : Integrable (amplitudeIntegrand p u v lam) :=
    ⟨(continuous_amplitudeIntegrand p u v lam).aestronglyMeasurable, lt_top_iff_ne_top.mpr hn⟩
  letI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := jtVolumeHaar
  letI : (volume : Measure (Fin (d+1) → ℝ × ℝ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  letI : (volume : Measure (AmplitudePoints (d+1))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have h := integral_strict_of_everywhere hi.norm (hi.norm.comp_add_right (amplitudeShift (d+1)))
    (amplitude_norm_shift p u v lam hs)
  rw [integral_add_right_eq_self (fun w => ‖amplitudeIntegrand p u v lam w‖) (amplitudeShift (d+1))] at h
  exact lt_irrefl _ h

theorem amplitude_divergence : AmplitudeDivergence := by
  intro L _ d p u v lam h
  exact amplitude_mass_infinite p u v _ (by simpa)

end KPZJT
