import KPZJT.Proofs.FiniteAttraction
import KPZJT.Proofs.AuxConditional
import KPZJT.Defs.FiniteSanity

open scoped BigOperators

namespace KPZJT

theorem asepExpectation_negativeRoots_mono {n : ℕ} {q A C B₁ B₂ D₁ D₂ : ℝ}
    (hR : physicalRoots q ⟨A,B₁,C,D₁⟩) (hS : physicalRoots q ⟨A,B₂,C,D₂⟩)
    (hAC : A*C < 1) (hB : B₁ ≤ B₂) (hD : D₂ ≤ D₁)
    {f : Configuration (n+1) → ℝ} (hf : Monotone f) :
    asepExpectation q (rootRates q ⟨A,B₁,C,D₁⟩) f ≤
      asepExpectation q (rootRates q ⟨A,B₂,C,D₂⟩) f := by
  let R : BoundaryRoots := ⟨A,B₁,C,D₁⟩
  let S : BoundaryRoots := ⟨A,B₂,C,D₂⟩
  have hA : 0 ≤ A := hR.2.2.1
  have hC : 0 ≤ C := hR.2.2.2.1
  have hB₁ : 0 < 1+B₁ := by linarith [hR.2.2.2.2.1]
  have hB₂ : 0 < 1+B₂ := by linarith [hS.2.2.2.2.1]
  have hD₁ : 0 < 1+D₁ := by linarith [hR.2.2.2.2.2.2.1]
  have hD₂ : 0 < 1+D₂ := by linarith [hS.2.2.2.2.2.2.1]
  have hα : 0 ≤ (rootRates q S).α-(rootRates q R).α := sub_nonneg.mpr <|
    div_le_div_of_nonneg_left (sub_nonneg.mpr hR.2.1.le) (by dsimp [S]; positivity) (by dsimp [R,S]; gcongr)
  have hβ : 0 ≤ (rootRates q R).β-(rootRates q S).β := sub_nonneg.mpr <|
    div_le_div_of_nonneg_left (sub_nonneg.mpr hR.2.1.le) (by dsimp [R]; positivity) (by dsimp [R,S]; gcongr)
  have hγ : (rootRates q S).γ-(rootRates q R).γ = C*((rootRates q S).α-(rootRates q R).α) := by
    simp only [R,S,rootRates]
    field_simp
    ring
  have hδ : (rootRates q S).δ-(rootRates q R).δ = A*((rootRates q S).β-(rootRates q R).β) := by
    simp only [R,S,rootRates]
    field_simp
    ring
  refine asepExpectation_mono_of_boundary_currents (rootRates_physical hR) (rootRates_physical hS) ?_ ?_ hf
  · intro i hi τ
    have he : i = 0 := Fin.ext hi
    subst i
    rw [hγ,mul_comm C,mul_assoc]
    exact mul_le_mul_of_nonneg_left (aux_left_conditional hR hAC τ) hα
  · intro i hi τ
    have he : i = Fin.last n := Fin.ext (by simpa only [Fin.val_last] using Nat.add_right_cancel hi)
    subst i
    rw [hδ,mul_comm A,mul_assoc]
    exact mul_le_mul_of_nonpos_left (aux_right_conditional hR hAC τ) (sub_nonpos.mpr (sub_nonneg.mp hβ))

theorem asepExpectation_scaled_aux_mono {L u v r₁ r₂ s₁ s₂ : ℝ} {n : ℕ} (hL : 0 < L)
    (hu : 0 < u+v) (hr₂ : 0 < r₂) (hs₁ : 0 < s₁) (hr : r₂ ≤ r₁) (hs : s₁ ≤ s₂)
    {f : Configuration (n+1) → ℝ} (hf : Monotone f) :
    asepExpectation (qN L (n+1)) (scaledRates L (n+1) u v r₁ s₁) f ≤
      asepExpectation (qN L (n+1)) (scaledRates L (n+1) u v r₂ s₂) f := by
  let q := qN L (n+1)
  have hq : 0 < q := Real.exp_pos _
  have hR := scaledRoots_physical (u := u) (v := v) hL (Nat.succ_pos n) (hr₂.trans_le hr) hs₁
  have hS := scaledRoots_physical (u := u) (v := v) hL (Nat.succ_pos n) hr₂ (hs₁.trans_le hs)
  have hAC : q^v*q^u < 1 := by
    rw [← Real.rpow_add hq,add_comm]
    exact Real.rpow_lt_one hq.le hR.2.1 hu
  exact asepExpectation_negativeRoots_mono hR hS hAC
    (neg_le_neg (Real.rpow_le_rpow_of_exponent_ge hq hR.2.1.le hs))
    (neg_le_neg (Real.rpow_le_rpow_of_exponent_ge hq hR.2.1.le hr)) hf

end KPZJT
