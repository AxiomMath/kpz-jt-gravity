import KPZJT.Proofs.FiniteAWPrefix

open Set MeasureTheory
open scoped Topology BigOperators

namespace KPZJT

set_option maxHeartbeats 900000 in
theorem awIntegrand_factor_last {d : ℕ} (q : ℝ) (R : BoundaryRoots) (m : Fin (d+2) → ℕ)
    (t z : Fin (d+2) → ℂ) :
    let s := t (Fin.last d).castSucc
    let u := t (Fin.last (d+1))
    let x := z (Fin.last d).castSucc
    let y := z (Fin.last (d+1))
    u ≠ 0 → x ≠ 0 → qPochhammer q ((R.A : ℂ)*s*((R.B : ℂ)*s)) ≠ 0 →
    qPochhammer q ((R.A : ℂ)*s*x) ≠ 0 → qPochhammer q ((R.A : ℂ)*s/x) ≠ 0 →
    qPochhammer q ((R.B : ℂ)*s*x) ≠ 0 → qPochhammer q ((R.B : ℂ)*s/x) ≠ 0 →
    awIntegrand q R m t z =
      awIntegrand q R (m ∘ Fin.castSucc) (t ∘ Fin.castSucc) (z ∘ Fin.castSucc) *
        awTransitionDensity q R.A R.B s u x y * awEigenvalue u y ^ m (Fin.last (d+1)) := by
  intro s u x y hu hx hpair hAx hAx' hBx hBx'
  let A := (R.A : ℂ)
  let B := (R.B : ℂ)
  let C := (R.C : ℂ)
  let D := (R.D : ℂ)
  let p := qPochhammer q
  let w := (p (A*C)*p (A*D)*p (B*C)*p (B*D)/p (A*B*C*D)) *
    awPsi q (C/t 0) (D/t 0) (z 0)
  let V := ∏ i : Fin d, awVertex q (t i.castSucc.castSucc / t i.succ.castSucc)
    (z i.castSucc.castSucc) (z i.succ.castSucc)
  let W := ∏ i : Fin (d+1), awEigenvalue (t i.castSucc) (z i.castSucc) ^ m i.castSucc *
    awRho q (z i.castSucc)
  have hpre : awIntegrand q R (m ∘ Fin.castSucc) (t ∘ Fin.castSucc) (z ∘ Fin.castSucc) =
      (w * V * W) * awPsi q (A*s) (B*s) x := by
    unfold awIntegrand
    simp only [Function.comp_apply, Fin.castSucc_zero]
    change w * V * awPsi q (A*s) (B*s) x * W = _
    ac_rfl
  have hfull : awIntegrand q R m t z = (w * V * W) *
      (awVertex q (s/u) x y * awPsi q (A*u) (B*u) y * awRho q y) *
        awEigenvalue u y ^ m (Fin.last (d+1)) := by
    unfold awIntegrand
    rw [Fin.prod_univ_castSucc (f := fun i : Fin (d+1) =>
        awVertex q (t i.castSucc / t i.succ) (z i.castSucc) (z i.succ)),
      Fin.prod_univ_castSucc (f := fun i : Fin (d+2) =>
        awEigenvalue (t i) (z i)^m i * awRho q (z i))]
    simp only [Fin.succ_castSucc]
    change w * (V * awVertex q (s/u) x y) * awPsi q (A*u) (B*u) y *
      (W * (awEigenvalue u y ^ m (Fin.last (d+1)) * awRho q y)) = _
    ac_rfl
  have hF : awTransitionDensity q A B s u x y * awPsi q (A*s) (B*s) x =
      awVertex q (s/u) x y * awPsi q (A*u) (B*u) y * awRho q y :=
    awTransitionDensity_mul_rightPsi q A B s u x y hu hx hpair hAx hAx' hBx hBx'
  rw [hfull,hpre,← hF]
  ac_rfl

theorem awQuartet_last_of_prefix {d : ℕ} (R : BoundaryRoots) (t : Fin (d+2) → ℂ)
    (C : AWFamily (d+2)) (p : Fin (d+1) → ℝ) :
    let s := t (Fin.last d).castSucc
    let u := t (Fin.last (d+1))
    let x := awPoint C.prefix p (Fin.last d)
    awQuartet R t C (Fin.last (d+1)) p = ![(R.A : ℂ)*u,(R.B : ℂ)*u,s*x/u,s/(u*x)] := by
  intro s u x
  rw [awQuartet, dite_eq_right (show (Fin.last (d+1)).val ≠ 0 by simp)]
  rfl

theorem awPulledBack_eq_integrand_mul {d : ℕ} (q : ℝ) (R : BoundaryRoots) (m : Fin (d+1) → ℕ)
    (t : Fin (d+1) → ℂ) (C : AWFamily (d+1)) (θ : Fin (d+1) → ℝ) :
    awPulledBack q R m t C θ = awIntegrand q R m t (awPoint C θ) *
      ∏ i, awDerivative C i (awEarlier θ i) (θ i) := rfl

private theorem awPulledBack_factor_last_of_integrand {d : ℕ} {q : ℝ} {R : BoundaryRoots}
    {t : Fin (d+2) → ℂ} {C : AWFamily (d+2)} (m : Fin (d+2) → ℕ) (p : Fin (d+1) → ℝ) (θ : ℝ)
    (s u x y : ℂ)
    (hi : awIntegrand q R m t (awPoint C (Fin.snoc p θ)) =
      awIntegrand q R (m ∘ Fin.castSucc) (t ∘ Fin.castSucc) (awPoint C.prefix p) *
        awTransitionDensity q R.A R.B s u x y * awEigenvalue u y ^ m (Fin.last (d+1))) :
    awPulledBack q R m t C (Fin.snoc p θ) =
      awPulledBack q R (m ∘ Fin.castSucc) (t ∘ Fin.castSucc) C.prefix p *
        awTransitionDensity q R.A R.B s u x y * awEigenvalue u y ^ m (Fin.last (d+1)) *
          awDerivative C (Fin.last (d+1)) p θ := by
  rw [awPulledBack_eq_integrand_mul, awPulledBack_eq_integrand_mul,hi, Fin.prod_univ_castSucc]
  simp only [awEarlier_snoc_castSucc, awEarlier_snoc_last, Fin.snoc_castSucc, Fin.snoc_last]
  have hD (i : Fin (d+1)) : awDerivative C i.castSucc (awEarlier p i) (p i) =
      awDerivative C.prefix i (awEarlier p i) (p i) := rfl
  simp only [hD]
  ac_rfl

set_option maxHeartbeats 700000 in
theorem awPulledBack_factor_last {d : ℕ} {q : ℝ} {R : BoundaryRoots}
    {t : Fin (d+2) → ℂ} {C : AWFamily (d+2)}
    (hC : AWAdmissible q R t C) (hq : 0 ≤ q) (hq₁ : q < 1) (ht : ∀ i, t i ≠ 0)
    (m : Fin (d+2) → ℕ) (p : Fin (d+1) → ℝ) (hp : inUnitCube p) (θ : ℝ) :
    let s := t (Fin.last d).castSucc
    let u := t (Fin.last (d+1))
    let x := awPoint C.prefix p (Fin.last d)
    let y := C.γ (Fin.last (d+1)) p θ
    awPulledBack q R m t C (Fin.snoc p θ) =
      awPulledBack q R (m ∘ Fin.castSucc) (t ∘ Fin.castSucc) C.prefix p *
        awTransitionDensity q R.A R.B s u x y * awEigenvalue u y ^ m (Fin.last (d+1)) *
          awDerivative C (Fin.last (d+1)) p θ := by
  intro s u x y
  let i₀ : Fin (d+1) := Fin.last d
  let p₀ := awEarlier p i₀
  have hp₀ : inUnitCube p₀ := fun j => hp ⟨j.val,j.isLt.trans i₀.isLt⟩
  have hx : x ∈ awTrace C i₀.castSucc p₀ := ⟨p i₀,hp i₀,rfl⟩
  have hOff := Set.disjoint_left.mp (hC.trace_disjoint_poles i₀.castSucc p₀ hp₀) hx
  have hx₀ : x ≠ 0 := fun h => hOff (Or.inl h)
  have hpairA : (R.A : ℂ)*s*((R.B : ℂ)*s) ∉ qCollision q := by
    rw [show (R.A : ℂ)*s*((R.B : ℂ)*s) = (R.A : ℂ)*R.B*s^2 by ring]
    exact hC.pair_regular_of_winding hq hq₁ i₀.castSucc
  have hpair := (qPochhammer_eq_zero_iff_mem_qCollision hq hq₁ _).not.mpr hpairA
  obtain ⟨hA,hB⟩ := awQuartet_pair R t C i₀.castSucc p₀
  obtain ⟨hAx,hAx'⟩ := qPochhammer_ne_zero_of_avoids_strings hq hq₁ hx₀
    (a := (R.A : ℂ)*s)
    (fun h => hOff (Or.inr (Or.inl (mem_iUnion.mpr ⟨0,hA.symm ▸ h⟩))))
    (fun h => hOff (Or.inr (Or.inr (mem_iUnion.mpr ⟨0,hA.symm ▸ h⟩))))
  obtain ⟨hBx,hBx'⟩ := qPochhammer_ne_zero_of_avoids_strings hq hq₁ hx₀
    (a := (R.B : ℂ)*s)
    (fun h => hOff (Or.inr (Or.inl (mem_iUnion.mpr ⟨1,hB.symm ▸ h⟩))))
    (fun h => hOff (Or.inr (Or.inr (mem_iUnion.mpr ⟨1,hB.symm ▸ h⟩))))
  have hi := awIntegrand_factor_last q R m t (awPoint C (Fin.snoc p θ))
  simp only [awPoint_snoc_castSucc, awPoint_snoc_last] at hi
  have hargs : (awPoint C (Fin.snoc p θ)) ∘ Fin.castSucc = awPoint C.prefix p :=
    funext (fun j => awPoint_snoc_castSucc C p θ j)
  rw [hargs] at hi
  have hi' := hi (ht _) hx₀ hpair hAx hAx' hBx hBx'
  exact awPulledBack_factor_last_of_integrand m p θ s u x y hi'

end KPZJT
