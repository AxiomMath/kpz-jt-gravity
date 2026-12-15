import KPZJT.Proofs.FiniteAWShift

open Set MeasureTheory
open scoped Topology BigOperators Interval

namespace KPZJT

noncomputable def awMomentProjection (q : ℝ) (a : Fin 4 → ℂ) (g : ℂ → ℂ) : ℂ :=
  awMomentNormalization q (a 0) (a 1) (a 2) (a 3) * awContinuedMoment q a g

theorem awQpochhammer_split {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) (w : ℂ) (n : ℕ) :
    qPochhammer q w = TauCeti.qPochhammer w (q : ℂ) n * qPochhammer q (w * (q : ℂ)^n) := by
  have hqn : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq] using hq₁
  simp only [qPochhammer_eq_qPochhammerInf hq hq₁]
  exact TauCeti.qPochhammerInf_eq_qPochhammer_mul hqn w n

theorem awMomentProjection_shift {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (a : Fin 4 → ℂ) (ha : awSeparatedQuartet q a)
    (hX : a 0*a 1*a 2*a 3 ∉ qCollision q) (n : ℕ) :
    awMomentProjection q a (awShiftFactor q (a 0) n) =
      (TauCeti.qPochhammer (a 0*a 1) (q : ℂ) n * TauCeti.qPochhammer (a 0*a 2) (q : ℂ) n *
        TauCeti.qPochhammer (a 0*a 3) (q : ℂ) n) /
      TauCeti.qPochhammer (a 0*a 1*a 2*a 3) (q : ℂ) n := by
  let b := awQuartetShift q a n
  let F (w : ℂ) := TauCeti.qPochhammer w (q : ℂ) n
  let P := qPochhammer q
  let X := a 0*a 1*a 2*a 3
  let Y := b 0*b 1*b 2*b 3
  let C := 4 * (Real.pi : ℂ) * Complex.I
  let H := F (a 0*a 1) * F (a 0*a 2) * F (a 0*a 3)
  let M := awContinuedMoment q b (fun _ => 1)
  have hb₀ : b 0 = a 0 * (q : ℂ)^n := by simp [b,awQuartetShift]
  have hb₁ : b 1 = a 1 := by simp [b,awQuartetShift]
  have hb₂ : b 2 = a 2 := by simp [b,awQuartetShift]
  have hb₃ : b 3 = a 3 := by simp [b,awQuartetShift]
  have hpair (k : Fin 4) (hk : k ≠ 0) : P (a 0*a k) = F (a 0*a k) * P (b 0*b k) := by
    have hb : b k = a k := by simp [b,awQuartetShift,hk]
    change qPochhammer q _ = _
    rw [awQpochhammer_split hq hq₁ (a 0*a k) n, hb₀,hb]
    dsimp only [P,F]
    ring_nf
  have hXY : P X = F X * P Y := by
    have hXY' : X*(q : ℂ)^n = Y := by dsimp [X,Y]; rw [hb₀,hb₁,hb₂,hb₃]; ring
    rw [show P X = qPochhammer q X from rfl, awQpochhammer_split hq hq₁ X n, hXY']
  have hfactor : awPairFactors q a = H * awPairFactors q b := by
    unfold awPairFactors
    simp only [P] at hpair
    rw [hpair 1 (by decide),hpair 2 (by decide),hpair 3 (by decide)]
    simp only [hb₁,hb₂,hb₃,H,F]
    ring
  have hbM : awPairFactors q b * M = C * P Y :=
    awContinuedMoment_one_nonnegative hq hq₁ b (awQuartetShift_regular hq hq₁ a ha n)
  have hPX : P X ≠ 0 := (qPochhammer_eq_zero_iff_mem_qCollision hq hq₁ X).not.mpr hX
  rw [hXY] at hPX
  have hCP : C * P Y ≠ 0 := mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    (right_ne_zero_of_mul hPX)
  unfold awMomentProjection
  rw [awContinuedMoment_shift hq hq₁ a ha n]
  change awPairFactors q a / (C * P X) * M = H / F X
  rw [hfactor,hXY]
  calc
    _ = H * (awPairFactors q b * M) / (F X * (C * P Y)) := by
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _ = H / F X := by rw [hbM, mul_div_mul_right _ _ hCP]

private theorem awContinuedMoment_linear {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (a : Fin 4 → ℂ) (ha : awSeparatedQuartet q a)
    (x y : ℂ) {f g : ℂ → ℂ} (hf : ContinuousOn f ({0}ᶜ : Set ℂ)) (hg : ContinuousOn g ({0}ᶜ : Set ℂ)) :
    awContinuedMoment q a (fun z => x*f z + y*g z) =
      x*awContinuedMoment q a f + y*awContinuedMoment q a g := by
  let hL := exists_aw_loop_of_quartet hq hq₁ a ha
  let L := hL.choose
  have hp := separates_disjoint_strings hL.choose_spec
  have hc : L.trace ⊆ ({0}ᶜ : Set ℂ) := fun z hz hh => Set.disjoint_left.mp hp hz (Or.inl hh)
  have hi (f : ℂ → ℂ) (hf : ContinuousOn f ({0}ᶜ : Set ℂ)) (u : ℂ) :
      IntervalIntegrable (fun θ => u * (deriv L.param θ • awMomentWeight (qPochhammer q) a f (L.param θ)))
        volume 0 1 := by
    have hw := continuousOn_awMomentWeight hq hq₁ a L.isCompact_trace (hf.mono hc) hp
    have hθ := hw.comp L.smooth.continuous.continuousOn (mapsTo_image L.param (Icc (0:ℝ) 1))
    exact (continuousOn_const.mul ((L.smooth.continuous_deriv le_rfl).continuousOn.smul hθ)).intervalIntegrable_of_Icc zero_le_one
  have he (z : ℂ) : awMomentWeight (qPochhammer q) a (fun z => x*f z + y*g z) z =
      x * awMomentWeight (qPochhammer q) a f z + y * awMomentWeight (qPochhammer q) a g z := by
    simp only [awMomentWeight,div_eq_mul_inv]
    ring
  simp only [awContinuedMoment, dite_eq_left hL, he, smul_eq_mul]
  have hh (θ : ℝ) : deriv L.param θ *
        (x * awMomentWeight (qPochhammer q) a f (L.param θ) +
          y * awMomentWeight (qPochhammer q) a g (L.param θ)) =
      x * (deriv L.param θ * awMomentWeight (qPochhammer q) a f (L.param θ)) +
        y * (deriv L.param θ * awMomentWeight (qPochhammer q) a g (L.param θ)) := by ring
  calc
    _ = ∫ θ in (0 : ℝ)..1,
        x * (deriv L.param θ * awMomentWeight (qPochhammer q) a f (L.param θ)) +
          y * (deriv L.param θ * awMomentWeight (qPochhammer q) a g (L.param θ)) :=
      intervalIntegral.integral_congr (fun θ _ => hh θ)
    _ = _ := by
      have hif : IntervalIntegrable (fun θ => x * (deriv L.param θ *
          awMomentWeight (qPochhammer q) a f (L.param θ))) volume 0 1 := by
        simpa only [smul_eq_mul] using hi f hf x
      have hig : IntervalIntegrable (fun θ => y * (deriv L.param θ *
          awMomentWeight (qPochhammer q) a g (L.param θ))) volume 0 1 := by
        simpa only [smul_eq_mul] using hi g hg y
      rw [intervalIntegral.integral_add hif hig,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

theorem awMomentProjection_linear {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (a : Fin 4 → ℂ) (ha : awSeparatedQuartet q a)
    (x y : ℂ) {f g : ℂ → ℂ} (hf : ContinuousOn f ({0}ᶜ : Set ℂ)) (hg : ContinuousOn g ({0}ᶜ : Set ℂ)) :
    awMomentProjection q a (fun z => x*f z + y*g z) =
      x*awMomentProjection q a f + y*awMomentProjection q a g := by
  simp only [awMomentProjection, awContinuedMoment_linear hq hq₁ a ha x y hf hg]
  ring

theorem awMomentProjection_basis {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) (R : BoundaryRoots)
    (t c d : ℂ) (ha : awSeparatedQuartet q ![(R.A : ℂ)*t,(R.B : ℂ)*t,c,d])
    (hX : (R.A : ℂ)*t*((R.B : ℂ)*t)*c*d ∉ qCollision q) (n : ℕ) :
    awMomentProjection q ![(R.A : ℂ)*t,(R.B : ℂ)*t,c,d] (fun z => awMomentBasis q R t z n) =
      TauCeti.qPochhammer ((R.A : ℂ)*t*c) (q : ℂ) n *
        TauCeti.qPochhammer ((R.A : ℂ)*t*d) (q : ℂ) n /
        TauCeti.qPochhammer ((R.A : ℂ)*t*((R.B : ℂ)*t)*c*d) (q : ℂ) n := by
  let a : Fin 4 → ℂ := ![(R.A : ℂ)*t,(R.B : ℂ)*t,c,d]
  let u := TauCeti.qPochhammer (a 0*a 1) (q : ℂ) n
  have he : (R.A : ℂ)*R.B*t^2 = a 0*a 1 := by dsimp only [a]; simp only [Matrix.cons_val_zero,Matrix.cons_val_one]; ring
  have hne := (qPochhammer_eq_zero_iff_mem_qCollision hq hq₁ (a 0*a 1)).not.mpr (ha 0 1)
  have hu : u ≠ 0 := left_ne_zero_of_mul (awQpochhammer_split hq hq₁ (a 0*a 1) n ▸ hne)
  have hfun : (fun z => awMomentBasis q R t z n) =
      (fun z => u⁻¹ * awShiftFactor q (a 0) n z + 0 * (0 : ℂ)) := by
    funext z
    rw [awMomentBasis,he,zero_mul,add_zero]
    change awShiftFactor q (a 0) n z / u = u⁻¹ * awShiftFactor q (a 0) n z
    exact (div_eq_mul_inv _ _).trans (mul_comm _ _)
  have hf : ContinuousOn (awShiftFactor q (a 0) n) ({0}ᶜ : Set ℂ) :=
    fun z hz => (awShiftFactor_analyticAt q (a 0) n hz).continuousAt.continuousWithinAt
  have hlinear := awMomentProjection_linear hq hq₁ a ha u⁻¹ 0 hf
    (continuousOn_const (c := (0 : ℂ)) (s := ({0}ᶜ : Set ℂ)))
  change awMomentProjection q a (fun z => awMomentBasis q R t z n) = _
  rw [hfun,hlinear,zero_mul,add_zero,awMomentProjection_shift hq hq₁ a ha hX]
  change u⁻¹ * (u * _ * _ / _) = _
  rw [← mul_div_assoc, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]
  rfl

end KPZJT
