import KPZJT.Proofs.FiniteWalkLayers

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace KPZJT

noncomputable def walkLayers (L : ℝ) {N : ℕ} (x : Configuration N × Configuration N) :
    Profile × Profile := (interpolatedHeight L x.1, interpolatedHeight L x.2)

noncomputable def walkArea (L : ℝ) {N : ℕ} (x : Configuration N × Configuration N) : ℝ :=
  (L/N) * ∑ i : Fin (N+1), Real.exp (-gap (walkLayers L x) (walkGridPoint N i.val))

theorem walkArea_pos {L : ℝ} {N : ℕ} (hL : 0 < L) (hN : 0 < N)
    (x : Configuration N × Configuration N) : 0 < walkArea L x := by
  unfold walkArea
  exact mul_pos (div_pos hL (Nat.cast_pos.mpr hN)) (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)

theorem log_walkArea_eq {L : ℝ} {N : ℕ} (hL : 0 < L) (hN : 0 < N)
    (x : Configuration N × Configuration N) :
    Real.log (walkArea L x) =
      -Real.log ((N:ℝ)/L) - epsilonN L N * (walkMinimum (layerEncode N x):ℝ) +
        Real.log (walkRealPoles (qN L N) (layerEncode N x)).sum := by
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  rw [walkArea, show (∑ i : Fin (N+1), Real.exp (-gap (walkLayers L x) (walkGridPoint N i.val))) = _ from
    (walkRealPoles_sum_layerEncode hN x.1 x.2).symm]
  have hsum : 0 < (walkRealPoles (qN L N) (layerEncode N x)).sum :=
    zero_lt_one.trans_le (walkRealPoles_sum_ge_one (by unfold qN; positivity) _)
  rw [Real.log_mul (div_ne_zero hL.ne' hN'.ne') (mul_ne_zero (Real.exp_ne_zero _) hsum.ne'),
    Real.log_mul (Real.exp_ne_zero _) (zero_lt_one.trans_le
      (walkRealPoles_sum_ge_one (by unfold qN; positivity) _)).ne',Real.log_exp,
    Real.log_div hL.ne' hN'.ne',Real.log_div hN'.ne' hL.ne']
  ring

theorem gap_pathEnd_eq_walkS {L : ℝ} {N : ℕ} (hN : 0 < N)
    (x : Configuration N × Configuration N) :
    pathEnd (gap (walkLayers L x)) = epsilonN L N * (walkS (layerEncode N x) N:ℝ) := by
  have he : (1:unitInterval) = walkGridPoint N N := by
    apply Subtype.ext
    rw [walkGridPoint_val hN le_rfl,div_self (Nat.cast_ne_zero.mpr hN.ne')]
    rfl
  rw [pathEnd,he]
  exact gap_walkGridPoint (L := L) hN le_rfl x.1 x.2

noncomputable def normalizedWalkMellin (L : ℝ) {N : ℕ} (ω : ASEPWalk N) (s : ℂ) : ℂ :=
  (epsilonN L N:ℂ) * positiveComplexPow (walkRealPoles (qN L N) ω).sum s *
    regularizedQMellin (qN L N) (walkPole (qN L N) ω) s

noncomputable def stepIncrementObservable {L : ℝ} {N d : ℕ} (p : Partition L d)
    (lam : Fin d → ℂ) (τ : Configuration N) : ℂ :=
  Complex.exp (∑ i, lam i * ((stepHeight L τ (p.x i.succ) - stepHeight L τ (p.x i.castSucc) : ℝ) : ℂ))

noncomputable def walkAreaWeight (L : ℝ) {N : ℕ} (u v : ℂ)
    (x : Configuration N × Configuration N) : ℂ :=
  Complex.exp (-(u+v) * Real.log (walkArea L x) - v * pathEnd (gap (walkLayers L x)))

theorem walkWeight_exponents {L : ℝ} {N : ℕ} (hL : 0 < L) (hN : 0 < N) (s v : ℂ)
    (x : Configuration N × Configuration N) :
    positiveComplexPow ((N:ℝ)/L) s * positiveComplexPow (qN L N)
      (-s * (walkMinimum (layerEncode N x):ℂ) + v * (walkS (layerEncode N x) N:ℂ)) =
    positiveComplexPow (walkRealPoles (qN L N) (layerEncode N x)).sum s *
      Complex.exp (-s * Real.log (walkArea L x) - v * pathEnd (gap (walkLayers L x))) := by
  simp only [positiveComplexPow,show Real.log (qN L N) = -epsilonN L N by simp [qN],← Complex.exp_add]
  rw [log_walkArea_eq hL hN,gap_pathEnd_eq_walkS hN]
  congr 1
  push_cast
  ring

theorem asepFiniteNumerator_eq_layerIntegral {L : ℝ} {N d : ℕ} (hL : 0 < L) (hN : 0 < N)
    (p : Partition L d) (u v : ℂ) (lam : Fin d → ℂ) :
    asepFiniteNumerator p N u v lam =
      ∫ x, normalizedWalkMellin L (layerEncode N x) (u+v) * walkAreaWeight L u v x *
        stepIncrementObservable p lam x.1 ∂(fairWords N).prod (fairWords N) := by
  let F (ω : ASEPWalk N) :=
    (epsilonN L N:ℂ) * positiveComplexPow ((N:ℝ)/L) (u+v) *
      (positiveComplexPow (qN L N) (-(u+v) * (walkMinimum ω:ℂ) + v * (walkS ω N:ℂ)) *
        regularizedQMellin (qN L N) (walkPole (qN L N) ω) (u+v) *
        Complex.exp (∑ i, lam i * ((walkMeshHeight L ω (meshIndex p N i.succ) -
          walkMeshHeight L ω (meshIndex p N i.castSucc) : ℝ) : ℂ)))
  have hF : asepFiniteNumerator p N u v lam = ∫ ω, F ω ∂(uniformOn univ) := by
    rw [integral_uniform_fintype,Complex.real_smul]
    simp only [F,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,Complex.ofReal_inv,
      Complex.ofReal_pow,Complex.ofReal_ofNat,← Finset.mul_sum,asepFiniteNumerator]
    ring
  have hmap := layerEncode_preserving N
  rw [hF, ← hmap.map_eq,integral_map hmap.measurable.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change F (layerEncode N x) = _
  have hstep (i : Fin (d+1)) : walkMeshHeight L (layerEncode N x) (meshIndex p N i) =
      stepHeight L x.1 (p.x i) := walkMeshHeight_first (meshIndex_le hL p i) x.1 x.2
  simp only [F,hstep,stepIncrementObservable,normalizedWalkMellin,walkAreaWeight]
  linear_combination (norm := ring) ((epsilonN L N:ℂ) *
    regularizedQMellin (qN L N) (walkPole (qN L N) (layerEncode N x)) (u+v) *
    (Complex.exp (∑ i, lam i * ((stepHeight L x.1 (p.x i.succ) -
      stepHeight L x.1 (p.x i.castSucc) : ℝ) : ℂ)))) * walkWeight_exponents hL hN (u+v) v x

end KPZJT
