import KPZJT.Proofs.GeometryGluing

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace KPZJT.Geometry

theorem cuttingProduct_zero_left (p : AugmentedState) :
    cuttingProduct (0,0,0) p = p := by simp [cuttingProduct]

theorem cuttingProduct_zero_right (p : AugmentedState) :
    cuttingProduct p (0,0,0) = p := by simp [cuttingProduct]

instance cuttingLaw_probability (variance t : ℝ) : IsProbabilityMeasure (cuttingLaw variance t) := by
  unfold cuttingLaw
  infer_instance

theorem cuttingLaw_convolution {variance : ℝ} (hvar : 0 ≤ variance) (s t : ℝ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    cuttingLaw variance (s+t) = ((cuttingLaw variance s).prod (cuttingLaw variance t)).map
      (fun pq => cuttingProduct pq.1 pq.2) := by
  rcases hs.eq_or_lt with rfl | hs
  · have hm : Measurable (Prod.mk ((0,0,0) : AugmentedState) :
        AugmentedState → AugmentedState × AugmentedState) := measurable_const.prodMk measurable_id
    rw [zero_add, cuttingLaw_zero, Measure.dirac_prod, Measure.map_map continuous_cuttingProduct.measurable hm]
    exact (Measure.map_id (μ := cuttingLaw variance t)).symm.trans
      (Measure.map_congr (ae_of_all _ fun p => (cuttingProduct_zero_left p).symm))
  rcases ht.eq_or_lt with rfl | ht
  · have hm : Measurable (fun p : AugmentedState => (p, ((0,0,0) : AugmentedState))) :=
      measurable_id.prodMk measurable_const
    rw [add_zero, cuttingLaw_zero, Measure.prod_dirac, Measure.map_map continuous_cuttingProduct.measurable hm]
    exact (Measure.map_id (μ := cuttingLaw variance s)).symm.trans
      (Measure.map_congr (ae_of_all _ fun p => (cuttingProduct_zero_right p).symm))
  let L := s+t
  let F := cuttingPieces L s
  let S := cuttingState s s
  let T := cuttingState t t
  let P := fun pq : Profile × Profile => cuttingProduct (S pq.1) (T pq.2)
  have hS := continuous_cuttingState_terminal hs
  have hT := continuous_cuttingState_terminal ht
  have hP : Measurable P :=
    (continuous_cuttingProduct.comp ((hS.comp continuous_fst).prodMk (hT.comp continuous_snd))).measurable
  have hsL : s < L := lt_add_of_pos_right s ht
  have he : L-s = t := add_sub_cancel_left _ _
  calc
    cuttingLaw variance L = (wienerLaw L variance).map (P ∘ F) := by
      unfold cuttingLaw
      apply Measure.map_congr
      exact ae_of_all _ fun η => by
        have h := cuttingPieces_state hs hsL η
        rwa [he] at h
    _ = ((wienerLaw L variance).map F).map P := (Measure.map_map hP (continuous_cuttingPieces L s).measurable).symm
    _ = ((wienerLaw s variance).prod (wienerLaw t variance)).map P := by
      rw [wienerLaw_map_cuttingPieces hs hsL hvar, he]
    _ = _ := by
      unfold cuttingLaw
      rw [Measure.map_prod_map _ _ hS.measurable hT.measurable,
        Measure.map_map continuous_cuttingProduct.measurable (hS.measurable.prodMap hT.measurable)]
      rfl

theorem measurable_cuttingH (L variance u v t : ℝ) :
    Measurable (cuttingH L variance u v t) := by
  unfold cuttingH
  exact (((measurable_cuttingTerminalWeight variance u v).ennreal_ofReal).comp
    continuous_cuttingProduct.measurable).lintegral_prod_right'

theorem cuttingH_harmonic {L variance u v s t : ℝ}
    (hvar : 0 ≤ variance) (hst : s ≤ t) (htL : t ≤ L) (p : AugmentedState) :
    (∫⁻ q, cuttingH L variance u v t q ∂cuttingTransition variance (t-s) p) =
      cuttingH L variance u v s p := by
  let P := cuttingLaw variance (t-s)
  let Q := cuttingLaw variance (L-t)
  let W : AugmentedState → ℝ≥0∞ := fun q => ENNReal.ofReal (cuttingTerminalWeight variance u v q)
  have hW : Measurable W := (measurable_cuttingTerminalWeight variance u v).ennreal_ofReal
  have hMul : Measurable (cuttingProduct p) :=
    (continuous_cuttingProduct.comp (continuous_const.prodMk continuous_id)).measurable
  have hAssoc : (fun r : AugmentedState × AugmentedState =>
      W (cuttingProduct (cuttingProduct p r.1) r.2)) =
      fun r => W (cuttingProduct p (cuttingProduct r.1 r.2)) := by
    funext r
    rw [cuttingProduct_assoc]
  unfold cuttingTransition
  rw [lintegral_map (measurable_cuttingH L variance u v t) hMul]
  change (∫⁻ r₁, ∫⁻ r₂, W (cuttingProduct (cuttingProduct p r₁) r₂) ∂Q ∂P) = _
  have hCont : Continuous (fun r : AugmentedState × AugmentedState =>
      cuttingProduct (cuttingProduct p r.1) r.2) := by fun_prop
  have hFubini : (∫⁻ r₁, ∫⁻ r₂, W (cuttingProduct (cuttingProduct p r₁) r₂) ∂Q ∂P) =
      ∫⁻ r, W (cuttingProduct (cuttingProduct p r.1) r.2) ∂P.prod Q :=
    (lintegral_prod _ ((hW.comp hCont.measurable).aemeasurable)).symm
  rw [hFubini, hAssoc]
  have hsL : L - s = (t-s)+(L-t) := by ring
  unfold cuttingH
  rw [hsL, cuttingLaw_convolution hvar _ _ (sub_nonneg.mpr hst) (sub_nonneg.mpr htL)]
  have hWmul : Measurable (fun q => W (cuttingProduct p q)) := hW.comp hMul
  exact (lintegral_map hWmul continuous_cuttingProduct.measurable).symm

theorem cuttingTiltedTransition_probability {L variance u v s t : ℝ}
    (hvar : 0 ≤ variance) (hst : s ≤ t) (htL : t ≤ L) (p : AugmentedState)
    (h₀ : 0 < cuttingH L variance u v s p) (hFinite : cuttingH L variance u v s p < ∞) :
    IsProbabilityMeasure (cuttingTiltedTransition L variance u v s t p) := by
  constructor
  unfold cuttingTiltedTransition
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const _ (measurable_cuttingH L variance u v t),
    cuttingH_harmonic hvar hst htL, ← div_eq_mul_inv,
    ENNReal.div_self h₀.ne' hFinite.ne]

private theorem terminal_areas_nonneg {t : ℝ} {p : AugmentedState} (hp : CuttingReachable t p) :
    0 ≤ p.2.1 ∧ 0 ≤ p.2.2 := by
  rcases hp with ⟨_,rfl⟩ | ⟨ht,η,rfl⟩
  · exact ⟨le_rfl,le_rfl⟩
  rw [cuttingState_terminal ht, pathArea_eq_physical_unitArea]
  have hA := exponentialUnitArea_pos η.val
  have hQ : quadraticArea t η.val = t * unitPrimitive (exponentialVelocity ((2 : ℝ) • η.val)) 1 := rfl
  dsimp only
  rw [hQ]
  exact ⟨mul_nonneg ht.le hA.le, mul_nonneg ht.le (exponentialUnitArea_pos _).le⟩

private theorem pathArea_exp_bounds {D : ℝ} (hD : 0 < D) (η : Profile) :
    D * Real.exp (-‖η‖) ≤ pathArea D η ∧ pathArea D η ≤ D * Real.exp ‖η‖ := by
  rw [pathArea_eq_physical_unitArea]
  let q := unitPrimitive (exponentialVelocity η) 1
  have hq := exponentialUnitArea_pos η
  have hlog := abs_le.mp (log_unitArea_abs_le η)
  have hlo : Real.exp (-‖η‖) ≤ q := (Real.le_log_iff_exp_le hq).mp hlog.1
  have hhi : q ≤ Real.exp ‖η‖ := (Real.log_le_iff_le_exp hq).mp hlog.2
  exact ⟨mul_le_mul_of_nonneg_left hlo hD.le, mul_le_mul_of_nonneg_left hhi hD.le⟩

private theorem cuttingProduct_area_pos {D : ℝ} (hD : 0 < D) (p : AugmentedState)
    (hA : 0 ≤ p.2.1) (η : Profile) :
    0 < (cuttingProduct p (cuttingState D D η)).2.1 := by
  rw [cuttingState_terminal hD, cuttingProduct]
  rw [pathArea_eq_physical_unitArea]
  exact add_pos_of_nonneg_of_pos hA
    (mul_pos (Real.exp_pos _) (mul_pos hD (exponentialUnitArea_pos _)))

private theorem cuttingProduct_area_log_bound {D : ℝ} (hD : 0 < D) (p : AugmentedState)
    (hA : 0 ≤ p.2.1) (η : Profile) :
    |Real.log (cuttingProduct p (cuttingState D D η)).2.1| ≤
      |Real.log (Real.exp p.1 * D)| + |Real.log (p.2.1 + Real.exp p.1 * D)| + ‖η‖ := by
  let a := (cuttingProduct p (cuttingState D D η)).2.1
  let c := Real.exp p.1 * D
  let b := p.2.1 + c
  have ha := cuttingProduct_area_pos hD p hA η
  have hc : 0 < c := mul_pos (Real.exp_pos _) hD
  have hb : 0 < b := add_pos_of_nonneg_of_pos hA hc
  have hExp : 1 ≤ Real.exp ‖η‖ := Real.one_le_exp (norm_nonneg _)
  have hLower : c * Real.exp (-‖η‖) ≤ a := by
    have h := mul_le_mul_of_nonneg_left (pathArea_exp_bounds hD η).1 (Real.exp_pos p.1).le
    dsimp only [a, c]
    rw [cuttingState_terminal hD, cuttingProduct]
    rw [mul_assoc]
    exact h.trans (le_add_of_nonneg_left hA)
  have hUpper : a ≤ b * Real.exp ‖η‖ := by
    have h := mul_le_mul_of_nonneg_left (pathArea_exp_bounds hD η).2 (Real.exp_pos p.1).le
    dsimp only [a, b, c]
    rw [cuttingState_terminal hD, cuttingProduct]
    change p.2.1 + Real.exp p.1 * pathArea D η ≤ (p.2.1 + Real.exp p.1*D)*Real.exp ‖η‖
    rw [add_mul, mul_assoc]
    exact add_le_add (le_mul_of_one_le_right hA hExp) h
  have hlo := Real.log_le_log (mul_pos hc (Real.exp_pos _)) hLower
  have hhi := Real.log_le_log ha hUpper
  rw [Real.log_mul hc.ne' (Real.exp_ne_zero _), Real.log_exp] at hlo
  rw [Real.log_mul hb.ne' (Real.exp_ne_zero _), Real.log_exp] at hhi
  exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log c), abs_nonneg (Real.log b)],
    by linarith [le_abs_self (Real.log b), abs_nonneg (Real.log c)]⟩

private theorem terminalWeight_integrable {D variance : ℝ} (hD : 0 < D)
    (hVariance : 0 < variance) (u v : ℝ) (p : AugmentedState)
    (hA : 0 ≤ p.2.1) (hB : 0 ≤ p.2.2) :
    Integrable (fun η => cuttingTerminalWeight variance u v
      (cuttingProduct p (cuttingState D D η))) (wienerLaw D variance) := by
  let Q := fun η => cuttingProduct p (cuttingState D D η)
  let C := |Real.log (Real.exp p.1 * D)| + |Real.log (p.2.1 + Real.exp p.1 * D)|
  let M := Real.exp (|u+v| * C + |v| * |p.1|)
  have hQ : Continuous Q := continuous_cuttingProduct.comp (continuous_const.prodMk
    (continuous_cuttingState_terminal hD))
  refine ((wiener_exp_norm D variance (|u+v| + |v|)).const_mul M).mono'
    ((measurable_cuttingTerminalWeight variance u v).comp hQ.measurable).aestronglyMeasurable ?_
  refine ae_of_all _ fun η => ?_
  have hA' : 0 < (Q η).2.1 := cuttingProduct_area_pos hD p hA η
  have hB' : 0 ≤ (Q η).2.2 := by
    have hQuadratic : 0 ≤ quadraticArea D η := by
      change 0 ≤ D * unitPrimitive (exponentialVelocity ((2 : ℝ) • η)) 1
      exact mul_nonneg hD.le (exponentialUnitArea_pos _).le
    change 0 ≤ (cuttingProduct p (cuttingState D D η)).2.2
    rw [cuttingState_terminal hD, cuttingProduct]
    exact add_nonneg hB (mul_nonneg (Real.exp_pos _).le hQuadratic)
  have hLog : |Real.log (Q η).2.1| ≤ C + ‖η‖ :=
    cuttingProduct_area_log_bound hD p hA η
  have hEnd : |(Q η).1| ≤ |p.1| + ‖η‖ := by
    change |(cuttingProduct p (cuttingState D D η)).1| ≤ _
    rw [cuttingState_terminal hD, cuttingProduct]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (η.norm_coe_le_norm 1))
  change ‖cuttingTerminalWeight variance u v (Q η)‖ ≤ _
  unfold cuttingTerminalWeight
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hA'.le _) (Real.exp_pos _).le),
    Real.rpow_def_of_pos hA', ← Real.exp_add, show M = Real.exp (|u+v| * C + |v| * |p.1|) from rfl,
    ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hSupp : 0 ≤ thermalCoefficient variance * (Q η).2.2 / ((Q η).2.1)^2 := by
    have hθ : 0 ≤ thermalCoefficient variance := by unfold thermalCoefficient; positivity
    positivity
  have h₁ : Real.log (Q η).2.1 * -(u+v) ≤ |u+v| * (C + ‖η‖) :=
    (le_abs_self (Real.log (Q η).2.1 * -(u+v))).trans (by
    rw [abs_mul, abs_neg, mul_comm]
    exact mul_le_mul_of_nonneg_left hLog (abs_nonneg _))
  have h₂ : v * (Q η).1 ≤ |v| * (|p.1| + ‖η‖) := (le_abs_self (v * (Q η).1)).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hEnd (abs_nonneg _))
  nlinarith

theorem cuttingH_pos_finite {L variance u v t : ℝ} (hVariance : 0 < variance)
    (htL : t < L) {p : AugmentedState} (hp : CuttingReachable t p) :
    0 < cuttingH L variance u v t p ∧ cuttingH L variance u v t p < ∞ := by
  let D := L-t
  obtain ⟨hA,hB⟩ := terminal_areas_nonneg hp
  have hD : 0 < D := sub_pos.mpr htL
  let f := fun η => cuttingTerminalWeight variance u v (cuttingProduct p (cuttingState D D η))
  have hf : Integrable f (wienerLaw D variance) :=
    terminalWeight_integrable hD hVariance u v p hA hB
  have hPos (η : Profile) : 0 < f η :=
    mul_pos (Real.rpow_pos_of_pos (cuttingProduct_area_pos hD p hA η) _) (Real.exp_pos _)
  have hW : Measurable (fun q => ENNReal.ofReal (cuttingTerminalWeight variance u v (cuttingProduct p q))) :=
    (measurable_cuttingTerminalWeight variance u v).ennreal_ofReal.comp
      (continuous_cuttingProduct.comp (continuous_const.prodMk continuous_id)).measurable
  unfold cuttingH cuttingLaw
  rw [lintegral_map hW (continuous_cuttingState_terminal hD).measurable]
  change (0 < ∫⁻ η, ENNReal.ofReal (f η) ∂wienerLaw D variance) ∧ _
  rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun η => (hPos η).le)]
  exact ⟨ENNReal.ofReal_pos.2 (integral_pos_of_pos_weight hf hPos), ENNReal.ofReal_lt_top⟩

end KPZJT.Geometry
