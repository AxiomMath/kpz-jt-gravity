import KPZJT.Proofs.GeometryInterval
import KPZJT.Proofs.Segments

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace KPZJT.Geometry

private theorem clampUnit_val_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (clampUnit t : ℝ) = t :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ht)

private theorem areaAt_physical {L : ℝ} (hL : 0 < L) (η : Profile) (t : unitInterval) :
    areaAt L η t =
      ∫ x in (0 : ℝ)..(L*(t : ℝ)), Real.exp (η (clampUnit (x/L))) := by
  rw [intervalIntegral.integral_comp_div (fun x => Real.exp (η (clampUnit x))) hL.ne',
    zero_div, mul_div_cancel_left₀ _ hL.ne', smul_eq_mul]
  rfl

private theorem areaAt_clampUnit_physical {L x : ℝ} (hL : 0 < L)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ L) (η : Profile) :
    areaAt L η (clampUnit (x/L)) =
      ∫ s in (0 : ℝ)..x, Real.exp (η (clampUnit (s/L))) := by
  rw [areaAt_physical hL, clampUnit_val_of_mem
    ⟨div_nonneg hx₀ hL.le, (div_le_one hL).2 hx₁⟩, mul_div_cancel₀ _ hL.ne']

private theorem areaAt_segment_physical {L a b : ℝ} (η : Profile)
    (t : unitInterval) :
    areaAt (b-a) (segment L a b η) t =
      ∫ s in a..(a+(b-a)*(t : ℝ)), Real.exp (η (clampUnit (s/L))) := by
  let f := fun s : ℝ => Real.exp (η (clampUnit (s/L)))
  have h := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := (t : ℝ)) f (b-a) a
  rw [smul_eq_mul, mul_zero, add_zero] at h
  change _ = ∫ s in a..(a+(b-a)*(t : ℝ)), f s
  rw [← h]
  change (b-a) * (∫ s in (0 : ℝ)..(t : ℝ), Real.exp ((segment L a b η) (clampUnit s))) =
    (b-a) * ∫ s in (0 : ℝ)..(t : ℝ), f (a+(b-a)*s)
  apply congrArg ((b-a) * ·)
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le t.property.1] at hs
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans t.property.2⟩
  change Real.exp (η (clampUnit ((a+(b-a)*(clampUnit s : ℝ))/L))) = _
  rw [clampUnit_val_of_mem hs']

private theorem areaAt_anchor (L : ℝ) (η : Profile) (t : unitInterval) :
    Real.exp (η 0) * areaAt L (anchor η).val t = areaAt L η t := by
  change Real.exp (η 0) * (L * ∫ s in (0 : ℝ)..(t : ℝ),
    Real.exp (η (clampUnit s)-η 0)) = L * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (η (clampUnit s))
  simp_rw [Real.exp_sub, div_eq_mul_inv, intervalIntegral.integral_mul_const]
  field_simp

def cuttingPieces (L a : ℝ) (η : Profile) : Profile × Profile :=
  (segment L 0 a η, (anchor (segment L a L η)).val)

private theorem segment_start (L a b : ℝ) (η : Profile) :
    segment L a b η 0 = η (clampUnit (a/L)) := by
  simp [segment]

private theorem segment_end (L a b : ℝ) (η : Profile) :
    pathEnd (segment L a b η) = η (clampUnit (b/L)) := by
  simp [segment, pathEnd]

private theorem cuttingPieces_left_area {L a : ℝ} (ha : 0 < a) (haL : a < L) (η : Profile)
    (t : unitInterval) :
    areaAt L η (clampUnit (a*(t : ℝ)/L)) = areaAt a (cuttingPieces L a η).1 t := by
  have hL := ha.trans haL
  rw [areaAt_clampUnit_physical hL (mul_nonneg ha.le t.property.1)
    ((mul_le_of_le_one_right ha.le t.property.2).trans haL.le)]
  simp only [cuttingPieces]
  have h := areaAt_segment_physical (L := L) (a := 0) (b := a) η t
  simpa only [sub_zero, zero_add] using h.symm

private theorem cuttingPieces_right_area {L a : ℝ} (ha : 0 < a) (haL : a < L) (η : Profile)
    (t : unitInterval) :
    areaAt L η (clampUnit ((a+(L-a)*(t : ℝ))/L)) =
      pathArea a (cuttingPieces L a η).1 +
        Real.exp (pathEnd (cuttingPieces L a η).1) * areaAt (L-a) (cuttingPieces L a η).2 t := by
  have hL := ha.trans haL
  have hLo : 0 ≤ a+(L-a)*(t : ℝ) := add_nonneg ha.le
    (mul_nonneg (sub_nonneg.mpr haL.le) t.property.1)
  have hHi : a+(L-a)*(t : ℝ) ≤ L := by
    have h := mul_le_of_le_one_right (sub_nonneg.mpr haL.le) t.property.2
    linarith
  rw [areaAt_clampUnit_physical hL hLo hHi]
  simp only [cuttingPieces, segment_end]
  rw [← segment_start L a L η, areaAt_anchor]
  have hOne : ((1 : unitInterval) : ℝ) = 1 := rfl
  have hFirst := areaAt_segment_physical (L := L) (a := 0) (b := a) η 1
  simp only [sub_zero, hOne, mul_one, zero_add] at hFirst
  rw [← areaAt_terminal_eq_pathArea, hFirst, areaAt_segment_physical]
  have hc : Continuous (fun s => Real.exp (η (clampUnit (s/L)))) :=
    Real.continuous_exp.comp (η.continuous.comp (continuous_projIcc.comp (continuous_id.div_const L)))
  exact (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)).symm

theorem cuttingPieces_pathArea {L a : ℝ} (ha : 0 < a) (haL : a < L) (η : Profile) :
    pathArea L η = pathArea a (cuttingPieces L a η).1 +
      Real.exp (pathEnd (cuttingPieces L a η).1) * pathArea (L-a) (cuttingPieces L a η).2 := by
  have h := cuttingPieces_right_area ha haL η 1
  have hL := ha.trans haL
  have hClamp : clampUnit 1 = 1 := Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩
  rw [show (a+(L-a)*((1 : unitInterval) : ℝ))/L = 1 by
    change (a+(L-a)*1)/L = 1
    rw [mul_one, add_sub_cancel, div_self hL.ne'],
    hClamp, areaAt_terminal_eq_pathArea, areaAt_terminal_eq_pathArea] at h
  exact h

private theorem cuttingPieces_smul (L a c : ℝ) (η : Profile) :
    cuttingPieces L a (c • η) = (c • (cuttingPieces L a η).1, c • (cuttingPieces L a η).2) := by
  apply Prod.ext
  · ext t
    rfl
  · ext t
    change c * η _ - c * η _ = c * (η _ - η _)
    ring

private theorem quadraticArea_eq_pathArea_double (L : ℝ) (η : Profile) :
    quadraticArea L η = pathArea L ((2 : ℝ) • η) := by
  rw [pathArea_eq_physical_unitArea]
  rfl

theorem cuttingPieces_quadraticArea {L a : ℝ} (ha : 0 < a) (haL : a < L) (η : Profile) :
    quadraticArea L η = quadraticArea a (cuttingPieces L a η).1 +
      Real.exp (2*pathEnd (cuttingPieces L a η).1) * quadraticArea (L-a) (cuttingPieces L a η).2 := by
  simpa only [← quadraticArea_eq_pathArea_double] using
    (show pathArea L ((2 : ℝ) • η) = pathArea a ((2 : ℝ) • (cuttingPieces L a η).1) +
      Real.exp (2*pathEnd (cuttingPieces L a η).1) *
        pathArea (L-a) ((2 : ℝ) • (cuttingPieces L a η).2) from by
      rw [cuttingPieces_pathArea ha haL ((2 : ℝ) • η), cuttingPieces_smul]; rfl)

theorem cuttingPieces_pathEnd {L a : ℝ} (hL : 0 < L) (η : Profile) :
    pathEnd η = pathEnd (cuttingPieces L a η).1 + pathEnd (cuttingPieces L a η).2 := by
  have hClamp : clampUnit 1 = 1 := Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩
  change η 1 = pathEnd (segment L 0 a η) +
    (pathEnd (segment L a L η)-segment L a L η 0)
  rw [segment_end, segment_end, segment_start, div_self hL.ne', hClamp]
  abel

theorem cuttingPieces_state {L a : ℝ} (ha : 0 < a) (haL : a < L) (η : Profile) :
    cuttingState L L η =
      cuttingProduct (cuttingState a a (cuttingPieces L a η).1)
        (cuttingState (L-a) (L-a) (cuttingPieces L a η).2) := by
  rw [cuttingState_terminal (ha.trans haL), cuttingState_terminal ha,
    cuttingState_terminal (sub_pos.mpr haL), cuttingProduct]
  exact Prod.ext (cuttingPieces_pathEnd (ha.trans haL) η)
    (Prod.ext (cuttingPieces_pathArea ha haL η) (cuttingPieces_quadraticArea ha haL η))

private def splitPartition {L a : ℝ} (ha : 0 < a) (haL : a < L) : Partition L 2 where
  x := ![0,a,L]
  strictMono := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
    exact ha.trans haL
  left := rfl
  right := rfl

theorem continuous_segment (L a b : ℝ) : Continuous (segment L a b) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Profile × unitInterval =>
    p.1 (clampUnit ((a+(b-a)*(p.2 : ℝ))/L)))
  have hClamp : Continuous clampUnit := continuous_projIcc
  fun_prop

theorem continuous_cuttingPieces (L a : ℝ) : Continuous (cuttingPieces L a) := by
  have hAnchor : Continuous (fun f : Profile => (anchor f).val) :=
    continuous_id.sub (ContinuousMap.continuous_const'.comp
      (continuous_eval_const (0 : unitInterval)))
  exact (continuous_segment L 0 a).prodMk (hAnchor.comp (continuous_segment L a L))

theorem wienerLaw_map_cuttingPieces {L a variance : ℝ} (ha : 0 < a) (haL : a < L)
    (hvar : 0 ≤ variance) :
    (wienerLaw L variance).map (cuttingPieces L a) =
      (wienerLaw a variance).prod (wienerLaw (L-a) variance) := by
  let p := splitPartition ha haL
  have h := ((measurePreserving_piFinTwo (fun i => wienerLaw (p.width i) variance)).comp
    (p.blockPaths_preserving (ha.trans haL) hvar)).map_eq
  change (wienerLaw L variance).map (fun η => (p.blockPath 0 η, p.blockPath 1 η)) =
    (wienerLaw (p.width 0) variance).prod (wienerLaw (p.width 1) variance) at h
  have h₀ : p.width 0 = a := by change a-0 = a; exact sub_zero _
  have h₁ : p.width 1 = L-a := rfl
  rw [h₀, h₁] at h
  rw [← h]
  apply Measure.map_congr
  filter_upwards [ae_eval_zero_wienerMeasure (variance*L).toNNReal] with η hη
  have hP₀ : p.unitPoint (Fin.castSucc 0) = 0 := by
    apply Subtype.ext
    change max (0 : ℝ) (min 1 (0/L)) = 0
    simp
  apply Prod.ext
  · ext t
    change segment L 0 a η t = p.blockPath 0 η t
    rw [Partition.blockPath_apply, hP₀, hη, sub_zero]
    change η (clampUnit ((0+(a-0)*(t : ℝ))/L)) =
      η (clampUnit ((0+p.width 0*(t : ℝ))/L))
    rw [h₀, sub_zero]
  · ext t
    change segment L a L η t - segment L a L η 0 = p.blockPath 1 η t
    rw [Partition.blockPath_apply, segment_start]
    change η (clampUnit ((a+(L-a)*(t : ℝ))/L)) - η (clampUnit (a/L)) =
      η (clampUnit ((a+p.width 1*(t : ℝ))/L)) - η (p.unitPoint (Fin.castSucc 1))
    rw [h₁]
    rfl

theorem continuous_cuttingState_terminal {L : ℝ} (hL : 0 < L) :
    Continuous (cuttingState L L) := by
  have he : cuttingState L L = fun η => (pathEnd η, pathArea L η, quadraticArea L η) :=
    funext (cuttingState_terminal hL)
  rw [he]
  exact (continuous_eval_const _).prodMk ((continuous_pathArea L).prodMk (continuous_quadraticArea L))

@[fun_prop] theorem continuous_cuttingProduct :
    Continuous (fun p : AugmentedState × AugmentedState => cuttingProduct p.1 p.2) := by
  unfold cuttingProduct
  fun_prop

theorem measurable_cuttingTerminalWeight (variance u v : ℝ) :
    Measurable (cuttingTerminalWeight variance u v) := by
  unfold cuttingTerminalWeight
  fun_prop

theorem suppressiveGapLaw_map_cuttingPieces {L a variance : ℝ}
    (ha : 0 < a) (haL : a < L) (hvar : 0 ≤ variance) (u v : ℝ) :
    (suppressiveGapLaw L variance u v).map (cuttingPieces L a) =
      ((wienerLaw a variance).prod (wienerLaw (L-a) variance)).withDensity (fun p =>
        ENNReal.ofReal
          (cuttingTerminalWeight variance u v
            (cuttingProduct (cuttingState a a p.1) (cuttingState (L-a) (L-a) p.2)) /
            suppressiveZ L variance u v)) := by
  let D : Profile × Profile → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (cuttingTerminalWeight variance u v
      (cuttingProduct (cuttingState a a p.1) (cuttingState (L-a) (L-a) p.2)) /
      suppressiveZ L variance u v)
  have hfirst := continuous_cuttingState_terminal ha
  have hsecond := continuous_cuttingState_terminal (sub_pos.mpr haL)
  have hC : Continuous (fun p : Profile × Profile =>
      cuttingProduct (cuttingState a a p.1) (cuttingState (L-a) (L-a) p.2)) :=
    continuous_cuttingProduct.comp ((hfirst.comp continuous_fst).prodMk (hsecond.comp continuous_snd))
  have hD : Measurable D :=
    (((measurable_cuttingTerminalWeight variance u v).comp hC.measurable).div_const _).ennreal_ofReal
  rw [suppressiveGapLaw_terminal_tilt (ha.trans haL)]
  rw [← wienerLaw_map_cuttingPieces ha haL hvar]
  apply map_withDensity_of_ae_eq (continuous_cuttingPieces L a).measurable hD
  exact ae_of_all _ fun η => by simp only [D, cuttingPieces_state ha haL η]

private theorem intervalGluing_values {L a : ℝ} (ha : 0 < a) (haL : a < L) (η : AnchoredProfile) :
    let p := cuttingPieces L a η.val
    let r := pathArea a p.1 / (pathArea a p.1 + Real.exp (pathEnd p.1)*pathArea (L-a) p.2)
    let φ := intervalClock η.val
    (∀ t : unitInterval,
      intervalValue φ (clampUnit (a*(t : ℝ)/L)) = r * intervalValue (intervalClock p.1) t) ∧
    (∀ t : unitInterval,
      intervalValue φ (clampUnit ((a+(L-a)*(t : ℝ))/L)) =
        r + (1-r) * intervalValue (intervalClock p.2) t) ∧
    (r * intervalDerivative a (intervalClock p.1) 1 =
      (1-r) * intervalDerivative (L-a) (intervalClock p.2) 0) := by
  dsimp only
  let p := cuttingPieces L a η.val
  let A := pathArea a p.1
  let B := pathArea (L-a) p.2
  let R := Real.exp (pathEnd p.1)
  let C := A+R*B
  have hL := ha.trans haL
  have hB := sub_pos.mpr haL
  have hA₀ : 0 < A := by
    change 0 < pathArea a p.1
    rw [pathArea_eq_physical_unitArea]
    exact mul_pos ha (exponentialUnitArea_pos _)
  have hB₀ : 0 < B := by
    change 0 < pathArea (L-a) p.2
    rw [pathArea_eq_physical_unitArea]
    exact mul_pos hB (exponentialUnitArea_pos _)
  have hC₀ : 0 < C := add_pos hA₀ (mul_pos (Real.exp_pos _) hB₀)
  have hArea : pathArea L η.val = C := cuttingPieces_pathArea ha haL η.val
  have hLeft (t : unitInterval) :
      areaAt L η.val (clampUnit (a*(t : ℝ)/L)) = areaAt a p.1 t :=
    cuttingPieces_left_area ha haL η.val t
  have hRight (t : unitInterval) :
      areaAt L η.val (clampUnit ((a+(L-a)*(t : ℝ))/L)) =
        A + R * areaAt (L-a) p.2 t := cuttingPieces_right_area ha haL η.val t
  have hStart : p.2 0 = 0 := (anchor (segment L a L η.val)).property
  refine ⟨fun t => ?_, fun t => ?_, ?_⟩
  · rw [intervalClock_value hL, intervalClock_value ha, hArea, hLeft]
    change areaAt a p.1 t / C = (A/C) * (areaAt a p.1 t / A)
    field_simp
  · rw [intervalClock_value hL, intervalClock_value hB, hArea, hRight]
    change (A + R * areaAt (L-a) p.2 t) / C = A/C + (1-A/C) * (areaAt (L-a) p.2 t / B)
    field_simp
    simp only [C]
    ring
  · rw [intervalClock_derivative, intervalClock_derivative]
    change (A/C) * (R/A) = (1-A/C) * (Real.exp (p.2 0)/B)
    rw [hStart, Real.exp_zero]
    field_simp
    simp only [C]
    ring

theorem intervalGluing {L variance : ℝ} (hvar : 0 ≤ variance) (u v : ℝ) :
    IntervalGluing L variance u v := by
  intro a ha haL
  exact ⟨suppressiveGapLaw_map_cuttingPieces ha haL hvar u v, intervalGluing_values ha haL⟩

theorem segment_full {L : ℝ} (hL : 0 < L) (η : Profile) :
    segment L 0 L η = η := by
  ext t
  change η (clampUnit ((0+(L-0)*(t : ℝ))/L)) = η t
  rw [sub_zero, zero_add, mul_div_cancel_left₀ _ hL.ne']
  exact congrArg η (Set.projIcc_of_mem zero_le_one t.property)

theorem segment_zero (L : ℝ) (η : Profile) :
    segment L 0 0 η = ContinuousMap.const _ (η 0) := by
  ext t
  change η (clampUnit ((0+(0-0)*(t : ℝ))/L)) = η 0
  simp only [sub_self, zero_mul, add_zero, zero_div]
  rfl

theorem segment_prefix_comp {L s t : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (hst : s ≤ t)
    (η : Profile) :
    segment t 0 s (segment L 0 t η) = segment L 0 s η := by
  ext u
  change η (clampUnit ((0+(t-0)*(clampUnit ((0+(s-0)*(u : ℝ))/t) : ℝ))/L)) =
    η (clampUnit ((0+(s-0)*(u : ℝ))/L))
  simp only [sub_zero, zero_add]
  have hBound : s * (u : ℝ) ≤ t := (mul_le_of_le_one_right hs u.property.2).trans hst
  rw [clampUnit_val_of_mem
    ⟨div_nonneg (mul_nonneg hs u.property.1) ht.le, (div_le_one ht).2 hBound⟩,
    mul_div_cancel₀ _ ht.ne']

theorem cuttingState_prefix {L t : ℝ} (ht : 0 < t) (htL : t ≤ L) (η : Profile) :
    cuttingState L t η = cuttingState t t (segment L 0 t η) := by
  have hL := ht.trans_le htL
  have hA (f : Profile) : areaAt L f (clampUnit (t/L)) = pathArea t (segment L 0 t f) := by
    have h₀ := areaAt_segment_physical (L := L) (a := 0) (b := t) f 1
    have hOne : ((1 : unitInterval) : ℝ) = 1 := rfl
    rw [areaAt_clampUnit_physical hL ht.le htL, ← areaAt_terminal_eq_pathArea]
    simpa only [sub_zero, zero_add, hOne, mul_one] using h₀.symm
  have hQ : quadraticAreaAt L η (clampUnit (t/L)) = quadraticArea t (segment L 0 t η) := by
    change areaAt L ((2 : ℝ) • η) (clampUnit (t/L)) = _
    rw [hA, quadraticArea_eq_pathArea_double]
    rfl
  rw [cuttingState_terminal ht, cuttingState, hA, hQ, segment_end]

theorem cuttingState_at_zero (L : ℝ) (η : Profile) :
    cuttingState L 0 η = (η 0, 0, 0) := by
  simp only [cuttingState, zero_div]
  change (η 0, areaAt L η 0, quadraticAreaAt L η 0) = _
  change (η 0, L * (∫ s in (0 : ℝ)..0, Real.exp (η (clampUnit s))),
    L * ∫ s in (0 : ℝ)..0, Real.exp (2*η (clampUnit s))) = _
  simp

theorem wienerLaw_map_prefix {L t variance : ℝ} (hL : 0 < L)
    (ht : 0 ≤ t) (htL : t ≤ L) (hvar : 0 ≤ variance) :
    (wienerLaw L variance).map (segment L 0 t) = wienerLaw t variance := by
  rcases ht.eq_or_lt with rfl | ht
  · have hMap : (wienerLaw L variance).map (segment L 0 0) =
        (wienerLaw L variance).map (fun _ => (0 : Profile)) := by
      apply Measure.map_congr
      filter_upwards [ae_eval_zero_wienerMeasure (variance*L).toNNReal] with η hη
      rw [segment_zero, hη]
      rfl
    rw [hMap, Measure.map_const, measure_univ, one_smul, wienerLaw, mul_zero,
      Real.toNNReal_zero, coe_wienerMeasure_zero]
  rcases htL.eq_or_lt with rfl | htL
  · simp only [show segment t 0 t = id from funext (segment_full ht), Measure.map_id]
  · have h := wienerLaw_map_cuttingPieces ht htL hvar
    have hF : Measurable (cuttingPieces L t) := (continuous_cuttingPieces L t).measurable
    have := congrArg (Measure.map Prod.fst) h
    change ((wienerLaw L variance).map (cuttingPieces L t)).map Prod.fst =
      ((wienerLaw t variance).prod (wienerLaw (L-t) variance)).map Prod.fst at this
    rw [Measure.map_map measurable_fst hF, measurePreserving_fst.map_eq] at this
    exact this

end KPZJT.Geometry
