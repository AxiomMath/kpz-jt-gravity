import KPZJT.Proofs.Bridge

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory
namespace KPZJT

theorem gaussian_vector_ext {ι Ω Ω' : Type*} [Fintype ι] [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {X : Ω → ι → ℝ} {Y : Ω' → ι → ℝ} (hx : HasGaussianLaw X P) (hy : HasGaussianLaw Y Q)
    (hm : ∀ i, (∫ ω, X ω i ∂P) = ∫ ω, Y ω i ∂Q)
    (hv : ∀ i j, cov[fun ω => X ω i, fun ω => X ω j; P] =
      cov[fun ω => Y ω i, fun ω => Y ω j; Q]) :
    P.map X = Q.map Y := by
  classical
  have := hx.isProbabilityMeasure
  have := hy.isProbabilityMeasure
  have := hx.isGaussian_map
  have := hy.isGaussian_map
  apply Measure.ext_of_charFunDual
  funext l
  let c (i : ι) := l (Pi.single i 1)
  have hl (x : ι → ℝ) : l x = ∑ i, c i * x i := by
    have h (i : ι) : c i * x i = l (Pi.single i (x i)) := by
      rw [mul_comm, ← smul_eq_mul, show c i = l (Pi.single i 1) from rfl, ← map_smul]
      congr 1
      ext j
      by_cases h : j = i <;> simp [h]
    simp_rw [h, ← map_sum, Finset.univ_sum_single]
  rw [hx.charFunDual_map_eq_fun, hy.charFunDual_map_eq_fun]
  simp_rw [hl]
  rw [integral_finsetSum _ (fun i _ => (hx.eval i).integrable.const_mul _),
    integral_finsetSum _ (fun i _ => (hy.eval i).integrable.const_mul _),
    variance_fun_sum (fun i => (hx.eval i).memLp_two.const_mul _),
    variance_fun_sum (fun i => (hy.eval i).memLp_two.const_mul _)]
  simp_rw [integral_const_mul, hm, covariance_const_mul_left, covariance_const_mul_right, hv]

theorem wiener_of_covariance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Profile} (v : ℝ≥0) (hx : Measurable X)
    (hg : IsGaussianProcess (fun t ω => X ω t) P)
    (hm : ∀ t, (∫ ω, X ω t ∂P) = 0)
    (hv : ∀ s t, cov[fun ω => X ω s, fun ω => X ω t; P] =
      v * min (s : ℝ) (t : ℝ)) :
    P.map X = (wienerMeasure v : Measure Profile) := by
  have hw := isWienerMeasure_wienerMeasure v
  apply eq_wienerMeasure_of_isWienerMeasure
  apply isWienerMeasure_iff.mpr
  intro J
  rw [Measure.map_map (ContinuousMap.measurable_evalFinset J) hx, ← hw.map_evalFinset J]
  apply gaussian_vector_ext (hg.hasGaussianLaw J) (hw.hasGaussianLaw_evalFinset J)
  · exact fun i => (hm i).trans (hw.integral_eval i).symm
  · exact fun i j => (hv i j).trans (hw.covariance_eval i j).symm


namespace Partition
variable {L σ : ℝ} {d : ℕ} (p : Partition L d)

def blockTime (i : Fin d) : C(unitInterval,unitInterval) :=
  ⟨fun t => Geometry.clampUnit ((p.x i.castSucc + p.width i * (t : ℝ))/L),
    continuous_projIcc.comp (by fun_prop)⟩

def blockPath (i : Fin d) (f : Profile) : Profile :=
  f.comp (p.blockTime i) - ContinuousMap.const _ (f (p.unitPoint i.castSucc))

theorem blockPath_apply (i : Fin d) (f : Profile) (t : unitInterval) :
    p.blockPath i f t = f (p.blockTime i t) - f (p.unitPoint i.castSucc) := rfl

@[fun_prop] theorem continuous_blockPath (i : Fin d) : Continuous (p.blockPath i) :=
  (ContinuousMap.continuous_precomp (p.blockTime i)).sub
    (ContinuousMap.continuous_const'.comp (continuous_eval_const _))

theorem blockTime_val (hL : 0 < L) (i : Fin d) (t : unitInterval) :
    (p.blockTime i t : ℝ) = (p.x i.castSucc + p.width i * (t : ℝ))/L := by
  have hl := p.strictMono.monotone (Fin.zero_le i.castSucc)
  have hr := p.strictMono.monotone (Fin.le_last i.succ)
  rw [p.left] at hl
  rw [p.right] at hr
  have hp := p.width_pos i
  have h : (p.x i.castSucc + p.width i * (t : ℝ))/L ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (add_nonneg hl (mul_nonneg hp.le t.property.1)) hL.le,
      (div_le_one hL).mpr ?_⟩
    have he := mul_le_of_le_one_right hp.le t.property.2
    unfold width at he ⊢
    linarith
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one h)

@[simp] theorem blockTime_start (i : Fin d) : p.blockTime i 0 = p.unitPoint i.castSucc := by
  apply Subtype.ext
  simp [blockTime, Geometry.clampUnit, unitPoint, unitPosition, Set.projIcc]

@[simp] theorem blockTime_end (i : Fin d) : p.blockTime i 1 = p.unitPoint i.succ := by
  apply Subtype.ext
  simp [blockTime, Geometry.clampUnit, unitPoint, unitPosition, Set.projIcc, width]

@[simp] theorem blockPath_end (i : Fin d) (f : Profile) :
    pathEnd (p.blockPath i f) = p.increment f i := by
  simp [pathEnd, blockPath_apply, increment]

theorem blockTime_mono (hL : 0 < L) (i : Fin d) : Monotone (p.blockTime i) := by
  intro s t hst
  change (p.blockTime i s : ℝ) ≤ p.blockTime i t
  rw [p.blockTime_val hL, p.blockTime_val hL]
  exact div_le_div_of_nonneg_right (by gcongr; exact (p.width_pos i).le) hL.le

theorem blockTime_bounds (hL : 0 < L) (i : Fin d) (s : unitInterval) :
    p.unitPoint i.castSucc ≤ p.blockTime i s ∧ p.blockTime i s ≤ p.unitPoint i.succ := by
  simpa only [blockTime_start, blockTime_end] using
    And.intro (p.blockTime_mono hL i (show 0 ≤ s from s.property.1))
      (p.blockTime_mono hL i (show s ≤ 1 from s.property.2))

theorem blocks_gaussian (σ : ℝ) {ι : Type*} (i : ι → Fin d) (t : ι → unitInterval) :
    IsGaussianProcess (fun j f => p.blockPath (i j) f (t j)) (wienerLaw L σ) := by
  classical
  apply (gaussian_wiener L σ).of_isGaussianProcess
  intro j
  let a := p.blockTime (i j) (t j)
  let b := p.unitPoint (i j).castSucc
  exact ⟨{a,b}, { toFun := fun x => x ⟨a, by simp⟩ - x ⟨b, by simp⟩
                  map_add' := by intros; simp; ring
                  map_smul' := by intros; simp; ring }, fun _ => rfl⟩

theorem blockPath_cov (σ : ℝ) (i j : Fin d) (s t : unitInterval) :
    cov[fun f => p.blockPath i f s, fun f => p.blockPath j f t; wienerLaw L σ] =
    ((σ*L).toNNReal : ℝ) *
      (min (p.blockTime i s : ℝ) (p.blockTime j t : ℝ) -
       min (p.blockTime i s : ℝ) (p.unitPoint j.castSucc : ℝ) -
       min (p.unitPoint i.castSucc : ℝ) (p.blockTime j t : ℝ) +
       min (p.unitPoint i.castSucc : ℝ) (p.unitPoint j.castSucc : ℝ)) := by
  have hw := isWienerMeasure_wienerMeasure (σ * L).toNNReal
  simp only [blockPath_apply, wienerLaw]
  rw [covariance_fun_sub_fun_sub (hw.hasGaussianLaw_eval _).memLp_two
    (hw.hasGaussianLaw_eval _).memLp_two (hw.hasGaussianLaw_eval _).memLp_two
    (hw.hasGaussianLaw_eval _).memLp_two]
  simp only [hw.covariance_eval]
  ring

theorem blockPath_law (hL : 0 < L) (hσ : 0 ≤ σ) (i : Fin d) :
    (wienerLaw L σ).map (p.blockPath i) = wienerLaw (p.width i) σ := by
  have hw := isWienerMeasure_wienerMeasure (σ * L).toNNReal
  apply wiener_of_covariance _ (p.continuous_blockPath i).measurable
    (p.blocks_gaussian σ (fun _ : unitInterval => i) id)
  · intro t
    simp only [blockPath_apply, wienerLaw]
    rw [integral_sub (hw.hasGaussianLaw_eval _).integrable
      (hw.hasGaussianLaw_eval _).integrable, hw.integral_eval, hw.integral_eval, sub_zero]
  intro s t
  have hs := Subtype.coe_le_coe.mpr (p.blockTime_bounds hL i s).1
  have ht := Subtype.coe_le_coe.mpr (p.blockTime_bounds hL i t).1
  have hw' := p.width_pos i
  rw [p.blockPath_cov, min_eq_right hs, min_eq_left ht, min_self,
    Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  have hm : p.blockTime i (min s t) = min (p.blockTime i s) (p.blockTime i t) :=
    (p.blockTime_mono hL i).map_min
  rw [show min (p.blockTime i s : ℝ) (p.blockTime i t : ℝ) =
      p.blockTime i (min s t) from congrArg Subtype.val hm.symm,
    p.blockTime_val hL, p.unitPoint_val hL]
  change σ * L * ((_ + _ * min (s : ℝ) (t : ℝ)) / L - _ - _ + _) = _
  field_simp
  ring


theorem blockPath_cross_lt (σ : ℝ) (hL : 0 < L) {i j : Fin d} (hij : i < j)
    (s t : unitInterval) :
    cov[fun f => p.blockPath i f s, fun f => p.blockPath j f t; wienerLaw L σ] = 0 := by
  have ha := Subtype.coe_le_coe.mpr (p.blockTime_bounds hL i s).1
  have hb := Subtype.coe_le_coe.mpr ((p.blockTime_bounds hL i s).2.trans
    ((p.unitPoint_mono hL).monotone (show i.succ ≤ j.castSucc from hij)))
  have hc := Subtype.coe_le_coe.mpr (p.blockTime_bounds hL j t).1
  rw [p.blockPath_cov, min_eq_left (hb.trans hc), min_eq_left hb,
    min_eq_left (ha.trans (hb.trans hc)), min_eq_left (ha.trans hb)]
  ring

theorem blockPath_independent (σ : ℝ) (hL : 0 < L) :
    iIndepFun (p.blockPath) (wienerLaw L σ) := by
  let X : Fin d → unitInterval → Profile → ℝ := fun i t f => p.blockPath i f t
  have hg : IsGaussianProcess (fun (u : (i : Fin d) × unitInterval) f =>
      X u.1 u.2 f) (wienerLaw L σ) := p.blocks_gaussian (ι := (i : Fin d) × unitInterval) σ (fun u => u.1) (fun u => u.2)
  have hi : iIndepFun (fun i f t => X i t f) (wienerLaw L σ) := by
    apply hg.iIndepFun_of_covariance_eq_zero (X := X)
    · intro i t; unfold X; fun_prop
    intro i j hij s t
    rcases hij.lt_or_gt with h|h
    · exact p.blockPath_cross_lt σ hL h s t
    rw [covariance_comm]
    exact p.blockPath_cross_lt σ hL h t s
  unfold iIndepFun Kernel.iIndepFun
  simp_rw [profile_comap (p.blockPath _)]
  exact hi

theorem blockPaths_preserving (hL : 0 < L) (hσ : 0 ≤ σ) :
    MeasurePreserving (fun f i => p.blockPath i f) (wienerLaw L σ)
      (Measure.pi (fun i => wienerLaw (p.width i) σ)) := by
  refine ⟨by fun_prop, ?_⟩
  rw [(p.blockPath_independent σ hL).map_fun_eq_pi_map
    (fun i => (p.continuous_blockPath i).aemeasurable)]
  simp_rw [p.blockPath_law hL hσ]

end Partition
end KPZJT
