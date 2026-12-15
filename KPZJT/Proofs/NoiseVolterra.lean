import KPZJT.Proofs.NoiseFormula
import KPZJT.Proofs.RobinOperator
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

open Complex (I)

variable {T L a b s t : ℝ} {X : RV} {d : ℕ} {v : Control} {F : Wave}

def atTime (F : Wave) (t : ℝ) := F.curry (clamp t)

theorem atTime_cont (F : Wave) : Continuous (atTime F) :=
  F.curry.continuous.comp continuous_projIcc

@[simp] theorem atTime_unit (F : Wave) (r : U) : atTime F r = F.curry r := by
  rw [atTime,show clamp r = r from Set.projIcc_val zero_le_one _]

@[simp] theorem atTime_zero (F : Wave) : atTime F 0 = F.curry 0 := atTime_unit F 0

@[simp] theorem atTime_one (F : Wave) : atTime F 1 = F.curry 1 := atTime_unit F 1

def forcing (L T : ℝ) (F : Wave) (k : ℕ) (z : ℝ) : State :=
  (I * T) • harmonic L k F (clamp z)

theorem forcing_cont (L T : ℝ) (F : Wave) (k : ℕ) : Continuous (forcing L T F k) :=
  ((harmonic_cont L k F).comp (show Continuous clamp from continuous_projIcc)).const_smul (I*T)

def shifted (hL : 0 < L) (a b T : ℝ) (F : Wave) (k : ℕ) (t z : ℝ) :=
  evolve hL a b (T*(t-z)) (forcing L T F k z)

theorem shifted_cont (hL : 0 < L) (a b T : ℝ) (F : Wave) (k : ℕ) :
    Continuous (Function.uncurry (shifted hL a b T F k)) :=
  evolve_cont hL a b (t := fun p : ℝ × ℝ => T*(p.1-p.2)) (by fun_prop)
    ((forcing_cont L T F k).comp continuous_snd)

def slice (hL : 0 < L) (a b T : ℝ) (v : Control) (F : Wave) (k : ℕ) (t z : ℝ) :=
  v k z • shifted hL a b T F k t z

theorem slice_int (hL : 0 < L) (a b T : ℝ) (hv : Drive d X v) (F : Wave) (k : ℕ) (t p q : ℝ) :
    IntegrableOn (slice hL a b T v F k t) (Ioc p q) := by
  have hc : Continuous (shifted hL a b T F k t) :=
    (shifted_cont hL a b T F k).comp (continuous_const.prodMk continuous_id)
  exact ((hv.int k).integrableOn.smul_continuousOn hc.continuousOn isCompact_Icc).mono_set
    Ioc_subset_Icc_self

theorem frequency_eq (hL : 0 < L) (a b T : ℝ) (hv : Drive d X v) (F : Wave) (r x : U) (k : ℕ) :
    frequency L a b T v F r x k = (∫ z in cut r, slice hL a b T v F k r z) x := by
  let e := ContinuousMap.evalCLM ℝ (M := ℂ) x
  change _ = e (∫ z in cut r, slice hL a b T v F k r z)
  erw [← e.integral_comp_comm (slice_int hL a b T hv F k r 0 r),frequency,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro z hz
  have he := clamp_val (r := r) hz
  simp only [e,ContinuousMap.evalCLM_apply,slice,shifted,forcing,evolve_smul,ContinuousMap.smul_apply,
    evolve_apply,hit,he,smul_eq_mul,Complex.real_smul]
  ring

theorem Formula.start (h : Formula L a b T d v F) (hL : 0 < L) (hv : Drive d X v)
    (ht : t ∈ Icc (0:ℝ) 1) :
    atTime F t = evolve hL a b (T*t) (atTime F 0) +
      ∑ k ∈ Finset.range d, ∫ z in Ioc 0 t, slice hL a b T v F k t z := by
  let r : U := ⟨t,ht⟩
  change atTime F r = _
  rw [atTime_unit,atTime_zero]
  ext1 x
  simp only [ContinuousMap.curry_apply,h r x,frequency_eq hL a b T hv F,ContinuousMap.add_apply,
    ContinuousMap.sum_apply]
  rfl

theorem slice_split (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (hv : Drive d X v)
    (F : Wave) (k : ℕ) (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫ z in Ioc 0 t, slice hL a b T v F k t z) =
      evolve hL a b (T*(t-s)) (∫ z in Ioc 0 s, slice hL a b T v F k s z) +
      ∫ z in Ioc s t, slice hL a b T v F k t z := by
  have hi := slice_int hL a b T hv F k
  have he := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mpr (hi t _ _))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr (hi t _ _))
  rw [intervalIntegral.integral_of_le hs,intervalIntegral.integral_of_le hst,
    intervalIntegral.integral_of_le (hs.trans hst)] at he
  rw [← he,← (evolve hL a b (T*(t-s))).integral_comp_comm (hi s 0 s)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro z hz
  simp only [slice,shifted,map_smul,← evolve_add hL a b (mul_nonneg hT.le (sub_nonneg.mpr hst))
    (mul_nonneg hT.le (sub_nonneg.mpr hz.2)),show T*(t-s)+T*(s-z)=T*(t-z) by ring]

theorem Formula.restart (h : Formula L a b T d v F) (hL : 0 < L) (hT : 0 < T)
    (hv : Drive d X v) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    atTime F t - evolve hL a b (T*(t-s)) (atTime F s) =
      ∑ k ∈ Finset.range d, ∫ z in Ioc s t, slice hL a b T v F k t z := by
  rw [h.start hL hv ⟨hs.trans hst,ht⟩,h.start hL hv ⟨hs,hst.trans ht⟩,map_add,
    ← evolve_add hL a b (mul_nonneg hT.le (sub_nonneg.mpr hst)) (mul_nonneg hT.le hs),
    show T*(t-s)+T*s=T*t by ring,map_sum]
  simp_rw [slice_split hL a b hT hv F _ hs hst,Finset.sum_add_distrib]
  abel

end KPZJT.Robin
