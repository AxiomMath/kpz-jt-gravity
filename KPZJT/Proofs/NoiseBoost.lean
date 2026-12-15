import KPZJT.Proofs.NoiseSymmetric
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

def standardNorm := lpNorm id 32 (gaussianReal 0 1)
def boost := 1 + Real.sqrt 31 * standardNorm

theorem boost_ge : 1 ≤ boost :=
  le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) lpNorm_nonneg)

theorem boost_pos : 0 < boost := zero_lt_one.trans_le boost_ge

variable {Λ : Type*} [MeasurableSpace Λ] {P : Measure Λ} [IsProbabilityMeasure P]
  {G X Y U₁ V : Λ → ℝ} {v : ℝ≥0}

theorem lp_gaussian_sq (hg : HasLaw G (gaussianReal 0 v) P) :
    lpNorm G 2 P ^ 2 = v := by
  have h := hg.variance_eq
  rw [variance_id_gaussianReal,variance_eq_integral hg.aemeasurable,hg.integral_eq,
    integral_id_gaussianReal] at h
  simpa only [lp_sq hg.aemeasurable.aestronglyMeasurable,sub_zero] using h

theorem lp_gaussian_32 (hg : HasLaw G (gaussianReal 0 v) P) :
    lpNorm G 32 P = Real.sqrt v * standardNorm := by
  have h : HasLaw ((Real.sqrt v) • (id : ℝ → ℝ)) (gaussianReal 0 v) (gaussianReal 0 1) := by
    refine ⟨by fun_prop,?_⟩
    change (gaussianReal 0 1).map (Real.sqrt v * ·) = _
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    exact congrArg (gaussianReal 0) (NNReal.eq (Real.sq_sqrt v.property))
  rw [← toReal_eLpNorm,(hg.identDistrib h).eLpNorm_eq,toReal_eLpNorm,lpNorm_const_smul,
    coe_nnNorm,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rfl

theorem boost_gaussian (hg : HasLaw G (gaussianReal 0 v) P) :
    31 * lpNorm G 32 P ^ 2 ≤ boost^2 * lpNorm G 2 P ^ 2 := by
  rw [lp_gaussian_sq hg,lp_gaussian_32 hg,mul_pow,Real.sq_sqrt (show 0 ≤ (v:ℝ) from v.property)]
  have h : 0 ≤ standardNorm := lpNorm_nonneg
  have h1 := pow_le_pow_left₀ (show 0 ≤ Real.sqrt 31 * standardNorm by positivity)
    (show Real.sqrt 31 * standardNorm ≤ boost by unfold boost; linarith) 2
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 31)] at h1
  nlinarith [mul_le_mul_of_nonneg_right h1 v.property]

structure Bound (P : Measure Λ) (X Y : Λ → ℝ) : Prop where
  hi : MemLp X 2 P
  lo : MemLp Y 32 P
  norm : lpNorm Y 32 P ≤ lpNorm X 2 P

theorem Bound.const (P : Measure Λ) [IsProbabilityMeasure P] (c : ℝ) :
    Bound P (fun _ => c) (fun _ => c) := by
  refine ⟨memLp_const _,memLp_const _,?_⟩
  rw [lpNorm_const (by norm_num) (NeZero.ne P),lpNorm_const (by norm_num) (NeZero.ne P)]
  simp

theorem Bound.step (hx : Bound P X Y) (hu : Bound P U₁ V) (hg : HasLaw G (gaussianReal 0 v) P)
    (i1 : IndepFun (fun ω => (X ω,U₁ ω)) G P)
    (i2 : IndepFun (fun ω => (Y ω,V ω)) G P) :
    Bound P (X + boost • (U₁ * G)) (Y + V * G) := by
  have hm : MemLp G 2 P := hg.hasGaussianLaw.memLp_two
  have hn : MemLp G 32 P := hg.hasGaussianLaw.memLp (by simp)
  have h1 : IndepFun U₁ G P := i1.comp measurable_snd measurable_id
  have h2 : IndepFun V G P := i2.comp measurable_snd measurable_id
  have h3 : MemLp (boost • (U₁ * G)) 2 P :=
    (indep_mem_two hu.hi hm h1).const_smul boost
  have h4 : MemLp (V * G) 32 P := by
    simpa only [Nat.cast_ofNat,Pi.mul_def] using indep_mem (by decide : (32:ℕ) ≠ 0)
      (by simpa using hu.lo) (by simpa using hn) h2
  refine ⟨hx.hi.add h3,hx.lo.add h4,?_⟩
  apply le_of_sq_le_sq _ lpNorm_nonneg
  have h5 := symm_two hx.hi h3 (symm_law hx.hi.aemeasurable hu.hi.aemeasurable hg i1 boost)
  have h6 := symm_law hx.lo.aemeasurable hu.lo.aemeasurable hg i2 1
  rw [one_smul] at h6
  have h7 := symm_bound hx.lo h4 h6
  rw [h5,lpNorm_const_smul,coe_nnNorm,Real.norm_of_nonneg boost_pos.le]
  refine h7.trans (add_le_add (pow_le_pow_left₀ lpNorm_nonneg hx.norm 2) ?_)
  have e1 : lpNorm (U₁ * G) 2 P = lpNorm U₁ 2 P * lpNorm G 2 P := indep_norm_two hu.hi hm h1
  have e2 : lpNorm (V * G) 32 P = lpNorm V 32 P * lpNorm G 32 P := by
    simpa only [Nat.cast_ofNat,Pi.mul_def] using indep_norm (by decide : (32:ℕ) ≠ 0)
      (by simpa using hu.lo) (by simpa using hn) h2
  rw [e1,e2]
  convert mul_le_mul (pow_le_pow_left₀ lpNorm_nonneg hu.norm 2) (boost_gaussian hg)
    (show 0 ≤ 31 * lpNorm G 32 P ^ 2 by positivity) (sq_nonneg _) using 1 <;> ring

end KPZJT.Robin
