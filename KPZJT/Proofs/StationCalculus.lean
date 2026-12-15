import KPZJT.Proofs.StationReduce
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}

variable {f g h k : Profile}
open Real (pi)

theorem clamp_cont : Continuous clamp := continuous_projIcc

@[simp] theorem clamp_val (x : U) : clamp x = x := Set.projIcc_of_mem zero_le_one x.2

theorem clamp_real {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : (clamp x:ℝ) = x :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hx)

theorem unit_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : U → E) :
    (∫ y, f y) = ∫ y in (0:ℝ)..1, f (clamp y) := by
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    ← integral_subtype measurableSet_Icc (fun x => f (clamp x))]
  simp

def D1 (f g : Profile) := ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (fun y => f (clamp y)) (g (clamp x)) x

theorem D1.integral (hf : D1 f g) : (∫ x, g x) = f 1 - f 0 := by
  rw [unit_int]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (f.continuous.comp clamp_cont).continuousOn hf
    ((g.continuous.comp clamp_cont).intervalIntegrable _ _)
  exact h.trans (by simp [clamp,Geometry.clampUnit])

theorem D1.parts (hf : D1 f g) (hh : D1 h k) :
    overlapSpace g h + overlapSpace f k = f 1*h 1-f 0*h 0 := by
  have he : D1 (f*h) (g*h+f*k) := fun x hx => (hf x hx).mul (hh x hx)
  rw [overlapSpace,overlapSpace,← integral_add (f := fun x => g x*h x) (g := fun x => f x*k x)
    (intU (g.continuous.mul h.continuous)) (intU (f.continuous.mul k.continuous))]
  exact he.integral

def testMode (n : ℕ) : Profile := ⟨mode n,mode_cont n⟩

def dMode (n : ℕ) : Profile := ⟨fun x =>
  -(Real.sqrt 2 * (n*Real.pi)) * Real.sin (n*Real.pi*x), by fun_prop⟩

theorem clamp_deriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun y => (clamp y:ℝ)) 1 x := by
  apply (hasDerivAt_id' x).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact clamp_real (Ioo_subset_Icc_self hy)

theorem mode_D1 (n : ℕ) : D1 (testMode n) (dMode n) := by
  intro x hx
  by_cases hn : n = 0
  · simp [hn,testMode,dMode,mode]; exact hasDerivAt_const _ _
  have h := ((clamp_deriv hx).const_mul (n*Real.pi)).cos.const_mul (Real.sqrt 2)
  simp only [testMode,dMode,ContinuousMap.coe_mk,mode,ite_eq_right hn]
  convert h using 1
  ring

theorem dmode_D1 (n : ℕ) : D1 (dMode n) ((-(n*Real.pi)^2 : ℝ) • testMode n) := by
  intro x hx
  by_cases hn : n = 0
  · simp [hn,testMode,dMode,mode]; exact hasDerivAt_const _ _
  have h := ((clamp_deriv hx).const_mul (n*Real.pi)).sin.const_mul (-(Real.sqrt 2 * (n*Real.pi)))
  simp only [testMode,dMode,ContinuousMap.coe_mk,mode,ite_eq_right hn,
    ContinuousMap.smul_apply,smul_eq_mul]
  convert h using 1
  ring

structure Gen (L a b : ℝ) (f g : Profile) : Prop where
  derivatives : ∃ h : Profile, D1 f h ∧ D1 h ((2*L^2) • g) ∧
    h 0 = L*a*f 0 ∧ h 1 = -(L*b)*f 1

theorem Gen.coefficient (hL : 0 < L) (hg : Gen L a b f g) (n : ℕ) :
    coeff g n = -(freq L*n^2) * coeff f n +
      slope L a * mode n 0 * f 0 + slope L b * mode n 1 * f 1 := by
  obtain ⟨w,h1,h2,h3,h4⟩ := hg.derivatives
  have e1 := (mode_D1 n).parts h2
  have e2 := (dmode_D1 n).parts h1
  rw [overlap_scale,show dMode n 1 = 0 by simp [dMode,Real.sin_nat_mul_pi],
    show dMode n 0 = 0 by simp [dMode]] at e2
  rw [overlap_swap (testMode n),overlap_scale,overlap_swap g,h3,h4] at e1
  change overlapSpace (dMode n) w + 2*L^2*coeff g n =
    mode n 1 * (-(L*b)*f 1) - mode n 0*(L*a*f 0) at e1
  change -(n*Real.pi)^2 * coeff f n + overlapSpace (dMode n) w = _ at e2
  unfold freq slope
  field_simp
  linarith

end Station
end KPZJT.Robin
