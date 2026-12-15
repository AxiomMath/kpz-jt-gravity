import KPZJT.Proofs.StationGrowth
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}

variable {f g : Profile} {x : ℝ}

def mass (f z : Profile) := overlapSpace f (expo z)

def tailInt (f z : Profile) (x : U) :=
  ∫ y in (x:ℝ)..1, f (clamp y) * Real.exp (z (clamp y))

def tail (f z : Profile) (x : U) := (mass f z)⁻¹ * tailInt f z x

def dens (f z : Profile) (x : U) := (mass f z)⁻¹ * (f x * Real.exp (z x))

theorem mass_pos (hf : Strict f) (z : Profile) : 0 < mass f z :=
  overlap_pos hf (expo_strict z)

theorem mass_eq (f z : Profile) : mass f z =
    ∫ y in (0:ℝ)..1, f (clamp y) * Real.exp (z (clamp y)) :=
  unit_int (fun y => f y * Real.exp (z y))

theorem area_mass (L : ℝ) (z : Profile) : pathArea L z = L*mass 1 z := by
  simp [mass,overlapSpace,pathArea]

section
variable {α : Type*} [TopologicalSpace α] {F Z : α → Profile} {X : α → U}

theorem mass_cont (hf : Continuous F) (hz : Continuous Z) :
    Continuous (fun i => mass (F i) (Z i)) :=
  overlap_cont.comp (hf.prodMk (expo_cont.comp hz))

theorem tailInt_cont (hf : Continuous F) (hz : Continuous Z) (hx : Continuous X) :
    Continuous (fun i => tailInt (F i) (Z i) (X i)) := by
  have hc : Continuous (Function.uncurry (fun i y => F i (clamp y) * Real.exp (Z i (clamp y)))) :=
    ((hf.comp continuous_fst).eval (clamp_cont.comp continuous_snd)).mul
      ((hz.comp continuous_fst).eval (clamp_cont.comp continuous_snd)).rexp
  unfold tailInt
  conv => arg 1;ext i;rw [intervalIntegral.integral_symm]
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hc
    (continuous_subtype_val.comp hx)).neg

theorem tail_cont (hf : Continuous F) (hz : Continuous Z) (hx : Continuous X)
    (hp : ∀ i, Strict (F i)) : Continuous (fun i => tail (F i) (Z i) (X i)) :=
  ((mass_cont hf hz).inv₀ fun i => (mass_pos (hp i) _).ne').mul (tailInt_cont hf hz hx)

theorem dens_cont (hf : Continuous F) (hz : Continuous Z) (hx : Continuous X)
    (hp : ∀ i, Strict (F i)) : Continuous (fun i => dens (F i) (Z i) (X i)) :=
  ((mass_cont hf hz).inv₀ fun i => (mass_pos (hp i) _).ne').mul
    ((hf.eval hx).mul (hz.eval hx).rexp)

end

theorem tail_mem (hf : Strict f) (z : Profile) (x : U) : tail f z x ∈ Icc (0:ℝ) 1 := by
  have h (y : ℝ) := mul_pos (hf (clamp y)) (Real.exp_pos (z (clamp y)))
  have h0 : 0 ≤ tailInt f z x := intervalIntegral.integral_nonneg x.2.2 fun y _ => (h y).le
  refine ⟨mul_nonneg (inv_pos.mpr (mass_pos hf z)).le h0,?_⟩
  rw [tail,inv_mul_le_iff₀ (mass_pos hf z),mul_one,mass_eq]
  have hc : Continuous (fun y => f (clamp y) * Real.exp (z (clamp y))) :=
    (f.continuous.comp clamp_cont).mul (z.continuous.comp clamp_cont).rexp
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 x)
    (hc.intervalIntegrable x 1)]
  exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg x.2.1 fun y _ => (h y).le)

@[simp] theorem tail_zero (hf : Strict f) (z : Profile) : tail f z 0 = 1 := by
  change (mass f z)⁻¹ * (∫ y in (0:ℝ)..1, f (clamp y) * Real.exp (z (clamp y))) = 1
  rw [← mass_eq,inv_mul_cancel₀ (mass_pos hf z).ne']

@[simp] theorem tail_one (f z : Profile) : tail f z 1 = 0 := by simp [tail,tailInt]

theorem tailInt_deriv (hx : x ∈ Ioo (0:ℝ) 1) (f z : Profile) :
    HasDerivAt (fun r => tailInt f z (clamp r)) (-(f (clamp x) * Real.exp (z (clamp x)))) x := by
  have hc : Continuous (fun y => f (clamp y) * Real.exp (z (clamp y))) :=
    (f.continuous.comp clamp_cont).mul (z.continuous.comp clamp_cont).rexp
  apply (intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable x 1)
    (hc.stronglyMeasurable.stronglyMeasurableAtFilter) hc.continuousAt).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  simp only [tailInt,clamp_real (Ioo_subset_Icc_self hy),Pi.mul_apply,Function.comp_apply]

theorem tail_deriv (hx : x ∈ Ioo (0:ℝ) 1) (f z : Profile) :
    HasDerivAt (fun r => tail f z (clamp r)) (-dens f z (clamp x)) x := by
  simpa only [dens,tail,mul_neg] using (tailInt_deriv hx f z).const_mul (mass f z)⁻¹

theorem slide_app (c : ℝ) (x y : U) (z : Profile) :
    slide c x z y = z y + c * min (x:ℝ) y := rfl

theorem tailInt_slide (c : ℝ) (x : U) (f z : Profile) :
    tailInt f (slide c x z) x = Real.exp (c*x) * tailInt f z x := by
  rw [tailInt,tailInt,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le x.2.2]
  intro y hy
  dsimp only
  rw [slide_app,clamp_real ⟨x.2.1.trans hy.1,hy.2⟩,min_eq_left hy.1,Real.exp_add]
  ring

theorem mass_slide (c : ℝ) (x : U) (f z : Profile) :
    mass f (slide c x z) =
      (∫ y in (0:ℝ)..x, f (clamp y) * Real.exp (z (clamp y)+c*y)) +
        Real.exp (c*x) * tailInt f z x := by
  have hc : Continuous (fun y => f (clamp y) * Real.exp (slide c x z (clamp y))) :=
    (f.continuous.comp clamp_cont).mul ((slide c x z).continuous.comp clamp_cont).rexp
  rw [mass_eq,← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 x)
    (hc.intervalIntegrable x 1),← tailInt_slide]
  refine congrArg (· + tailInt f (slide c x z) x) ?_
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le x.2.1]
  intro y hy
  dsimp only
  rw [slide_app,clamp_real ⟨hy.1,hy.2.trans x.2.2⟩,min_eq_right hy.2]

end Station
end KPZJT.Robin
