import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic

noncomputable section

open Set Filter
open scoped Topology

namespace KPZJT.Geometry

private theorem scalar_taylor_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {x y : ℝ}
    (hxy : x ≠ y) :
    ∃ ξ ∈ uIoo x y, f y - f x - deriv f x * (y-x) =
      deriv (deriv f) ξ * (y-x)^2/2 := by
  obtain ⟨ξ,hξ,hEq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 1) hxy (hf.contDiffOn)
  refine ⟨ξ,hξ,?_⟩
  rw [taylorWithinEval_succ] at hEq
  have hd : derivWithin f (uIcc x y) x = deriv f x :=
    (hf.differentiable (by norm_num) x).derivWithin
      ((uniqueDiffOn_uIcc hxy) x left_mem_uIcc)
  have hZero : taylorWithinEval f 0 (uIcc x y) x y = f x := by
    simp [taylorWithinEval, taylorWithin, taylorCoeffWithin]
  simp only [hZero, Nat.cast_zero, zero_add, Nat.cast_one,
    mul_one, inv_one, pow_one, one_mul, iteratedDerivWithin_one, hd, smul_eq_mul,
    iteratedDeriv_succ, iteratedDeriv_zero, Nat.reduceAdd, Nat.factorial, Nat.mul_one] at hEq
  norm_num at hEq
  linarith

private theorem abs_sub_le_of_mem_uIoo {x y ξ : ℝ} (hξ : ξ ∈ uIoo x y) :
    |ξ-x| ≤ |y-x| := by
  rcases le_total x y with hxy | hyx
  · rw [uIoo_of_le hxy] at hξ
    rw [abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg (sub_nonneg.mpr hξ.1.le)]
    linarith [hξ.2]
  · rw [uIoo_comm, uIoo_of_le hyx] at hξ
    rw [abs_of_nonpos (sub_nonpos.mpr hyx), abs_of_nonpos (sub_nonpos.mpr hξ.2.le)]
    linarith [hξ.1]

def quadraticRemainder (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  f y - f x - deriv f x * (y-x)

theorem quadraticRemainder_norm_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (M : ℝ)
    (hM : ∀ y, ‖deriv (deriv f) y‖ ≤ M) (x y : ℝ) :
    ‖quadraticRemainder f x y‖ ≤ M * (y-x)^2/2 := by
  by_cases hxy : x = y
  · subst y
    simp [quadraticRemainder]
  · obtain ⟨ξ,_,he⟩ := scalar_taylor_two hf hxy
    rw [quadraticRemainder, he, norm_div, norm_mul, Real.norm_of_nonneg (sq_nonneg _),
      show ‖(2 : ℝ)‖ = 2 by norm_num]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hM ξ) (sq_nonneg _)) two_pos.le

theorem quadraticRemainder_tendsto {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    Tendsto (fun y => quadraticRemainder f x y / (y-x)^2)
      (𝓝[≠] x) (𝓝 (deriv (deriv f) x / 2)) := by
  classical
  have h₂ : Continuous (deriv (deriv f)) := by
    have hd : ContDiff ℝ 1 (deriv f) := by
      change ContDiff ℝ (1+1) f at hf
      rw [contDiff_succ_iff_deriv] at hf
      exact hf.2.2
    exact (contDiff_one_iff_deriv.mp hd).2
  let ξ (y : ℝ) : ℝ := if h : x ≠ y then (scalar_taylor_two hf h).choose else x
  have hx (y : ℝ) (hy : x ≠ y) := (scalar_taylor_two hf hy).choose_spec
  have hξ : Tendsto ξ (𝓝[≠] x) (𝓝 x) := by
    apply tendsto_iff_dist_tendsto_zero.2
    have hNorm : Tendsto (fun y : ℝ => |y-x|) (𝓝[≠] x) (𝓝 0) := by
      have h : Continuous (fun y : ℝ => |y-x|) := by fun_prop
      have ht := h.continuousAt (x := x) |>.tendsto
      change Tendsto (fun y : ℝ => |y-x|) (𝓝 x) (𝓝 |x-x|) at ht
      rw [sub_self, abs_zero] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    refine squeeze_zero (fun _ => dist_nonneg) (fun y => ?_) hNorm
    by_cases hy : x ≠ y
    · rw [Real.dist_eq]
      dsimp only [ξ]
      rw [dite_eq_left hy]
      exact abs_sub_le_of_mem_uIoo (hx y hy).1
    · dsimp only [ξ]
      rw [dite_eq_right hy, dist_self]
      exact abs_nonneg _
  have h := ((h₂.continuousAt (x := x)).tendsto.comp hξ).div_const 2
  refine h.congr' ?_
  have hne : ∀ᶠ y in 𝓝[≠] x, y ≠ x := self_mem_nhdsWithin
  filter_upwards [hne] with y hy
  change deriv (deriv f) (ξ y) / 2 = _
  have he : quadraticRemainder f x y = deriv (deriv f) (ξ y) * (y-x)^2/2 := by
    unfold quadraticRemainder
    dsimp only [ξ]
    rw [dite_eq_left hy.symm]
    exact (hx y hy.symm).2
  calc
    _ = (deriv (deriv f) (ξ y) * (y-x)^2 / 2) / (y-x)^2 := by
      field_simp [sub_ne_zero.mpr hy]
    _ = _ := (congrArg (fun z : ℝ => z / (y-x)^2) he).symm

private theorem movingDifference_meanValue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : Differentiable ℝ f) (p q : E) {t : ℝ} (ht : 0 < t) :
    ∃ s ∈ Ioo 0 t, (f (p+t • q)-f p)/t = fderiv ℝ f (p+s • q) q := by
  let g := fun s : ℝ => f (p+s • q)
  have hDeriv (s : ℝ) :
      HasDerivAt g (fderiv ℝ f (p+s • q) q) s := by
    have hLine : HasDerivAt (fun s => p+s • q) q s := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id s).smul_const q).const_add p
    exact (hf (p+s • q)).hasFDerivAt.comp_hasDerivAt s hLine
  have hg : Differentiable ℝ g := fun s => (hDeriv s).differentiableAt
  obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope g ht hg.continuous.continuousOn hg.differentiableOn
  rw [(hDeriv s).deriv] at he
  exact ⟨s,hs,by simpa only [g, zero_smul, add_zero, sub_zero] using he.symm⟩

theorem movingDifference_norm_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : Differentiable ℝ f) (M : ℝ) (hM : ∀ p, ‖fderiv ℝ f p‖ ≤ M)
    (p q : E) {t : ℝ} (ht : 0 < t) :
    ‖(f (p+t • q)-f p)/t‖ ≤ M * ‖q‖ := by
  obtain ⟨s,_,he⟩ := movingDifference_meanValue hf p q ht
  rw [he]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))

theorem movingDifference_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) {x v : ℝ → E} {p q : E}
    (hx : Tendsto x (𝓝[>] 0) (𝓝 p)) (hv : Tendsto v (𝓝[>] 0) (𝓝 q)) :
    Tendsto (fun t => (f (x t+t • v t)-f (x t))/t) (𝓝[>] 0) (𝓝 (fderiv ℝ f p q)) := by
  classical
  let existsStep (t : ℝ) (ht : 0 < t) :=
    movingDifference_meanValue (hf.differentiable one_ne_zero) (x t) (v t) ht
  let θ (t : ℝ) : ℝ := if ht : 0 < t then (existsStep t ht).choose else 0
  have hLarge : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hθ : Tendsto θ (𝓝[>] 0) (𝓝 0) := by
    have hh : ∀ᶠ t in 𝓝[>] (0 : ℝ), θ t ∈ Ioo 0 t := hLarge.mono fun t ht => by
      dsimp only [θ]
      rw [dite_eq_left ht]
      exact (existsStep t ht).choose_spec.1
    exact squeeze_zero' (hh.mono fun _ h => h.1.le) (hh.mono fun _ h => h.2.le)
      (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hp := hx.add (hθ.smul hv)
  rw [zero_smul, add_zero] at hp
  have hDf := ((hf.continuous_fderiv one_ne_zero).continuousAt (x := p)).tendsto.comp hp
  have hApply : Continuous (fun w : (E →L[ℝ] ℝ) × E => w.1 w.2) := by fun_prop
  have h := hApply.continuousAt.tendsto.comp (hDf.prodMk_nhds hv)
  refine h.congr' ?_
  filter_upwards [hLarge] with t ht
  change fderiv ℝ f (x t + θ t • v t) (v t) = _
  dsimp only [θ]
  rw [dite_eq_left ht]
  exact (existsStep t ht).choose_spec.2.symm

end KPZJT.Geometry
