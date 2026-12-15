module

public import KPZJT.Proofs.SpectralQGamma
public import KPZJT.Defs.SpectralDictionary
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

public section

open Filter Set
open scoped Topology

namespace KPZJT

theorem tendstoUniformlyOn_constant_of_joint_continuousAt {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [PseudoMetricSpace Z]
    {K : Set Y} (hK : IsCompact K) {x₀ : X} {c : Z} {f : X → Y → Z}
    (hc : ∀ y ∈ K, ContinuousAt (Function.uncurry f) (x₀, y))
    (heq : ∀ y ∈ K, f x₀ y = c) :
    TendstoUniformlyOn f (fun _ => c) (𝓝 x₀) K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  apply hK.eventually_forall_of_forall_eventually (P := fun x y => dist c (f x y) < ε)
  intro y hy
  have h := (hc y hy).tendsto
  change Tendsto _ _ (𝓝 (f x₀ y)) at h
  rw [heq y hy] at h
  filter_upwards [h.eventually (Metric.ball_mem_nhds c hε)] with z hz
  change dist (f z.1 z.2) c < ε at hz
  simpa only [dist_comm c] using hz

theorem tendstoUniformlyOn_finset_prod {X I J : Type*} [TopologicalSpace X] {l : Filter I} {K : Set X}
    (hK : IsCompact K) (s : Finset J) {F : J → I → X → ℂ} {f : J → X → ℂ}
    (hF : ∀ j ∈ s, TendstoUniformlyOn (F j) (f j) l K)
    (hf : ∀ j ∈ s, ContinuousOn (f j) K) :
    TendstoUniformlyOn (fun i x => ∏ j ∈ s, F j i x) (fun x => ∏ j ∈ s, f j x) l K := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Metric.tendstoUniformlyOn_iff.mpr fun _ hε => .of_forall fun _ _ _ => by simpa
  | insert j s hjs ih =>
    simp only [Finset.prod_insert hjs]
    apply tendstoUniformlyOn_mul_of_bdd
      (hF j (Finset.mem_insert_self _ _))
      (ih (fun k hk => hF k (Finset.mem_insert_of_mem hk))
        (fun k hk => hf k (Finset.mem_insert_of_mem hk)))
      (hK.exists_bound_of_continuousOn (hf j (Finset.mem_insert_self _ _)))
    apply hK.exists_bound_of_continuousOn
    exact continuousOn_finsetProd _ fun k hk => hf k (Finset.mem_insert_of_mem hk)

private noncomputable def logCoshCoefficient (z : ℂ) : ℂ :=
  dslope Complex.log 1 (Complex.cosh z) * (dslope Complex.sinh 0 (z/2))^2 / 2

private theorem continuousAt_logCoshCoefficient : ContinuousAt logCoshCoefficient 0 := by
  have hlog : ContinuousAt (dslope Complex.log 1) 1 :=
    continuousAt_dslope_same.mpr
      (Complex.hasDerivAt_log (Complex.one_mem_slitPlane)).differentiableAt
  have hsinh : ContinuousAt (dslope Complex.sinh 0) 0 :=
    continuousAt_dslope_same.mpr (Complex.hasDerivAt_sinh 0).differentiableAt
  have hcosh := Complex.continuous_cosh.continuousAt (x := 0)
  have hhalf : ContinuousAt (fun z : ℂ => z/2) 0 := by fun_prop
  have hlog' : ContinuousAt (fun z => dslope Complex.log 1 (Complex.cosh z)) 0 :=
    (show ContinuousAt (dslope Complex.log 1) (Complex.cosh 0) by
      simpa only [Complex.cosh_zero] using hlog).comp hcosh
  have hsinh' : ContinuousAt (fun z : ℂ => dslope Complex.sinh 0 (z/2)) 0 :=
    ContinuousAt.comp (g := dslope Complex.sinh 0) (f := fun z : ℂ => z/2)
      (by simpa only [zero_div] using hsinh) hhalf
  exact (hlog'.mul (hsinh'.pow 2)).div_const 2

private theorem logCoshCoefficient_zero : logCoshCoefficient 0 = 1/2 := by
  rw [logCoshCoefficient, Complex.cosh_zero, zero_div, dslope_same, dslope_same,
    (Complex.hasDerivAt_log Complex.one_mem_slitPlane).deriv,
    (Complex.hasDerivAt_sinh 0).deriv]
  simp

private theorem log_cosh_eq (z : ℂ) : Complex.log (Complex.cosh z) =
    z^2 * logCoshCoefficient z := by
  have hlog := sub_smul_dslope Complex.log 1 (Complex.cosh z)
  rw [smul_eq_mul, Complex.log_one, sub_zero] at hlog
  have hsinh := sub_smul_dslope Complex.sinh 0 (z/2)
  rw [smul_eq_mul, Complex.sinh_zero, sub_zero, sub_zero] at hsinh
  have hcosh : Complex.cosh z - 1 = 2 * Complex.sinh (z/2)^2 := by
    have h := Complex.cosh_two_mul (x := z/2)
    rw [show 2 * (z/2) = z by ring] at h
    linear_combination h + Complex.cosh_sq_sub_sinh_sq (z/2)
  rw [← hlog, hcosh, ← hsinh, logCoshCoefficient]
  ring

private theorem awEigenvalue_eq_cosh (eps : ℝ) (lam w : ℂ) :
    awEigenvalue (dictionaryExp eps lam) (dictionaryExp eps w) =
      4 * Complex.exp ((eps : ℂ)*lam/2) *
        Complex.cosh ((eps : ℂ)*(lam+w)/4) * Complex.cosh ((eps : ℂ)*(lam-w)/4) := by
  have h (u : ℂ) : 1 + Complex.exp (2*u) = 2 * Complex.exp u * Complex.cosh u := by
    rw [Complex.cosh, show 2 * Complex.exp u * ((Complex.exp u + Complex.exp (-u)) / 2) =
      Complex.exp u * (Complex.exp u + Complex.exp (-u)) by ring]
    rw [mul_add, ← Complex.exp_add, ← Complex.exp_add,
      show u+u=2*u by ring, add_neg_cancel, Complex.exp_zero, add_comm]
  unfold awEigenvalue dictionaryExp
  rw [← Complex.exp_add, ← Complex.exp_sub,
    show (eps : ℂ)*lam/2 + (eps : ℂ)*w/2 = 2*((eps : ℂ)*(lam+w)/4) by ring,
    show (eps : ℂ)*lam/2 - (eps : ℂ)*w/2 = 2*((eps : ℂ)*(lam-w)/4) by ring, h, h]
  calc
    _ = 4 * (Complex.exp ((eps : ℂ)*(lam+w)/4) * Complex.exp ((eps : ℂ)*(lam-w)/4)) *
        Complex.cosh ((eps : ℂ)*(lam+w)/4) * Complex.cosh ((eps : ℂ)*(lam-w)/4) := by ring
    _ = _ := by
      rw [← Complex.exp_add]
      congr 4
      ring

theorem tendstoUniformlyOn_dictionaryEigenvalue (lam : ℂ) (tau : ℝ) (m : ℝ → ℕ)
    (hm : Tendsto (fun eps : ℝ => eps^2 * (m eps : ℝ)) (𝓝[>] 0) (𝓝 (4*tau)))
    {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun eps w =>
      awEigenvalue (dictionaryExp eps lam) (dictionaryExp eps w)^m eps /
        (4^m eps * Complex.exp ((eps : ℂ)*lam/2 * m eps)))
      (fun w => Complex.exp ((tau : ℂ)*(lam^2+w^2)/4)) (𝓝[>] 0) K := by
  let a := fun w : ℂ => (lam+w)/4
  let b := fun w : ℂ => (lam-w)/4
  have ha : Continuous a := by dsimp [a]; fun_prop
  have hb : Continuous b := by dsimp [b]; fun_prop
  have hsmall (p : ℂ → ℂ) (hp : Continuous p) :
      TendstoUniformlyOn (fun eps : ℝ => fun w => logCoshCoefficient ((eps : ℂ) * p w))
        (fun _ => 1/2) (𝓝[>] 0) K := by
    refine (TendstoUniformlyOnFilter.mono_left
      (TendstoUniformlyOn.tendstoUniformlyOnFilter
        (tendstoUniformlyOn_constant_of_joint_continuousAt hK (x₀ := (0 : ℝ))
          (f := fun (eps : ℝ) w => logCoshCoefficient ((eps : ℂ) * p w)) ?_ ?_))
      nhdsWithin_le_nhds).tendstoUniformlyOn
    · intro w _
      have h : Continuous (fun v : ℝ × ℂ => (v.1 : ℂ) * p v.2) :=
        (Complex.continuous_ofReal.comp continuous_fst).mul (hp.comp continuous_snd)
      exact ContinuousAt.comp (g := logCoshCoefficient) (f := fun v : ℝ × ℂ => (v.1 : ℂ) * p v.2)
        (by simpa using continuousAt_logCoshCoefficient) (h.continuousAt (x := (0, w)))
    · intro w _
      simp [logCoshCoefficient_zero]
  have hpow (p : ℂ → ℂ) (hp : Continuous p) :
      TendstoUniformlyOn (fun eps : ℝ => fun w =>
        ((eps : ℂ)^2 * (m eps : ℂ)) * (p w)^2 *
          logCoshCoefficient ((eps : ℂ) * p w))
        (fun w => ((4*tau : ℝ) : ℂ) * (p w)^2 * (1/2)) (𝓝[>] 0) K := by
    have hm' : Tendsto (fun eps : ℝ => (eps : ℂ)^2 * (m eps : ℂ))
        (𝓝[>] 0) (𝓝 ((4*tau : ℝ) : ℂ)) := by
      simpa only [Function.comp_def, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_natCast] using Complex.continuous_ofReal.continuousAt.tendsto.comp hm
    have hid : TendstoUniformlyOn (fun (_ : ℝ) (w : ℂ) => p w ^ 2)
        (fun w => p w ^ 2) (𝓝[>] 0) K :=
      Metric.tendstoUniformlyOn_iff.2 fun ε hε => .of_forall fun _ _ _ => by simpa
    apply tendstoUniformlyOn_mul_of_bdd
      (tendstoUniformlyOn_mul_of_bdd (hm'.tendstoUniformlyOn_const K) hid
        ⟨‖((4*tau : ℝ) : ℂ)‖, fun _ _ => le_rfl⟩
        (hK.exists_bound_of_continuousOn (hp.pow 2).continuousOn))
      (hsmall p hp)
      (hK.exists_bound_of_continuousOn ((hp.pow 2).const_mul _).continuousOn)
      ⟨‖(1/2 : ℂ)‖, fun _ _ => le_rfl⟩
  have hlim (w : ℂ) : ((4*tau : ℝ) : ℂ) * (a w)^2 * (1/2) +
      ((4*tau : ℝ) : ℂ) * (b w)^2 * (1/2) = (tau : ℂ)*(lam^2+w^2)/4 := by
    dsimp [a, b]
    push_cast
    ring
  have hprod := ((hpow a ha).add (hpow b hb)).congr_right (fun w _ => hlim w)
  have hB : BddAbove ((fun w : ℂ => (((tau : ℂ)*(lam^2+w^2)/4)).re) '' K) :=
    (hK.image (by fun_prop)).bddAbove
  have hExp := hprod.comp_cexp hB
  apply hExp.congr
  have hslit (p : ℂ → ℂ) (hp : Continuous p) :
      ∀ᶠ eps : ℝ in 𝓝[>] 0, ∀ w ∈ K, Complex.cosh ((eps : ℂ) * p w) ∈ Complex.slitPlane := by
    apply nhdsWithin_le_nhds
    apply hK.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    intro w _
    have hc : Continuous (fun v : ℝ × ℂ => Complex.cosh ((v.1 : ℂ) * p v.2)) :=
      Complex.continuous_cosh.comp <|
        (Complex.continuous_ofReal.comp continuous_fst).mul (hp.comp continuous_snd)
    exact hc.continuousAt.eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds (by simp))
  filter_upwards [hslit a ha, hslit b hb] with eps hA hB w hw
  have hLog (p : ℂ) :
      (eps : ℂ)^2 * (m eps : ℂ) * p^2 * logCoshCoefficient ((eps : ℂ) * p) =
        (m eps : ℂ) * Complex.log (Complex.cosh ((eps : ℂ) * p)) := by
    rw [log_cosh_eq]
    ring
  have hA' := Complex.slitPlane_ne_zero (hA w hw)
  have hB' := Complex.slitPlane_ne_zero (hB w hw)
  change Complex.exp ((eps : ℂ)^2 * (m eps : ℂ) * (a w)^2 *
    logCoshCoefficient ((eps : ℂ) * a w) +
    ((eps : ℂ)^2 * (m eps : ℂ) * (b w)^2 *
      logCoshCoefficient ((eps : ℂ) * b w))) =
    awEigenvalue (dictionaryExp eps lam) (dictionaryExp eps w)^m eps /
      (4^m eps * Complex.exp ((eps : ℂ)*lam/2 * m eps))
  rw [hLog, hLog, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul,
    Complex.exp_log hA', Complex.exp_log hB', awEigenvalue_eq_cosh]
  have harg (p : ℂ) : (eps : ℂ) * p / 4 = (eps : ℂ) * (p / 4) := by ring
  rw [harg, harg]
  dsimp [a, b]
  simp only [mul_pow, mul_comm ((eps : ℂ)*lam/2) (m eps : ℂ), Complex.exp_nat_mul]
  field_simp [Complex.exp_ne_zero]

end KPZJT
