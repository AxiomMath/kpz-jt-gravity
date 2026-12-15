import KPZJT.Proofs.GeometryOscillatorIdentification
import KPZJT.Proofs.Bridge
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Real
namespace KPZJT.Geometry.PartitionMass

variable {σ a r t : ℝ}


def select (σ a : ℝ) (p : ℝ × ℝ) :=
  oscillatorAreaEndpointDensity 1 σ (selectedFrequency a p) p

def factor (a b : ℝ) := Real.cosh a * Real.cosh (b/2)

def radius (σ a b : ℝ) := 4*a*Real.exp (b/2)/(σ*Real.sinh a)

def marginal (σ a b : ℝ) :=
  a / (2*Real.sinh a) * (Real.exp (-(Real.arcosh (factor a b))^2 / (2*lengthTau 1 σ)) /
    Real.sqrt (2*π*lengthTau 1 σ))

theorem tau_pos (hσ : 0 < σ) : 0 < lengthTau 1 σ := by unfold lengthTau; positivity

theorem sinh_pos (ha : 0 < a) : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha

theorem radius_pos (hσ : 0 < σ) (ha : 0 < a) (b : ℝ) : 0 < radius σ a b := by
  have := sinh_pos ha
  unfold radius
  positivity

theorem factor_one (a b : ℝ) : 1 ≤ factor a b :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_cosh _) (Real.one_le_cosh _)

theorem marginal_cont (σ a : ℝ) : Continuous (marginal σ a) := by
  have h : Continuous (fun b => Real.arcosh (factor a b)) :=
    Real.continuousOn_arcosh.comp_continuous
      (show Continuous (factor a) by unfold factor;fun_prop) (fun _ => factor_one ..)
  unfold marginal
  fun_prop

theorem marginal_pos (hσ : 0 < σ) (ha : 0 < a) (b : ℝ) : 0 < marginal σ a b := by
  have := sinh_pos ha
  have := tau_pos hσ
  unfold marginal
  positivity

theorem select_eq (ha : 0 < a) (hσ : 0 < σ) (hr : 0 < r) (b : ℝ) :
    select σ a (r,b) = a / (2*Real.sinh a) *
      (Real.exp (-factor a b * (radius σ a b / r)) *
       hartmanWatson (radius σ a b / r) (lengthTau 1 σ) / r) := by
  have hs := sinh_pos ha
  simp only [select,selectedFrequency,oscillatorAreaEndpointDensity,ite_eq_left hr,
    div_mul_cancel₀ _ hr.ne']
  have he : -2 * (a/r) * (Real.cosh a / Real.sinh a) / σ * (1+Real.exp b) =
      -factor a b * (radius σ a b / r) := by
    rw [factor,radius,Real.cosh_eq (b/2)]
    have hh : Real.exp b = Real.exp (b/2) * Real.exp (b/2) := by rw [← Real.exp_add,add_halves]
    rw [hh,Real.exp_neg]
    field_simp
    ring
  rw [he,show 4*(a/r)*Real.exp (b/2)/(σ*Real.sinh a) = radius σ a b / r by
    unfold radius;field_simp]
  ring

theorem inv_substitution (ht : 0 < t) (F : ℝ → ℝ) :
    (∫ x in Ioi (0:ℝ), F (t/x) / x) = ∫ y in Ioi (0:ℝ), F y / y := by
  let f (x : ℝ) := t/x
  have he (x : ℝ) : f (f x) = x := by simp [f,div_div_eq_mul_div,ht.ne']
  have hi : InjOn f (Ioi 0) := (Function.LeftInverse.injective he).injOn
  have hm : f '' Ioi 0 = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact div_pos ht hy
    exact fun hx => ⟨f x,div_pos ht hx,he x⟩
  have hd (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt f (-(t/x^2)) (Ioi 0) x := by
    have h := ((hasDerivAt_const x t).div (hasDerivAt_id' x) (ne_of_gt hx))
    simpa [f,Pi.div_def,neg_div] using h.hasDerivWithinAt (s := Ioi 0)
  have hh := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi (fun y => F y / y)
  rw [hm] at hh
  refine Eq.trans ?_ hh.symm
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx' : 0 < x := hx
  dsimp only [f]
  rw [abs_neg,abs_of_pos (by positivity : 0 < t/x^2),smul_eq_mul]
  field_simp

theorem select_integral (hσ : 0 < σ) (ha : 0 < a) (b : ℝ) :
    (∫ r, select σ a (r,b)) = marginal σ a b := by
  let F (x : ℝ) := Real.exp (-factor a b*x) * hartmanWatson x (lengthTau 1 σ)
  have he : (fun r => select σ a (r,b)) = (Ioi (0:ℝ)).indicator
      (fun r => a / (2*Real.sinh a) * (F (radius σ a b / r) / r)) := by
    funext r
    by_cases hr : 0 < r
    · rw [indicator_of_mem hr]
      exact select_eq ha hσ hr b
    rw [indicator_of_notMem hr]
    simp [select,oscillatorAreaEndpointDensity,hr]
  rw [he,integral_indicator measurableSet_Ioi,integral_const_mul,
    inv_substitution (radius_pos hσ ha b) F]
  exact congrArg (a / (2*Real.sinh a) * ·)
    (hartmanWatson_laplace_of_one_le (tau_pos hσ) (factor_one a b))



theorem select_meas (hσ : 0 < σ) (ha : 0 < a) : Measurable (select σ a) := by
  classical
  let g (p : ℝ × ℝ) := radius σ a p.2 / p.1
  have hg : Measurable g := by unfold g radius;fun_prop
  have hh := (measurable_hartmanWatson (lengthTau 1 σ)).comp hg
  have hc : Measurable (fun p : ℝ × ℝ => -factor a p.2) :=
    (show Continuous (fun p : ℝ × ℝ => -factor a p.2) by unfold factor;fun_prop).measurable
  have he : select σ a = fun p => if 0 < p.1 then a/(2*Real.sinh a) *
      (Real.exp (-factor a p.2 * g p) * hartmanWatson (g p) (lengthTau 1 σ) / p.1) else 0 := by
    funext p
    by_cases hr : 0 < p.1
    · rw [ite_eq_left hr]
      exact select_eq ha hσ hr p.2
    simp [hr,select,oscillatorAreaEndpointDensity]
  rw [he]
  exact ((((hc.mul hg).exp.mul hh).div measurable_fst).const_mul (a/(2*Real.sinh a))).ite
    (measurableSet_lt measurable_const measurable_fst) measurable_const

theorem select_lintegral (hσ : 0 < σ) (ha : 0 < a) (b : ℝ) :
    (∫⁻ r, ENNReal.ofReal (select σ a (r,b))) = ENNReal.ofReal (marginal σ a b) := by
  have hi : Integrable (fun r => select σ a (r,b)) := by
    by_contra h
    exact (marginal_pos hσ ha b).ne (by rw [← select_integral hσ ha,integral_undef h])
  rw [← select_integral hσ ha,ofReal_integral_eq_lintegral_ofReal hi]
  filter_upwards with r
  by_cases hr : 0 < r
  · rw [select_eq ha hσ hr b]
    have h := hartmanWatson_nonneg (div_pos (radius_pos hσ ha b) hr) (tau_pos hσ)
    have := sinh_pos ha
    positivity
  simp [select,oscillatorAreaEndpointDensity,hr]

end KPZJT.Geometry.PartitionMass
