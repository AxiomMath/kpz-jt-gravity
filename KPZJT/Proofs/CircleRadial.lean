import KPZJT.Proofs.CirclePoisson
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Real
namespace KPZJT.Geometry.PartitionMass

theorem level_image : level '' (Ico 0 1) = Ici 1 := by
  ext s
  constructor
  · rintro ⟨r,hr,rfl⟩
    apply (le_div_iff₀ (sub_pos.mpr (square_lt ⟨r,hr⟩))).mpr
    nlinarith
  intro hs
  have hs' : 1 ≤ s := hs
  let r := Real.sqrt ((s-1)/(s+1))
  have h : 0 < s+1 := by linarith
  have hsq : r^2 = (s-1)/(s+1) := Real.sq_sqrt (div_nonneg (by linarith) h.le)
  have hlt : r^2 < 1 := by rw [hsq,div_lt_one h]; linarith
  refine ⟨r,⟨Real.sqrt_nonneg _,by nlinarith⟩,?_⟩
  rw [level,div_eq_iff (sub_pos.mpr hlt).ne',hsq]
  field_simp
  ring

theorem level_inj : InjOn level (Ico 0 1) := by
  intro x hx y hy h
  have h1 : x^2 < 1 := square_lt ⟨x,hx⟩
  have h2 : y^2 < 1 := square_lt ⟨y,hy⟩
  unfold level at h
  rw [div_eq_div_iff (by linarith) (by linarith)] at h
  exact (sq_eq_sq₀ hx.1 hy.1).mp (by nlinarith)

theorem level_deriv {r : ℝ} (hr : r ∈ Ico (0:ℝ) 1) :
    HasDerivAt level (4*r/(1-r^2)^2) r := by
  have h : r^2 < 1 := square_lt ⟨r,hr⟩
  have hd := (hasDerivAt_id' r).pow 2
  convert (hd.const_add 1).div ((hasDerivAt_const r 1).sub hd) (sub_pos.mpr h).ne' using 1
  <;> first | rfl | (simp only [Pi.sub_apply,Pi.pow_apply]; ring)

theorem radial_subst {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ r, f (level r.val) ∂radialHaar) = ∫⁻ x in Ioi (1:ℝ), f x := by
  have hm : Measurable level := by unfold level; fun_prop
  have hW : Measurable radialWeight := by unfold radialWeight; fun_prop
  have h1 : Measurable (fun r : HaarRadius => radialWeight r.val) := hW.comp measurable_subtype_coe
  have h2 : Measurable (fun r : HaarRadius => f (level r.val)) := hf.comp (hm.comp measurable_subtype_coe)
  rw [radialHaar,lintegral_withDensity_eq_lintegral_mul _ h1 h2]
  refine (lintegral_subtype_comap (μ:=volume) measurableSet_Ico
    (fun x => radialWeight x * f (level x))).trans ?_
  rw [restrict_Ioi_eq_restrict_Ici,← level_image,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ico
      (fun _ h => (level_deriv h).hasDerivWithinAt) level_inj]
  apply setLIntegral_congr_fun measurableSet_Ico
  intro x hx
  have h := hx.1
  simp only [radialWeight,abs_of_nonneg (show 0 ≤ 4*x/(1-x^2)^2 by positivity)]

theorem level_meas : Measurable (fun r : HaarRadius => level r.val) := by unfold level; fun_prop

instance radial_sigma : SigmaFinite radialHaar := by
  apply SigmaFinite.of_map radialHaar level_meas.aemeasurable
  have he : radialHaar.map (fun r => level r.val) = volume.restrict (Ioi 1) := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf level_meas]
    exact radial_subst hf
  rw [he]
  infer_instance

def radialTest (t b c : ℝ) (r : HaarRadius) :=
  ENNReal.ofReal t * ENNReal.ofReal (Real.exp (-t * (level r * b + c)))

theorem radial_eval {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (c : ℝ) :
    (∫⁻ r, radialTest t b c r ∂radialHaar) = ENNReal.ofReal (Real.exp (-t*(b+c)) / b) := by
  have hp : -t*b < 0 := by simpa using neg_neg_of_pos (mul_pos ht hb)
  have he (r : HaarRadius) : radialTest t b c r =
      ENNReal.ofReal (t*Real.exp (-t*c)) * ENNReal.ofReal (Real.exp ((-t*b)*level r)) := by
    rw [radialTest,ENNReal.ofReal_mul ht.le,mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add]
    ring_nf
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    radial_subst (f := fun x => ENNReal.ofReal (Real.exp ((-t*b)*x))) (by fun_prop),
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi hp 1)
      (ae_of_all _ fun _ => (Real.exp_pos _).le), integral_exp_mul_Ioi hp,
    ← ENNReal.ofReal_mul (by positivity),mul_add,Real.exp_add]
  congr 1
  field_simp

end KPZJT.Geometry.PartitionMass
