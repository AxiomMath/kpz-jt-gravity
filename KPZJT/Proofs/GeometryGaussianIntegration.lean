import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace KPZJT.Geometry

-- The density calculation is the one-dimensional Gaussian integration-by-parts
-- proof in CslibFrontier.Foundations.Probability.Gaussian.Stein, by Vincent Liew.
private theorem integrable_gaussianReal_iff_pdf {v : ℝ≥0} {f : ℝ → ℝ} (hv : v ≠ 0) :
    Integrable f (gaussianReal 0 v) ↔ Integrable (fun x => gaussianPDFReal 0 v x * f x) := by
  rw [gaussianReal_of_var_ne_zero _ hv, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul]

private theorem hasDerivAt_gaussianRealDensity {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 v) (-(x / v) * gaussianPDFReal 0 v x) x := by
  rw [gaussianPDFReal_def]
  refine (((((hasDerivAt_id x).sub_const (0 : ℝ)).pow 2).neg.div_const (2 * (v : ℝ))).exp.const_mul
    (√(2 * Real.pi * v))⁻¹).congr_deriv ?_
  simp only [id, Pi.neg_apply, Pi.pow_apply, sub_zero]
  field_simp [NNReal.coe_ne_zero.mpr hv]
  ring

private theorem gaussianReal_integral_mul {v : ℝ≥0} (hv : v ≠ 0) {f df : ℝ → ℝ}
    (h : ∀ x, HasDerivAt f (df x) x) (hf : Integrable f (gaussianReal 0 v))
    (hxf : Integrable (fun x => x*f x) (gaussianReal 0 v)) (hd : Integrable df (gaussianReal 0 v)) :
    (∫ x, x*f x ∂gaussianReal 0 v) = (v : ℝ) * ∫ x, df x ∂gaussianReal 0 v := by
  have h1 := ((integrable_gaussianReal_iff_pdf hv).mp hxf).const_mul (-(v : ℝ)⁻¹)
  have h2 := (integrable_gaussianReal_iff_pdf hv).mp hd
  have e (x : ℝ) : -(x / v) * gaussianPDFReal 0 v x * f x + gaussianPDFReal 0 v x * df x =
      -(v : ℝ)⁻¹ * (gaussianPDFReal 0 v x * (x*f x)) + gaussianPDFReal 0 v x * df x := by ring
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable
    (fun x => (hasDerivAt_gaussianRealDensity hv x).mul (h x))
    ((h1.add h2).congr (ae_of_all _ fun x => (e x).symm))
    ((integrable_gaussianReal_iff_pdf hv).mp hf)
  rw [integral_congr_ae (ae_of_all _ e),integral_add h1 h2,integral_const_mul,neg_mul,
    neg_add_eq_zero] at h0
  rw [integral_gaussianReal_eq_integral_smul hv,integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  rw [← h0,mul_inv_cancel_left₀ (NNReal.coe_ne_zero.mpr hv)]

/-- Integration by parts in one coordinate of a product of centered Gaussian measures. -/
theorem gaussianPi_integral_mul_eval {n : ℕ} {v : ℝ≥0} (hv : v ≠ 0) (i : Fin (n+1))
    {f df : (Fin (n+1) → ℝ) → ℝ}
    (h : ∀ (y : Fin n → ℝ) (x : ℝ),
      HasDerivAt (fun z => f (i.insertNth z y)) (df (i.insertNth x y)) x)
    (hf : Integrable f (Measure.pi fun _ => gaussianReal 0 v))
    (hxf : Integrable (fun x => x i*f x) (Measure.pi fun _ => gaussianReal 0 v))
    (hd : Integrable df (Measure.pi fun _ => gaussianReal 0 v)) :
    (∫ x, x i*f x ∂(Measure.pi fun _ => gaussianReal 0 v)) =
      (v : ℝ) * ∫ x, df x ∂(Measure.pi fun _ => gaussianReal 0 v) := by
  let ν := gaussianReal 0 v
  let P₀ := Measure.pi fun _ : Fin n => ν
  let E := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm
  have hE : MeasurePreserving E (ν.prod P₀) (Measure.pi fun _ => gaussianReal 0 v) :=
    (measurePreserving_piFinSuccAbove (fun _ => ν) i).symm _
  have hF : Integrable (fun p : ℝ × (Fin n → ℝ) => f (i.insertNth p.1 p.2)) (ν.prod P₀) :=
    hE.integrable_comp_of_integrable hf
  have hXF : Integrable (fun p : ℝ × (Fin n → ℝ) => p.1*f (i.insertNth p.1 p.2)) (ν.prod P₀) := by
    have h' := hE.integrable_comp_of_integrable hxf
    change Integrable (fun p : ℝ × (Fin n → ℝ) =>
      Fin.insertNth (α := fun _ => ℝ) i p.1 p.2 i*f (i.insertNth p.1 p.2)) _ at h'
    simpa only [Fin.insertNth_apply_same] using h'
  have hDF : Integrable (fun p : ℝ × (Fin n → ℝ) => df (i.insertNth p.1 p.2)) (ν.prod P₀) :=
    hE.integrable_comp_of_integrable hd
  have hFI := (integrable_prod_iff' hF.aestronglyMeasurable).mp hF |>.1
  have hXFI := (integrable_prod_iff' hXF.aestronglyMeasurable).mp hXF |>.1
  have hDFI := (integrable_prod_iff' hDF.aestronglyMeasurable).mp hDF |>.1
  rw [← hE.integral_comp' (fun x => x i*f x), ← hE.integral_comp' df]
  change (∫ p, Fin.insertNth (α := fun _ => ℝ) i p.1 p.2 i*f (i.insertNth p.1 p.2) ∂ν.prod P₀) =
    (v : ℝ) * ∫ p, df (i.insertNth p.1 p.2) ∂ν.prod P₀
  simp only [Fin.insertNth_apply_same]
  rw [integral_prod_symm _ hXF, integral_prod_symm _ hDF, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hFI,hXFI,hDFI] with y hy hyx hyd
  exact gaussianReal_integral_mul hv (h y) hy hyx hyd

private theorem hasDerivAt_insertNthReal {n : ℕ} (i : Fin (n+1)) (y : Fin n → ℝ) (x : ℝ) :
    HasDerivAt (fun z : ℝ => (i.insertNth z y : Fin (n+1) → ℝ)) (Pi.single i 1) x := by
  have hEq : (fun z : ℝ => (i.insertNth z y : Fin (n+1) → ℝ)) =
      fun z => i.insertNth x y + (z-x) • Pi.single i 1 := by
    funext z
    apply funext
    refine i.forall_iff_succAbove.mpr ⟨?_,fun j => ?_⟩
    · simp [Fin.insertNth_apply_same,Pi.single_eq_same]
    · simp [Fin.insertNth_apply_succAbove,Pi.single_eq_of_ne (Fin.succAbove_ne _ _)]
  rw [hEq]
  simpa only [id_eq,one_smul] using
    (((hasDerivAt_id x).sub_const x).smul_const (Pi.single i (1 : ℝ))).const_add
      (i.insertNth x y : Fin (n+1) → ℝ)

/-- Integration by parts for a differentiable vector field on a finite product of identical
centered Gaussian measures. -/
theorem gaussianPi_integral_directional {n : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    {f : (Fin (n+1) → ℝ) → ℝ} {V : (Fin (n+1) → ℝ) → Fin (n+1) → ℝ}
    (hf : Differentiable ℝ f) (hV : ∀ i, Differentiable ℝ (fun x => V x i))
    (hFi : ∀ i, Integrable (fun x => f x*V x i) (Measure.pi fun _ => gaussianReal 0 v))
    (hXi : ∀ i, Integrable (fun x => x i*(f x*V x i)) (Measure.pi fun _ => gaussianReal 0 v))
    (hDi : ∀ i, Integrable (fun x => fderiv ℝ f x (Pi.single i 1)*V x i)
      (Measure.pi fun _ => gaussianReal 0 v))
    (hTi : ∀ i, Integrable (fun x => f x*fderiv ℝ (fun y => V y i) x (Pi.single i 1))
      (Measure.pi fun _ => gaussianReal 0 v)) :
    (∫ x, fderiv ℝ f x (V x) ∂(Measure.pi fun _ => gaussianReal 0 v)) =
      ∫ x, f x * (((∑ i, x i*V x i)/(v : ℝ)) -
        ∑ i, fderiv ℝ (fun y => V y i) x (Pi.single i 1)) ∂(Measure.pi fun _ => gaussianReal 0 v) := by
  let P := Measure.pi fun _ : Fin (n+1) => gaussianReal 0 v
  let D (i : Fin (n+1)) (x : Fin (n+1) → ℝ) := fderiv ℝ f x (Pi.single i 1)*V x i
  let T (i : Fin (n+1)) (x : Fin (n+1) → ℝ) := f x*fderiv ℝ (fun y => V y i) x (Pi.single i 1)
  let X (i : Fin (n+1)) (x : Fin (n+1) → ℝ) := x i*(f x*V x i)
  have hParts (i : Fin (n+1)) : (∫ x, D i x ∂P) =
      ((∫ x, X i x ∂P)/(v : ℝ)) - (∫ x, T i x ∂P) := by
    have hDiff (y : Fin n → ℝ) (x : ℝ) :
        HasDerivAt (fun z => f (i.insertNth z y)*V (i.insertNth z y) i)
          (D i (i.insertNth x y)+T i (i.insertNth x y)) x := by
      have h₁ := (hf (i.insertNth x y)).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_insertNthReal i y x)
      have h₂ := ((hV i) (i.insertNth x y)).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_insertNthReal i y x)
      exact h₁.mul h₂
    have hEq := gaussianPi_integral_mul_eval hv i hDiff (hFi i) (hXi i) ((hDi i).add (hTi i))
    change (∫ x, X i x ∂P) = (v : ℝ)*∫ x, D i x+T i x ∂P at hEq
    rw [integral_add (hDi i) (hTi i)] at hEq
    have hV₀ := NNReal.coe_ne_zero.mpr hv
    rw [hEq,mul_div_cancel_left₀ _ hV₀,add_sub_cancel_right]
  have hLeft (x : Fin (n+1) → ℝ) : fderiv ℝ f x (V x) = ∑ i, D i x := by
    have h : V x = ∑ i, V x i • Pi.single i (1 : ℝ) := by
      ext i
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · simp only [Pi.single_eq_same,mul_one]
      · intro j _ hj
        simp only [Pi.single_eq_of_ne hj.symm,mul_zero]
      · simp
    conv_lhs => rw [h]
    simp only [map_sum,map_smul,smul_eq_mul,D,mul_comm]
  have hRight (x : Fin (n+1) → ℝ) :
      f x*(((∑ i, x i*V x i)/(v : ℝ)) - ∑ i, fderiv ℝ (fun y => V y i) x (Pi.single i 1)) =
        ∑ i, (X i x/(v : ℝ)-T i x) := by
    simp only [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, X,T,mul_sub]
    congr 1
    rw [← mul_div_assoc,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [hLeft,hRight]
  have hFin (i : Fin (n+1)) : Integrable (fun x => X i x/(v : ℝ)-T i x) P :=
    ((hXi i).div_const (v : ℝ)).sub (hTi i)
  rw [integral_finsetSum _ (fun i _ => hDi i),integral_finsetSum _ (fun i _ => hFin i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_sub ((hXi i).div_const _) (hTi i),integral_div]
  exact hParts i

end KPZJT.Geometry
