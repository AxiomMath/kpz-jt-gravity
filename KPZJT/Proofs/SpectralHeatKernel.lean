module

public import KPZJT.Proofs.SpectralBesselProduct
public import KPZJT.Proofs.SpectralHartmanWatson

public section

open Set MeasureTheory

namespace KPZJT

/-- The Hartman–Watson and Kontorovich–Lebedev kernels give the same integral
after the logarithmic change of the area variable. -/
theorem hartmanWatson_macdonald_kernel {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    let H := fun v : ℝ => Real.exp (-Real.exp v/2-(x^2+y^2)*Real.exp (-v)/2) *
      Geometry.hartmanWatson (x*y*Real.exp (-v)) t
    let K := fun p : ℝ => Real.exp (-(t/2)*p^2)*Real.sinh (Real.pi*p)*p *
      besselImag (p/2) x*besselImag (p/2) y
    Integrable H ∧ IntegrableOn K (Ioi 0) ∧
      (∫ v, H v) = (2/Real.pi^2)*∫ p in Ioi (0 : ℝ), K p := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let A := fun v : ℝ => Real.exp (-Real.exp v/2-(x^2+y^2)*Real.exp (-v)/2)
  let r := fun v : ℝ => x*y*Real.exp (-v)
  let W := fun p : ℝ => Real.exp (-(t/2)*p^2)*Real.sinh (Real.pi*p)*p
  let H := fun v : ℝ => A v*Geometry.hartmanWatson (r v) t
  let K := fun p : ℝ => W p*besselImag (p/2) x*besselImag (p/2) y
  let F := fun (p v : ℝ) => W p*(A v*besselImag (p/2) (r v))
  have hr (v : ℝ) : 0 < r v := by dsimp only [r]; positivity
  have hW : Integrable W μ := (Geometry.integrable_hartmanFourierWeight ht).integrableOn
  have hA : Integrable (fun v => A v*besselImag 0 (r v)) := (besselImag_product_log hx hy 0).1
  have hF : Integrable (Function.uncurry F) (μ.prod volume) := by
    refine (hW.mul_prod hA).mono ?_ (ae_of_all _ fun w => ?_)
    · have hm : Measurable (fun w : ℝ × ℝ => besselImag (w.1/2) (r w.2)) :=
        measurable_besselImag.comp ((by fun_prop : Measurable (fun w : ℝ × ℝ => w.1/2)).prodMk
          (by fun_prop))
      have hWm : Continuous (fun w : ℝ × ℝ => W w.1) := by unfold W; fun_prop
      have hAm : Continuous (fun w : ℝ × ℝ => A w.2) := by unfold A; fun_prop
      exact (hWm.measurable.mul (hAm.measurable.mul hm)).aestronglyMeasurable
    · change ‖W w.1*(A w.2*besselImag (w.1/2) (r w.2))‖ ≤ ‖W w.1*(A w.2*besselImag 0 (r w.2))‖
      simp only [norm_mul]
      have h := (abs_besselImag_le_zero (w.1/2) (r w.2) (hr w.2)).trans (le_abs_self _)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (norm_nonneg _)) (norm_nonneg _)
  have hFK (p : ℝ) : (∫ v, F p v) = 2*K p := by
    unfold F K
    rw [integral_const_mul,(besselImag_product_log hx hy (p/2)).2]
    ring
  have hFH (v : ℝ) : (∫ p, F p v ∂μ) = Real.pi^2*H v := by
    have h := (Geometry.hartmanWatson_spectral (hr v) ht).2
    change Geometry.hartmanWatson (r v) t = (∫ p, W p*besselImag (p/2) (r v) ∂μ)/Real.pi^2 at h
    rw [show (fun p => F p v) = (fun p => A v*(W p*besselImag (p/2) (r v))) by
      funext p; dsimp only [F]; ring,integral_const_mul]
    have hπ : Real.pi^2 ≠ 0 := by positivity
    rw [show (∫ p, W p*besselImag (p/2) (r v) ∂μ) = Real.pi^2*Geometry.hartmanWatson (r v) t by
      rw [h, mul_div_cancel₀ _ hπ]]
    unfold H
    ring
  have h2K : Integrable (fun p => 2*K p) μ := hF.integral_prod_left.congr (ae_of_all _ hFK)
  have hPH : Integrable (fun v => Real.pi^2*H v) := hF.swap.integral_prod_left.congr (ae_of_all _ hFH)
  have hπ : Real.pi^2 ≠ 0 := by positivity
  refine ⟨?_,?_,?_⟩
  · change Integrable H
    refine (hPH.const_mul (Real.pi^2)⁻¹).congr (ae_of_all _ fun v => ?_)
    change (Real.pi^2)⁻¹*(Real.pi^2*H v) = H v
    rw [← mul_assoc, inv_mul_cancel₀ hπ, one_mul]
  · change Integrable K μ
    simpa only [← mul_assoc,inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),one_mul]
      using h2K.const_mul (2 : ℝ)⁻¹
  · have h := integral_integral_swap hF
    simp_rw [hFK,hFH] at h
    rw [integral_const_mul,integral_const_mul] at h
    change (∫ v, H v) = (2/Real.pi^2)*(∫ p, K p ∂μ)
    field_simp
    linarith

end KPZJT
