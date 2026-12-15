import KPZJT.Proofs.VectorIntegral
import KPZJT.Proofs.GraphCore
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
namespace KPZJT.FK

def line : Frame ℝ := ⟨ContinuousLinearMap.id ℝ ℝ,1,0,rfl,rfl⟩

def plane : Frame Plane := ⟨ContinuousLinearMap.fst ℝ ℝ ℝ,(1,0),(0,1),rfl,rfl⟩

namespace Frame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Frame E)

def value (k t : ℝ) (f : E → ℂ) (b : Sample) (x : E) : ℂ :=
  (Real.exp (slope k b) : ℂ) *
    ((Real.exp (-Real.exp (-F.ℓ x) * pathArea t (-b.1)) : ℂ) * f (x + F.shift b))

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    [FiniteDimensional ℝ E]

theorem average_ae (k : ℝ) {t : ℝ} (ht : 0 < t) (f : SpectralL2 E) :
    F.average k t f =ᵐ[volume] (fun x => ∫ b, F.value k t f b x ∂law t) ∧
      ∀ᵐ x, Integrable (fun b => F.value k t f b x) (law t) := by
  apply integral_representative (F.action_integrable k ht.le f)
  · have hm := (Lp.stronglyMeasurable f).measurable
    have hc := (Geometry.continuous_pathArea t).measurable
    have hs := F.continuous_shift
    unfold Function.uncurry value slope pathEnd
    fun_prop
  intro b
  rw [action,smul_apply]
  filter_upwards [Lp.coeFn_smul (Real.exp (slope k b))
    (move F.ℓ (pathArea t (-b.1)) (F.shift b) f),
    move_ae F.ℓ (area_nonneg ht.le (-b.1)) (F.shift b) f] with x hx hy
  rw [hx,Pi.smul_apply,hy,Complex.real_smul,value,survival,V,neg_mul,neg_mul,mul_comm (pathArea _ _)]

end Frame

theorem conditioning {Ω Y E : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasureSpace E] [AddCommGroup E] [MeasurableAdd E] [(volume : Measure E).IsAddRightInvariant]
    {P : Measure Ω} {Q : Measure Y} {N : Measure E} [SFinite N] {t : ℝ}
    {π : Ω → Y} (hπ : MeasurePreserving π P Q) {B : E × Profile → Y}
    (hB : MeasurePreserving B (N.prod (wienerLaw t 2)) Q)
    {ρ : E → ℝ} (hρ : Measurable ρ) (hpos : ∀ z, 0 ≤ ρ z)
    (hN : N = volume.withDensity (fun z => ENNReal.ofReal (ρ z)))
    {g : Y → ℂ} (hg : Measurable g) (hi : Integrable (fun b => g (π b)) P)
    (x : E) :
    (∫ b, g (π b) ∂P) =
      ∫ y, (ρ (y-x) : ℂ) * ∫ f, g (B (y-x,f)) ∂wienerLaw t 2 := by
  have h := (hB.integrable_comp hg.aestronglyMeasurable).mpr
    ((hπ.integrable_comp hg.aestronglyMeasurable).mp hi)
  rw [mp_integral hπ hg, ← mp_integral hB hg, integral_prod (fun z => g (B z)) h,hN,
    integral_withDensity_eq_integral_toReal_smul hρ.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hpos _),Complex.real_smul]
  exact (integral_sub_right_eq_self
    (fun z => (ρ z : ℂ) * ∫ f, g (B (z,f)) ∂wienerLaw t 2) x).symm

theorem line_value (t : ℝ) (f : ℝ → ℂ) (b : Sample) (x : ℝ) :
    line.value 0 t f b x =
      (Real.exp (-Real.exp (-x) * pathArea t (-b.1)) : ℂ) * f (x + pathEnd b.1) := by
  simp [Frame.value,line,Frame.shift,slope]

theorem plane_value (k t : ℝ) (f : Plane → ℂ) (b : Sample) (x : Plane) :
    plane.value k t f b x =
      (Real.exp (-k * pathEnd b.1 + -k * pathEnd b.2) : ℂ) *
        ((Real.exp (-Real.exp (-x.1) * pathArea t (-b.1)) : ℂ) *
        f (x + (pathEnd b.1,pathEnd b.2))) := by
  have h : plane.shift b = (pathEnd b.1,pathEnd b.2) := by
    ext <;> simp [plane,Frame.shift]
  rw [Frame.value,h]
  rfl


theorem line_kernel {t : ℝ} (ht : 0 < t) (f : SpectralL2 ℝ) :
    line.average 0 t f =ᵐ[volume] fun x => ∫ y, (liouvilleKernel t x y : ℂ) * f y := by
  obtain ⟨h1,h2⟩ := line.average_ae 0 ht f
  refine h1.trans ?_
  filter_upwards [h2] with x hx
  let g := fun b : Profile =>
    (Real.exp (-Real.exp (-x) * pathArea t (-b)) : ℂ) * f (x + pathEnd b)
  have hg : Measurable g := by
    have hc := (Geometry.continuous_pathArea t).measurable
    have hm := (Lp.stronglyMeasurable f).measurable
    apply Measurable.mul
    · exact Complex.continuous_ofReal.measurable.comp
        (Real.measurable_exp.comp (measurable_const.mul (hc.comp measurable_neg)))
    exact hm.comp (measurable_const.add (continuous_eval_const _).measurable)
  have hn : normalStep t = volume.withDensity
      (fun z => ENNReal.ofReal (gaussianPDFReal 0 (2*t).toNNReal z)) :=
    gaussianReal_of_var_ne_zero 0 (Real.toNNReal_pos.mpr (show 0 < 2*t by positivity)).ne'
  have hπ : MeasurePreserving (fun b : Sample => b.1) (law t) (wienerLaw t 2) :=
    measurePreserving_fst
  simp only [line_value] at hx ⊢
  refine (conditioning hπ (mp_bridge t) (measurable_gaussianPDFReal _ _)
    (fun _ => gaussianPDFReal_nonneg ..) hn hg hx x).trans ?_
  apply integral_congr_ae
  filter_upwards with y
  have hb (b : Profile) : pathEnd (bridgeChart (y-x) b) = y-x := by simp [pathEnd,bridgeChart]
  simp only [g,hb,add_sub_cancel,gaussian_heat_eq ht,liouvilleKernel_bridge]
  rw [integral_mul_const,integral_complex_ofReal,Complex.ofReal_mul,mul_assoc]

theorem plane_kernel (k : ℝ) {t : ℝ} (ht : 0 < t) (f : SpectralL2 Plane) :
    plane.average k t f =ᵐ[volume] fun x =>
      ∫ y, tiltedJtKernel (-2*(k : ℂ)) t x y * f y := by
  obtain ⟨h1,h2⟩ := plane.average_ae k ht f
  refine h1.trans ?_
  filter_upwards [h2] with x hx
  let g := fun b : Profile × ℝ =>
    (Real.exp (-k * pathEnd b.1 + -k * b.2) : ℂ) *
      ((Real.exp (-Real.exp (-x.1) * pathArea t (-b.1)) : ℂ) *
      f (x + (pathEnd b.1,b.2)))
  have hg : Measurable g := by
    have hc := (Geometry.continuous_pathArea t).measurable
    have hm := (Lp.stronglyMeasurable f).measurable
    unfold g pathEnd
    fun_prop
  have hπ : MeasurePreserving (fun b : Sample => (b.1,pathEnd b.2)) (law t)
      ((wienerLaw t 2).prod (normalStep t)) :=
    (MeasurePreserving.id _).prod (show MeasurePreserving pathEnd (wienerLaw t 2) (normalStep t)
      from ⟨(continuous_eval_const _).measurable,endpoint_wiener_law _ _⟩)
  have hm : Measurable (planePDF t) := by unfold planePDF; fun_prop
  simp only [plane_value] at hx ⊢
  refine (conditioning hπ (mp_pair t) hm (planePDF_nonneg t)
    (planeNormal_density ht) hg hx x).trans ?_
  apply integral_congr_ae
  filter_upwards with y
  have he (b : Profile) : g (bridgeChart (y-x).1 b,(y-x).2) =
      bridgeStep t (-2*(k : ℂ)) x y b * f y := by
    have hb : pathEnd (bridgeChart (y-x).1 b) = (y-x).1 := by simp [pathEnd,bridgeChart]
    simp only [g,hb,Prod.mk.eta,add_sub_cancel,bridgeStep,Complex.ofReal_exp,← mul_assoc]
    congr 3
    simp only [jtHeight,Prod.fst_sub,Prod.snd_sub]
    push_cast
    ring
  simp_rw [he]
  rw [integral_mul_const,← mul_assoc,bridgeStep_integral ht]

end KPZJT.FK
