import KPZJT.Proofs.FlowLaw

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
namespace KPZJT.FK

def slope (k : ℝ) (b : Sample) : ℝ := -k * pathEnd b.1 + -k * pathEnd b.2

theorem slope_bound (k : ℝ) (b : Sample) : |slope k b| ≤ |k| * bothSize b := by
  unfold slope bothSize
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_neg, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left (b.1.norm_coe_le_norm _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (b.2.norm_coe_le_norm _) (abs_nonneg _))

theorem slope_integral (k t : ℝ) (ht : 0 ≤ t) :
    (∫ b, Real.exp (slope k b) ∂law t) = Real.exp (2*k^2*t) := by
  have hl : HasLaw pathEnd (gaussianReal 0 (2*t).toNNReal) (wienerLaw t 2) :=
    ⟨(continuous_eval_const _).aemeasurable, endpoint_wiener_law _ _⟩
  simp only [slope, Real.exp_add, law]
  rw [integral_prod_mul (fun x => Real.exp (-k*pathEnd x)) (fun x => Real.exp (-k*pathEnd x)), ← mgf, mgf_gaussianReal hl, Real.coe_toNNReal _ (by positivity),
    ← Real.exp_add]
  congr 1
  ring

theorem slope_integrable (k t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun b => Real.exp (slope k b)) (law t) :=
  .of_integral_ne_zero ((slope_integral k t ht).trans_ne (Real.exp_ne_zero _))

structure Frame (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  ℓ : E →L[ℝ] ℝ
  e : E
  d : E
  first : ℓ e = 1
  second : ℓ d = 0

namespace Frame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Frame E)

def shift (b : Sample) : E := pathEnd b.1 • F.e + pathEnd b.2 • F.d

theorem shift_proj (b : Sample) : F.ℓ (F.shift b) = pathEnd b.1 := by
  simp [shift,F.first,F.second]

@[fun_prop] theorem continuous_shift : Continuous F.shift := by unfold shift pathEnd; fun_prop

theorem shift_scale (r : ℝ) (b : Sample) : F.shift (r • b) = r • F.shift b := by
  simp [shift,pathEnd,smul_add,smul_smul]

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    [FiniteDimensional ℝ E]

def action (k t : ℝ) (b : Sample) : SpectralL2 E →L[ℂ] SpectralL2 E :=
  Real.exp (slope k b) • move F.ℓ (pathArea t (-b.1)) (F.shift b)

theorem action_norm (k t : ℝ) (b : Sample) (f : SpectralL2 E) :
    ‖F.action k t b f‖ ≤ Real.exp (slope k b) * ‖f‖ := by
  rw [action, smul_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (move_norm _ _ _ _) (Real.exp_pos _).le

theorem area_nonneg {t : ℝ} (ht : 0 ≤ t) (f : Profile) : 0 ≤ pathArea t f := by
  rw [Geometry.pathArea_eq_physical_unitArea]
  exact mul_nonneg ht (Geometry.exponentialUnitArea_pos _).le

theorem action_continuous (k : ℝ) {t : ℝ} (ht : 0 ≤ t) (f : SpectralL2 E) :
    Continuous (fun b => F.action k t b f) := by
  exact (show Continuous (fun b => Real.exp (slope k b)) by unfold slope pathEnd; fun_prop).smul
    (continuous_move_of_nonneg F.ℓ f
      ((Geometry.continuous_pathArea t).comp continuous_fst.neg)
      F.continuous_shift (fun _ => area_nonneg ht _))

theorem action_integrable (k : ℝ) {t : ℝ} (ht : 0 ≤ t) (f : SpectralL2 E) :
    Integrable (fun b => F.action k t b f) (law t) :=
  ((slope_integrable k t ht).mul_const ‖f‖).mono' (F.action_continuous k ht f).aestronglyMeasurable
    (ae_of_all _ fun b => F.action_norm k t b f)

def average (k t : ℝ) (f : SpectralL2 E) := ∫ b, F.action k t b f ∂law t

theorem avg_norm (k t : ℝ) (ht : 0 ≤ t) (f : SpectralL2 E) :
    ‖F.average k t f‖ ≤ Real.exp (2*k^2*t) * ‖f‖ := by
  rw [← slope_integral k t ht, ← integral_mul_const]
  exact norm_integral_le_of_norm_le ((slope_integrable k t ht).mul_const ‖f‖)
    (ae_of_all _ fun b => F.action_norm k t b f)

def operator (k : ℝ) (t : ℝ≥0) : SpectralL2 E →L[ℂ] SpectralL2 E :=
  LinearMap.mkContinuous ({
    toFun := F.average k t
    map_add' := fun f g => by
      simp only [average,map_add]
      exact integral_add (F.action_integrable k t.property f) (F.action_integrable k t.property g)
    map_smul' := fun c f => by simp only [average,map_smul,integral_smul,RingHom.id_apply]
  } : SpectralL2 E →ₗ[ℂ] SpectralL2 E) _ (F.avg_norm k t t.property)

theorem action_split (k : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (f : SpectralL2 E) :
    ∀ᵐ b ∂law (s+t), F.action k (s+t) b f =
      F.action k s (splitSample hs ht b).1 (F.action k t (splitSample hs ht b).2 f) := by
  filter_upwards [law_start (s+t)] with b hb
  let x := (splitSample hs ht b).1
  let y := (splitSample hs ht b).2
  have h₁ : pathEnd b.1 = pathEnd x.1 + pathEnd y.1 := split_end hs ht _ hb.1
  have h₂ : pathEnd b.2 = pathEnd x.2 + pathEnd y.2 := split_end hs ht _ hb.2
  have h₃ : F.shift b = F.shift x + F.shift y := by
    rw [shift, h₁, h₂, add_smul, add_smul, shift, shift]
    abel
  have h₄ : slope k b = slope k x + slope k y := by unfold slope; rw [h₁,h₂]; ring
  have h₅ : pathArea (s+t) (-b.1) = pathArea s (-x.1) + V F.ℓ (F.shift x) * pathArea t (-y.1) := by
    rw [V, shift_proj]
    exact split_area hs ht _ hb.1
  change _ = F.action k s x (F.action k t y f)
  have hr (M : SpectralL2 E →L[ℂ] SpectralL2 E) (r : ℝ) (v : SpectralL2 E) :
      M (r • v) = r • M v := (M.restrictScalars ℝ).map_smul r v
  simp only [action, smul_apply, hr, h₃, h₄, h₅, Real.exp_add,
    smul_smul, move_comp F.ℓ (area_nonneg hs.le _) (area_nonneg ht.le _)]
  rw [mul_comm]

theorem avg_add (k : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (f : SpectralL2 E) :
    F.average k (s+t) f = F.average k s (F.average k t f) := by
  let g := fun b : Sample × Sample => F.action k s b.1 (F.action k t b.2 f)
  have hc : Continuous g := by
    have h (b : Sample × Sample) : ContinuousAt g b := by
      let u := fun b : Sample × Sample => F.action k t b.2 f
      have hu : Continuous u := (F.action_continuous k ht.le f).comp continuous_snd
      have hc := ((F.action_continuous k hs.le (u b)).comp continuous_fst).continuousAt (x := b)
      have he : Tendsto (fun c : Sample × Sample => Real.exp (slope k c.1) * ‖u c - u b‖)
          (𝓝 b) (𝓝 0) := by
        have h' : Continuous (fun c : Sample × Sample => Real.exp (slope k c.1) * ‖u c - u b‖) :=
          by unfold slope pathEnd; fun_prop
        simpa using h'.tendsto b
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      have hl := he.add (tendsto_iff_norm_sub_tendsto_zero.mp hc)
      rw [zero_add] at hl
      apply squeeze_zero (fun _ => norm_nonneg _) _ hl
      intro c
      refine (norm_sub_le_norm_sub_add_norm_sub (g c) (F.action k s c.1 (u b)) (g b)).trans
        (add_le_add ?_ le_rfl)
      change ‖F.action k s c.1 (u c) - F.action k s c.1 (u b)‖ ≤ _
      rw [← map_sub]
      exact F.action_norm _ _ _ _
    exact continuous_iff_continuousAt.mpr h
  have hp := mp_splitSample hs ht
  have hi : Integrable g ((law s).prod (law t)) := by
    rw [← hp.integrable_comp hc.aestronglyMeasurable]
    exact (F.action_integrable k (add_pos hs ht).le f).congr (F.action_split k hs ht f)
  unfold average
  rw [integral_congr_ae (F.action_split k hs ht f)]
  change (∫ b, g (splitSample hs ht b) ∂law (s+t)) = _
  rw [← integral_map hp.measurable.aemeasurable hc.aestronglyMeasurable, hp.map_eq,
    integral_prod _ hi]
  exact integral_congr_ae (ae_of_all _ fun x =>
    (F.action k s x).integral_comp_comm (F.action_integrable k ht.le f))

end Frame
end KPZJT.FK
