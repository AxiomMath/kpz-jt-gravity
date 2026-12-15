import KPZJT.Proofs.Directional

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ProbabilityTheory
namespace KPZJT.FK

theorem endpoint_exp (c : ℝ) : mgf pathEnd (wienerLaw 1 2) c = Real.exp (c^2) := by
  have hl : HasLaw pathEnd (gaussianReal 0 (2*1 : ℝ).toNNReal) (wienerLaw 1 2) :=
    ⟨(continuous_eval_const _).aemeasurable, endpoint_wiener_law _ _⟩
  rw [mgf_gaussianReal hl, Real.coe_toNNReal _ (by norm_num)]
  congr 1
  ring

theorem endpoint_exp_mem (c : ℝ) :
    c ∈ interior (integrableExpSet pathEnd (wienerLaw 1 2)) := by
  apply mem_interior_iff_mem_nhds.mpr
  exact Eventually.of_forall fun x => Integrable.of_integral_ne_zero
    ((endpoint_exp x).trans_ne (Real.exp_ne_zero _))

theorem endpoint_dexp (c : ℝ) :
    (∫ f, pathEnd f * Real.exp (c*pathEnd f) ∂wienerLaw 1 2) = 2*c*Real.exp (c^2) := by
  have hd := hasDerivAt_mgf (endpoint_exp_mem c)
  rw [funext endpoint_exp] at hd
  exact hd.unique (by
    convert ((hasDerivAt_id' c).pow 2).exp using 1
    norm_num
    ring)

theorem endpoint_int (c : ℝ) :
    Integrable (fun f => pathEnd f * Real.exp (c*pathEnd f)) (wienerLaw 1 2) := by
  simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet (endpoint_exp_mem c) 1

theorem endpoint_sq :
    (∫ f, pathEnd f ^ 2 ∂wienerLaw 1 2) = 2 := by
  have hl : HasLaw pathEnd (gaussianReal 0 (2*1 : ℝ).toNNReal) (wienerLaw 1 2) :=
    ⟨(continuous_eval_const _).aemeasurable, endpoint_wiener_law _ _⟩
  have h := hl.variance_eq
  rw [variance_id_gaussianReal, variance_eq_integral hl.aemeasurable, hl.integral_eq,
    integral_id_gaussianReal] at h
  simpa using h

theorem exp_integral (k r : ℝ) :
    (∫ b, Real.exp (r*slope k b) ∂law 1) = Real.exp (2*k^2*r^2) := by
  have he (b : Sample) : r*slope k b = slope (r*k) b := by unfold slope; ring
  simp_rw [he]
  rw [slope_integral _ _ one_pos.le]
  congr 1
  ring

theorem law_ends_exp (k r : ℝ) :
    let c := -2*k*r*Real.exp (2*k^2*r^2)
    (Integrable (fun b => Real.exp (r*slope k b)*pathEnd b.1) (law 1) ∧
     (∫ b, Real.exp (r*slope k b)*pathEnd b.1 ∂law 1) = c) ∧
    (Integrable (fun b => Real.exp (r*slope k b)*pathEnd b.2) (law 1) ∧
     (∫ b, Real.exp (r*slope k b)*pathEnd b.2 ∂law 1) = c) := by
  let c := -k*r
  let X (f : Profile) := Real.exp (c*pathEnd f)
  let Y (f : Profile) := pathEnd f*X f
  have hx : Integrable X (wienerLaw 1 2) := interior_subset (endpoint_exp_mem c)
  have hy : Integrable Y (wienerLaw 1 2) := endpoint_int c
  have h1 : (fun b => Real.exp (r*slope k b)*pathEnd b.1) = fun b => Y b.1*X b.2 := by
    funext b
    simp only [Y, X, slope, mul_add, ← mul_assoc r, show r * -k = c by unfold c; ring, Real.exp_add]
    ring
  have h2 : (fun b => Real.exp (r*slope k b)*pathEnd b.2) = fun b => X b.1*Y b.2 := by
    funext b
    simp only [Y, X, slope, mul_add, ← mul_assoc r, show r * -k = c by unfold c; ring, Real.exp_add]
    ring
  have hX : (∫ f, X f ∂wienerLaw 1 2) = Real.exp (c^2) := endpoint_exp _
  have hY : (∫ f, Y f ∂wienerLaw 1 2) = 2*c*Real.exp (c^2) := endpoint_dexp _
  dsimp only
  rw [h1, h2, law, integral_prod_mul Y X, integral_prod_mul X Y, hX, hY]
  refine ⟨⟨hy.mul_prod hx, ?_⟩, ⟨hx.mul_prod hy, ?_⟩⟩ <;>
    rw [show 2*k^2*r^2 = c^2+c^2 by unfold c; ring, Real.exp_add] <;> unfold c <;> ring

namespace Frame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] (F : Frame E)

theorem weighted_d1 (k r : ℝ) (f : Test E) :
    Integrable (fun b => Real.exp (r*slope k b) • F.d1 f b) (law 1) ∧
    (∫ b, Real.exp (r*slope k b) • F.d1 f b ∂law 1) =
      (-2*k*r*Real.exp (2*k^2*r^2)) • ((f.D F.e).vec + (f.D F.d).vec) := by
  obtain ⟨⟨hi,he⟩,⟨hi',he'⟩⟩ := law_ends_exp k r
  simp only [d1_eq, smul_add, smul_smul]
  have hx := hi.smul_const (f.D F.e).vec
  have hy := hi'.smul_const (f.D F.d).vec
  refine ⟨hx.add hy, ?_⟩
  rw [integral_add hx hy, integral_smul_const, integral_smul_const, he, he']

theorem integral_d2 (f : Test E) :
    Integrable (F.d2 f) (law 1) ∧ (∫ b, F.d2 f b ∂law 1) =
      (2 : ℝ) • (((f.D F.e).D F.e).vec + ((f.D F.d).D F.d).vec) := by
  let P := wienerLaw 1 2
  have hi : Integrable (fun f => pathEnd f ^ 2) P := .of_integral_ne_zero
    (endpoint_sq.trans_ne (by norm_num))
  have he : Integrable pathEnd P := by simpa using endpoint_int 0
  have h0 : (∫ f, pathEnd f ∂P) = 0 := by simpa using endpoint_dexp 0
  have hm := he.mul_prod he
  have hx := (hi.comp_fst (ν := P)).smul_const ((f.D F.e).D F.e).vec
  have hy := (hi.comp_snd (μ := P)).smul_const ((f.D F.d).D F.d).vec
  have hz := hm.smul_const (((f.D F.e).D F.d).vec + ((f.D F.d).D F.e).vec)
  rw [funext (F.d2_eq f)]
  refine ⟨(hx.add hy).add hz, ?_⟩
  change (∫ b, _ ∂P.prod P) = _
  rw [integral_add (hx.fun_add hy) hz, integral_add hx hy, integral_smul_const,
    integral_smul_const, integral_smul_const, integral_prod_mul pathEnd pathEnd, h0,
    integral_fun_fst (fun f => pathEnd f ^ 2), integral_fun_snd (fun f => pathEnd f ^ 2)]
  simp [P, endpoint_sq, smul_add]

end Frame
end KPZJT.FK
