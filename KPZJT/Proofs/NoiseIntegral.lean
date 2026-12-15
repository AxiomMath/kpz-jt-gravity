import KPZJT.Proofs.NoiseLift

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace
namespace KPZJT.Robin

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {μ : Measure X} [SigmaFinite μ] [SFinite P]

theorem integrable_representative {G : Ω → Lp ℝ 2 μ} {g : Ω → X → ℝ}
    (hG : Integrable G P) (hg : Measurable (Function.uncurry g))
    (he : ∀ b, G b =ᵐ[μ] g b) {s : Set X} (hs : MeasurableSet s) (hμ : μ s ≠ ∞) :
    Integrable (Function.uncurry g) (P.prod (μ.restrict s)) := by
  apply (integrable_prod_iff hg.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun b => (integrableOn_Lp_of_measure_ne_top (G b)
    fact_one_le_two_ennreal.elim hμ).congr_fun_ae (ae_restrict_of_ae (he b)),?_⟩
  let I := indicatorConstLp 2 hs hμ (1 : ℝ)
  apply (hG.norm.const_mul ‖I‖).mono'
    hg.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  filter_upwards with b
  let u := (Lp.memLp (G b)).norm.toLp _
  have hu : ‖u‖ = ‖G b‖ := by
    rw [Lp.norm_toLp,eLpNorm_norm _ (Lp.aestronglyMeasurable _),Lp.norm_def]
  have hx : u =ᵐ[μ] fun x => ‖g b x‖ :=
    ((Lp.memLp (G b)).norm.coeFn_toLp).trans ((he b).fun_comp norm)
  simp only [Function.uncurry_apply_pair]
  rw [← hu,← integral_congr_ae (ae_restrict_of_ae (s := s) hx),← L2.inner_indicatorConstLp_one hs hμ]
  exact norm_inner_le_norm _ _

theorem integral_representative {G : Ω → Lp ℝ 2 μ} {g : Ω → X → ℝ}
    (hG : Integrable G P) (hg : Measurable (Function.uncurry g))
    (he : ∀ b, G b =ᵐ[μ] g b) :
    (∫ b, G b ∂P) =ᵐ[μ] (fun x => ∫ b, g b x ∂P) ∧
      ∀ᵐ x ∂μ, Integrable (fun b => g b x) P := by
  have h := fun s hs hμ => integrable_representative hG hg he (s := s) hs hμ
  constructor
  · refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun s _ hμ => integrableOn_Lp_of_measure_ne_top _ fact_one_le_two_ennreal.elim hμ.ne)
      (fun s hs hμ => (h s hs hμ.ne).integral_prod_right) ?_
    intro s hs hμ
    rw [← L2.inner_indicatorConstLp_one hs hμ.ne,← integral_inner hG,
      ← integral_integral_swap (h s hs hμ.ne)]
    exact integral_congr_ae (ae_of_all _ fun b => (L2.inner_indicatorConstLp_one hs hμ.ne _).trans
      (integral_congr_ae (ae_restrict_of_ae (he b))))
  · have hh : ∀ n : ℕ, ∀ᵐ x ∂μ, x ∈ spanningSets μ n → Integrable (fun b => g b x) P :=
      fun n => (ae_restrict_iff' (measurableSet_spanningSets μ n)).mp
        (h _ (measurableSet_spanningSets μ n) (measure_spanningSets_lt_top μ n).ne).prod_left_ae
    filter_upwards [ae_all_iff.mpr hh] with x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp (show x ∈ ⋃ n, spanningSets μ n by simp)
    exact hx n hn

end KPZJT.Robin

