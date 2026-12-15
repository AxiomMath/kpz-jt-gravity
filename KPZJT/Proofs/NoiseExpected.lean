import KPZJT.Proofs.NoiseMean
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


variable {T L a b : ℝ} {f : Profile} {Z : SHEField} {r s : U}

theorem component_borel (hL : 0 < L) (a b : ℝ) {t : ℝ} (ht : 0 < t) (x : U) (k : ℕ) :
    Measurable (fun g : Profile => ∫ y, K L a b t x y * g y * (mode k y / Real.sqrt L)) := by
  have hc := Regular.spatial (good_K hL a b).reg ht x
  have h : Continuous (fun z : Profile × U => K L a b t x z.2 * z.1 z.2 *
      (mode k z.2 / Real.sqrt L)) :=
    ((hc.comp continuous_snd).mul continuous_eval).mul
      (((mode_cont k).comp continuous_snd).div_const _)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

namespace Equation

theorem component_past (h : Equation L a b T f Z) (hL : 0 < L) (hT : 0 < T)
    (x : U) (k : ℕ) (hs : (s:ℝ) < r) : Past T s (component L a b T Z r x k s) := by
  obtain ⟨g,hg,he⟩ := h.2.1 s
  have hc := component_borel hL a b (mul_pos hT (sub_pos.mpr hs)) x k
  apply (hc.comp hg).stronglyMeasurable.aestronglyMeasurable.congr
  filter_upwards [he] with ω hω
  simp only [Function.comp_apply,← hω]
  rfl

theorem mode_mean (h : Equation L a b T f Z) (hL : 0 < L) (hT : 0 < T)
    (hr : 0 < (r:ℝ)) (x : U) (k : ℕ) {I : RV}
    (hi : MeanSquareLimit (noiseLaw T) (modeSum L a b T Z r x k) I) :
    ∫ ω, I ω ∂noiseLaw T = 0 := by
  apply tendsto_nhds_unique (mean_mean hi)
  apply tendsto_const_nhds.congr'
  filter_upwards [hi.2.1] with n hn
  let A j := component L a b T Z r x k (grid r n j)
  have he : modeSum L a b T Z r x k n =
      ∑ j ∈ Finset.range n, A j * inc k (grid r n j) (grid r n (j+1)) := by
    funext ω
    rw [Finset.sum_apply]
    rfl
  rw [he] at hn ⊢
  exact (step_mean hT.le k r n A
    (fun j hj => h.component_past hL hT x k (grid_lt hr (Finset.mem_range.mpr hj)))
    (hn.integrable (by norm_num))).symm

theorem mem (h : Equation L a b T f Z) (r x : U) :
    MemLp (fun ω => Z ω r x) 2 (noiseLaw T) := by
  rcases r.property.1.eq_or_lt with hr|hr
  · rw [show r = 0 from Subtype.ext hr.symm]
    exact (memLp_const (f x)).ae_eq ((h.2.2.1.fun_comp (fun g => g x)).symm)
  obtain ⟨I,hi,hz⟩ := h.2.2.2 r x hr
  simpa only [Pi.add_def,sub_add_cancel] using
    hz.1.add (memLp_const (start L a b T f (r,x)))

theorem int (h : Equation L a b T f Z) (r x : U) :
    Integrable (fun ω => Z ω r x) (noiseLaw T) := (h.mem r x).integrable (by norm_num)

theorem mean (h : Equation L a b T f Z) (hL : 0 < L) (hT : 0 < T) (r x : U) :
    ∫ ω, Z ω r x ∂noiseLaw T = start L a b T f (r,x) := by
  rcases r.property.1.eq_or_lt with hr|hr
  · have h0 : (fun ω => Z ω 0 x) =ᵐ[noiseLaw T] fun _ => f x := h.2.2.1.fun_comp (fun g => g x)
    rw [show r = 0 from Subtype.ext hr.symm,integral_congr_ae h0]
    simp [start,act]
  obtain ⟨I,hi,hz⟩ := h.2.2.2 r x hr
  have he : (∫ ω, Z ω r x - start L a b T f (r,x) ∂noiseLaw T) = 0 := by
    apply tendsto_nhds_unique (mean_mean hz)
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    rw [integral_finsetSum _ fun k _ => (hi k).1.integrable (by norm_num)]
    simp only [h.mode_mean hL hT hr x _ (hi _),Finset.sum_const_zero]
  rw [integral_sub (h.int r x) (integrable_const _),integral_const,probReal_univ,one_smul] at he
  exact sub_eq_zero.mp he

end Equation
end KPZJT.Robin
