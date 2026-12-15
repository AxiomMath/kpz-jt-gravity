import KPZJT.Proofs.NoiseMild
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


variable {T L a b : ℝ} {f : Profile} {Z : SHEField} {r s t : U} {X Y : RV}

theorem lp_one_le (h : MemLp X 2 (noiseLaw T)) :
    ∫ ω, ‖X ω‖ ∂noiseLaw T ≤ Real.sqrt (∫ ω, X ω ^2 ∂noiseLaw T) := by
  rw [← lpNorm_one_eq_integral_norm h.aestronglyMeasurable,← lp_sq h.aestronglyMeasurable,
    Real.sqrt_sq lpNorm_nonneg,← toReal_eLpNorm,← toReal_eLpNorm]
  exact ENNReal.toReal_mono h.ne (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

theorem mean_l1 {F : ℕ → RV} (h : MeanSquareLimit (noiseLaw T) F X) :
    Tendsto (fun n => ∫ ω, ‖F n ω-X ω‖ ∂noiseLaw T) atTop (𝓝 0) := by
  have ht := h.2.2.sqrt
  rw [Real.sqrt_zero] at ht
  exact squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _)
    (h.2.1.mono fun n hn => lp_one_le (hn.sub h.1)) ht

theorem mean_mean {F : ℕ → RV} (h : MeanSquareLimit (noiseLaw T) F X) :
    Tendsto (fun n => ∫ ω, F n ω ∂noiseLaw T) atTop (𝓝 (∫ ω, X ω ∂noiseLaw T)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (mean_l1 h)
  filter_upwards [h.2.1] with n hn
  rw [← integral_sub (hn.integrable (by norm_num)) (h.1.integrable (by norm_num))]
  exact norm_integral_le_integral_norm _

def Past (T : ℝ) (s : U) (X : RV) := AEStronglyMeasurable[noisePast s] X (noiseLaw T)

theorem Past.mono (h : Past T s X) (hst : s ≤ t) : Past T t X :=
  AEStronglyMeasurable.mono (past_mono hst) h

theorem Past.add (h : Past T s X) (h' : Past T s Y) : Past T s (X+Y) :=
  AEStronglyMeasurable.add h h'

theorem Past.mul_inc (h : Past T s X) (k : ℕ) (hst : s ≤ t) :
    Past T t (X * inc k s t) :=
  AEStronglyMeasurable.mul (h.mono hst)
    (past_inc k hst le_rfl).stronglyMeasurable.aestronglyMeasurable

theorem prev (hT : 0 ≤ T) (hx : Past T s X) (hy : Past T s Y) (k : ℕ) (hst : s ≤ t)
    (hi : Integrable (X + Y * inc k s t) (noiseLaw T)) :
    Integrable X (noiseLaw T) ∧
    (∫ ω, (X + Y * inc k s t) ω ∂noiseLaw T) = ∫ ω, X ω ∂noiseLaw T := by
  have hp := AEStronglyMeasurable.prodMk hx hy
  have hind := (past_indep T hp.stronglyMeasurable_mk.measurable k le_rfl hst).congr
    hp.ae_eq_mk.symm (EventuallyEq.rfl (f := inc k s t))
  have hs := symm_law (AEStronglyMeasurable.mono (past_full _) hx).aemeasurable
    (AEStronglyMeasurable.mono (past_full _) hy).aemeasurable (inc_law hT k hst) hind 1
  rw [one_smul] at hs
  have hj := hs.integrable_snd hi
  have he : X = fun ω => (2:ℝ)⁻¹ * ((X+Y*inc k s t) ω + (X-Y*inc k s t) ω) := by
    funext ω
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  refine ⟨by rw [he];exact (hi.add hj).const_mul (2:ℝ)⁻¹,?_⟩
  symm
  calc
    _ = ∫ ω, (2:ℝ)⁻¹ * ((X+Y*inc k s t) ω + (X-Y*inc k s t) ω) ∂noiseLaw T :=
      congrArg (fun g : RV => ∫ ω, g ω ∂noiseLaw T) he
    _ = _ := by rw [integral_const_mul,integral_add hi hj,← hs.integral_eq];ring

theorem step_mean (hT : 0 ≤ T) (k : ℕ) (r : U) (n : ℕ) (A : ℕ → RV)
    (hA : ∀ j < n, Past T (grid r n j) (A j))
    (hi : Integrable (∑ j ∈ Finset.range n, A j * inc k (grid r n j) (grid r n (j+1)))
      (noiseLaw T)) :
    ∫ ω, (∑ j ∈ Finset.range n, A j * inc k (grid r n j) (grid r n (j+1))) ω ∂noiseLaw T = 0 := by
  let g j := A j * inc k (grid r n j) (grid r n (j+1))
  have aux (m : ℕ) (hm : m ≤ n) :
      Past T (grid r n m) (∑ j ∈ Finset.range m, g j) ∧
      (Integrable (∑ j ∈ Finset.range m, g j) (noiseLaw T) →
        ∫ ω, (∑ j ∈ Finset.range m, g j) ω ∂noiseLaw T = 0) := by
    induction m with
    | zero =>
      simp only [Finset.range_zero,Finset.sum_empty]
      exact ⟨aestronglyMeasurable_const,fun _ => integral_zero _ _⟩
    | succ m ih =>
      obtain ⟨hp,he⟩ := ih (by omega)
      have ha := hA m hm
      rw [Finset.sum_range_succ]
      refine ⟨(hp.mono (grid_next ..)).add (ha.mul_inc k (grid_next ..)),fun hi => ?_⟩
      obtain ⟨hj,hh⟩ := prev hT hp ha k (grid_next ..) hi
      exact hh.trans (he hj)
  exact (aux n le_rfl).2 hi

end KPZJT.Robin
