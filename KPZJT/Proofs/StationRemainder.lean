import KPZJT.Proofs.StationTaylor
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}

variable {f g w : Profile} {p : Point}

theorem overlap_relative (hr : 0 < R) (hf : Fence R f) (hw : Strict w) (g : Profile) :
    |overlapSpace g w / overlapSpace f w| ≤ R * ‖g‖ := by
  rw [abs_div,abs_of_pos (overlap_pos (hf.strict hr) hw),div_le_iff₀ (overlap_pos (hf.strict hr) hw),
    ← overlap_scale]
  refine abs_le.mpr ⟨?_,overlap_le hw fun x => ?_⟩
  · rw [← neg_one_mul,← overlap_scale]
    apply overlap_le hw
    intro x
    simp only [ContinuousMap.smul_apply,smul_eq_mul,neg_one_mul]
    exact le_trans (neg_le_neg (show ‖g‖ ≤ R*‖g‖*f x from
      (le_of_eq (by field_simp)).trans (mul_le_mul_of_nonneg_left (hf.lower x) (by positivity))))
      (abs_le.mp (g.norm_coe_le_norm x)).1
  exact (abs_le.mp (g.norm_coe_le_norm x)).2.trans
    ((le_of_eq (by field_simp)).trans
      (mul_le_mul_of_nonneg_left (hf.lower x) (show 0 ≤ R*‖g‖ by positivity)))

theorem rel_high (hL : 0 < L) (a b : ℝ) (hr : 1 ≤ R) :
    ∃ A : ℝ, 0 < A ∧ ∀ T (hT : 0 < T), T ≤ 1 → ∀ f, Fence R f → ∀ w, Strict w →
      Integrable (fun ω => rel hL a b hT f w ω ^ 32) (noiseLaw T) ∧
      (∫ ω, rel hL a b hT f w ω ^ 32 ∂noiseLaw T) ≤ A*T^2 := by
  obtain ⟨B,hB,hb⟩ := evolve_fence hL a b hr
  obtain ⟨A,hA,ha⟩ := sheet_bound hL a b zero_lt_one
  have hr' : 0 < R := by linarith
  have hB' : 0 < B := by linarith
  refine ⟨B^32*A*R^32,by positivity,fun T hT ht f hf w hw => ?_⟩
  let Y (ω) := sheet hL a b hT f ω - heatPath hL a b T f
  have hu (ω) : ‖rel hL a b hT f w ω ^32‖ ≤ B^32 * ‖Y ω‖^32 := by
    rw [norm_pow,Real.norm_eq_abs,← mul_pow,rel,← overlap_sub]
    apply pow_le_pow_left₀ (abs_nonneg _)
    refine (overlap_relative hB' (hb T ⟨hT,ht⟩ f hf) hw _).trans (mul_le_mul_of_nonneg_left ?_ hB'.le)
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro x
    have he := (Y ω).norm_coe_le_norm (1,x)
    simp only [Y,ContinuousMap.sub_apply,heatPath,ContinuousMap.coe_mk,start_one hL] at he
    exact he
  obtain ⟨hi,hh⟩ := ha T hT ht f
  have hk := hi.const_mul (B^32)
  refine ⟨hk.mono' (((rel_mean hL a b hT f w).1.aestronglyMeasurable.pow 32))
    (ae_of_all _ hu),?_⟩
  refine (le_abs_self _).trans ((norm_integral_le_of_norm_le hk (ae_of_all _ hu)).trans ?_)
  rw [integral_const_mul,show B^32*A*R^32*T^2 = B^32*(A*R^32*T^2) by ring]
  exact mul_le_mul_of_nonneg_left (hh.trans (by gcongr;exact hf.norm)) (by positivity)

def changeLog (hL : 0 < L) (a b T : ℝ) (p : Point) (w : Profile) (ω : Ω) :=
  ratio (advance hL a b T p ω) w - ratio (warms hL a b T p) w

def noiseRate (hL : 0 < L) (a b : ℝ) (p : Point) (w : Profile) (T : ℝ) :=
  T⁻¹ * ∫ ω, changeLog hL a b T p w ω ∂noiseLaw T

theorem log_rel (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (hf : Strict f) (hw : Strict w)
    (ω : Ω) (hω : Strict (process hL a b hT f ω 1)) :
    Real.log (1 + rel hL a b hT f w ω) =
    Real.log (overlapSpace (process hL a b hT f ω 1) w) -
      Real.log (overlapSpace (evolve hL a b T f) w) := by
  have h := (overlap_pos (evolve_strict hL a b T hf) hw).ne'
  rw [rel,sub_div,div_self h,add_sub_cancel,Real.log_div (overlap_pos hω hw).ne' h]

theorem valid_warms (hL : 0 < L) (a b T : ℝ) (hp : valid C p) :
    valid C (warms hL a b T p) := by
  have h {f g : Profile} (h : ∀ x, f x ≤ C*g x) (x : U) :
      evolve hL a b T f x ≤ C*evolve hL a b T g x := by
    have hh := evolve_mono hL a b T (f := f) (g := C • g) h x
    rw [map_smul] at hh
    exact hh
  exact ⟨hp.1.warms hL a b T,fun x => ⟨h (fun y => (hp.2 y).1) x,h (fun y => (hp.2 y).2) x⟩⟩

theorem change_ae (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (hc : 1 ≤ C)
    (hp : valid C p) (hw : Strict w) :
    ∀ᵐ ω ∂noiseLaw T, changeLog hL a b T p w ω =
      Real.log (1+rel hL a b hT p.1 w ω)-Real.log (1+rel hL a b hT p.2 w ω) ∧
      |changeLog hL a b T p w ω| ≤ Real.log C + Real.log C := by
  filter_upwards [orbit_sound hL a b hT hc hp] with ω hω
  have hv : valid C (advance hL a b T p ω) := hω 1
  refine ⟨?_,(abs_sub ..).trans (add_le_add (ratio_bound hc hv hw)
    (ratio_bound hc (valid_warms hL a b T hp) hw))⟩
  simp only [advance,atPos,orbit,dite_eq_left hT] at hv
  rw [log_rel hL a b hT hp.1.1 hw ω hv.1.1,log_rel hL a b hT hp.1.2 hw ω hv.1.2]
  simp only [changeLog,advance,atPos,orbit,warms,ratio,dite_eq_left hT]
  ring

end Station
end KPZJT.Robin
