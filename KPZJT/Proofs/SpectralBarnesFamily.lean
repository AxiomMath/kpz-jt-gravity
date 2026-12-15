module

public import KPZJT.Proofs.SpectralBarnesGrowth
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.Pi

public section

open Set MeasureTheory Filter
open scoped Topology BigOperators

namespace KPZJT

private theorem measurable_first_open_set {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (U : ℕ → Set X) (hU : ∀ n, IsOpen (U n)) :
    ∃ select : X → ℕ, Measurable select ∧
      ∀ x ∈ ⋃ n, U n, x ∈ U (select x) := by
  classical
  let select := fun x : X => if h : ∃ n : ℕ, x ∈ U n then Nat.find h else 0
  have hfiber (n : ℕ) : {x | select x = n} =
      (U n \ ⋃ j : Fin n, U j) ∪ (if n = 0 then (⋃ j, U j)ᶜ else ∅) := by
    ext x
    by_cases h : ∃ j : ℕ, x ∈ U j
    · have hm : ¬∀ j, x ∉ U j := fun H => let ⟨j,hj⟩ := h; H j hj
      have hf : Nat.find h = n ↔ x ∈ U n ∧ ∀ j < n, x ∉ U j := Nat.find_eq_iff _
      have hr : (∀ j : Fin n, x ∉ U j) ↔ ∀ j < n, x ∉ U j :=
        ⟨fun H j hj => H ⟨j,hj⟩, fun H j => H j j.isLt⟩
      rw [mem_ofPred_eq, show select x = Nat.find h by simp [select, h], hf]
      by_cases hn : n = 0 <;> simp [hn, hm, and_comm, hr]
    · have hm : ∀ j, x ∉ U j := fun j hj => h ⟨j,hj⟩
      have hn : x ∉ U n := fun hx => h ⟨n,hx⟩
      rw [mem_ofPred_eq, show select x = 0 by simp [select, h]]
      by_cases h0 : n = 0 <;> simp [h0, hm, hn, eq_comm]
  refine ⟨select, measurable_to_countable' (fun n => ?_), fun x hx => ?_⟩
  · change MeasurableSet {x | select x = n}
    rw [hfiber]
    apply MeasurableSet.union
    · exact (hU n).measurableSet.diff ((isOpen_iUnion fun j : Fin n => hU j).measurableSet)
    · split_ifs
      · exact (isOpen_iUnion hU).measurableSet.compl
      · exact MeasurableSet.empty
  · have h := mem_iUnion.mp hx
    rw [show select x = Nat.find h by simp [select, h]]
    exact Nat.find_spec h

/-- Choose a parametrized contour and its derivative measurably when each fixed contour
works throughout an open set of prefixes. -/
theorem exists_measurable_barnes_slices {ι : Type*} [Nonempty ι]
    {S : Set ℂ} (U : ι → Set ℂ) (hU : ∀ i, IsOpen (U i)) (hS : S ⊆ ⋃ i, U i)
    (γ : ι → ℝ → ℂ) (hγ : ∀ i, ContDiff ℝ 1 (γ i)) :
    ∃ g g' : ℂ × ℝ → ℂ, Measurable g ∧ Measurable g' ∧
      ∀ z ∈ S, ∃ i, z ∈ U i ∧ (∀ t, g (z,t) = γ i t) ∧ (∀ t, g' (z,t) = deriv (γ i) t) := by
  obtain ⟨index,hindex⟩ := (HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover U hU hS
  obtain ⟨select,hselect,hsel⟩ := measurable_first_open_set (U ∘ index) (fun n => hU (index n))
  let g := fun z : ℂ × ℝ => γ (index (select z.1)) z.2
  let g' := fun z : ℂ × ℝ => deriv (γ (index (select z.1))) z.2
  have hm : Measurable (fun z : ℂ × ℝ => (select z.1,z.2)) :=
    (hselect.comp measurable_fst).prodMk measurable_snd
  have hmg : Measurable (fun p : ℕ × ℝ => γ (index p.1) p.2) :=
    measurable_from_prod_countable_right fun i => (hγ (index i)).continuous.measurable
  have hmg' : Measurable (fun p : ℕ × ℝ => deriv (γ (index p.1)) p.2) :=
    measurable_from_prod_countable_right fun i => by
      change Measurable (deriv (γ (index i)))
      exact measurable_deriv _
  exact ⟨g,g',hmg.comp hm,hmg'.comp hm,fun z hz =>
    ⟨index (select z), hsel z (hindex hz), fun _ => rfl, fun _ => rfl⟩⟩

theorem BarnesContourFamily.measurable_point {d : ℕ} (C : BarnesContourFamily d) (i : Fin d) :
    Measurable (fun s : Fin d → ℝ => C.point s i) := by
  have heq : (fun s : Fin d → ℝ => C.point s i) =
      (fun s => C.gamma i (fun j => C.point s j.1,s i)) :=
    funext fun s => by rw [BarnesContourFamily.point]
  rw [heq]
  apply (C.measurable_gamma i).comp
  exact (measurable_pi_iff.mpr fun (j : {j : Fin d // j < i}) =>
    BarnesContourFamily.measurable_point C j.1).prodMk
    (measurable_pi_apply i)
termination_by i.val
decreasing_by exact j.2

private theorem measurable_complexGamma : Measurable Complex.Gamma := by
  have hc : ContinuousOn Complex.Gamma nonpositiveIntegersᶜ := by
    intro z hz
    exact (Complex.continuousAt_Gamma z fun n hn => hz ⟨n,hn.symm⟩).continuousWithinAt
  exact hc.measurable_of_countable_compl (by
    rw [compl_compl]
    exact countable_range _)

theorem barnesPullback_measurable {d : ℕ} (tau : Fin (d+1) → ℝ) (q : BarnesParams (d+1))
    (C : BarnesContourFamily (d+1)) : Measurable (barnesPullback tau q C) := by
  have hW := C.measurable_point
  have hg := measurable_complexGamma
  have hR : Measurable reciprocalGamma := hg.inv
  have hDeriv (i : Fin (d+1)) :
      Measurable (fun s : Fin (d+1) → ℝ => C.derivative i (fun j => C.point s j.1, s i)) :=
    (C.measurable_derivative i).comp ((measurable_pi_iff.mpr
      fun (j : {j : Fin (d+1) // j < i}) => hW j.1).prodMk
      (measurable_pi_apply i))
  unfold barnesPullback barnesIntegrand barnesTransitionArg
  fun_prop

theorem barnesPullback_norm_le_of_bounds {d : ℕ}
    (tau : Fin (d+1) → ℝ) (htau : ∀ i, 0 < tau i) (q : BarnesParams (d+1))
    (C : BarnesContourFamily (d+1)) {B G : ℝ}
    (hCoord : ∀ s i, |(C.point s i).re| ≤ B ∧ |(C.point s i).im-s i| ≤ B)
    (hFactors : ∀ s, ‖(∏ a : Bool,
      Complex.Gamma (q.1 + (q.2.2 0 + barnesSign a * C.point s 0) / 2) *
      Complex.Gamma (q.2.1 - (q.2.2 (Fin.last d) + barnesSign a * C.point s (Fin.last d)) / 2)) *
      (∏ i : Fin d, ∏ a : Bool, ∏ b : Bool, Complex.Gamma (barnesTransitionArg q (C.point s) i a b)) *
      (∏ i, C.derivative i (fun j => C.point s j.1, s i))‖ ≤ G) :
    ∀ s, ‖barnesPullback tau q C s‖ ≤
      (∏ i, barnesGaussianEnvelope B (tau i/4) (q.2.2 i) (s i)) * G := by
  intro s
  let g := fun i : Fin (d+1) => Complex.exp (((tau i/4 : ℝ) : ℂ) *
      ((q.2.2 i)^2+(C.point s i)^2)) * reciprocalGamma (C.point s i) * reciprocalGamma (-(C.point s i))
  have hgauss : (Complex.exp ((∑ i, (tau i : ℂ)*((q.2.2 i)^2+(C.point s i)^2))/4) *
      (∏ i, reciprocalGamma (C.point s i)*reciprocalGamma (-(C.point s i)))) = ∏ i, g i := by
    simp only [g, mul_assoc, Finset.prod_mul_distrib, ← Complex.exp_sum]
    rw [Finset.sum_div]
    congr 3
    funext i
    push_cast
    ring
  unfold barnesPullback barnesIntegrand
  rw [hgauss, mul_assoc (∏ i, g i), mul_assoc (∏ i, g i), norm_mul, norm_prod]
  apply mul_le_mul _ (hFactors s) (norm_nonneg _) (Finset.prod_nonneg fun i _ => ?_)
  · exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
      barnesGaussianEnvelope_bound (div_pos (htau i) (by norm_num)) _ _ (hCoord s i)
  · exact barnesGaussianEnvelope_nonneg _ _ _ _

/-- Uniform bounds for the ordinary Gamma factors and the Jacobian leave a product of
integrable one-dimensional Gaussian envelopes. -/
theorem barnesPullback_integrable_of_bounds {d : ℕ}
    (tau : Fin (d+1) → ℝ) (htau : ∀ i, 0 < tau i) (q : BarnesParams (d+1))
    (C : BarnesContourFamily (d+1)) {B G : ℝ} (_hG : 0 ≤ G)
    (hCoord : ∀ s i, |(C.point s i).re| ≤ B ∧ |(C.point s i).im-s i| ≤ B)
    (hFactors : ∀ s, ‖(∏ a : Bool,
      Complex.Gamma (q.1 + (q.2.2 0 + barnesSign a * C.point s 0) / 2) *
      Complex.Gamma (q.2.1 - (q.2.2 (Fin.last d) + barnesSign a * C.point s (Fin.last d)) / 2)) *
      (∏ i : Fin d, ∏ a : Bool, ∏ b : Bool, Complex.Gamma (barnesTransitionArg q (C.point s) i a b)) *
      (∏ i, C.derivative i (fun j => C.point s j.1, s i))‖ ≤ G) :
    Integrable (barnesPullback tau q C) volume := by
  let E := fun i : Fin (d+1) => barnesGaussianEnvelope B (tau i/4) (q.2.2 i)
  have hE (i : Fin (d+1)) : Integrable (E i) := integrable_barnesGaussianEnvelope B
    (div_pos (htau _) (by norm_num)) _
  have hprod : Integrable (fun s : Fin (d+1) → ℝ => ∏ i, E i (s i)) volume :=
    Integrable.fintype_prod hE
  exact (hprod.mul_const G).mono' (barnesPullback_measurable tau q C).aestronglyMeasurable
    (ae_of_all _ (barnesPullback_norm_le_of_bounds tau htau q C hCoord hFactors))

end KPZJT
