import KPZJT.Proofs.SpectralBromwichBounds
import KPZJT.Proofs.SpectralBarnesPoleGeometry

noncomputable section

open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace KPZJT

theorem isClosed_of_finite_in_vertical_strip {S : Set ℂ}
    (hS : ∀ R, (S ∩ realStrip R).Finite) : IsClosed S := by
  apply isOpen_compl_iff.mp
  rw [Metric.isOpen_iff]
  intro z hz
  let R := |z.re|+1
  obtain ⟨ε,hε,hε'⟩ := Metric.isOpen_iff.mp (hS R).isClosed.isOpen_compl z (fun hz' => hz hz'.1)
  refine ⟨min ε 1, lt_min hε zero_lt_one, fun w hw hW => ?_⟩
  apply hε' (Metric.ball_subset_ball (min_le_left ε 1) hw)
  refine ⟨hW,?_⟩
  have H := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right ε (1 : ℝ)) hw)
  have HI : |w.re-z.re| ≤ dist w z := by
    rw [dist_eq_norm, ← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  have hh := ((abs_sub_abs_le_abs_sub w.re z.re).trans HI).trans_lt H
  change |w.re| ≤ |z.re|+1
  linarith

theorem integrable_bromwich_of_poles {f : ℂ → ℂ} {S : Set ℂ} (hS : IsClosed S)
    (hf : DifferentiableOn ℂ f Sᶜ) (hDecay : HasGaussianStripDecay f)
    {γ : ℝ → ℂ} {l r : Set ℂ} (hγ : IsBromwichSeparator γ l r) (h : S ⊆ l ∪ r) :
    Integrable (fun t => deriv γ t • f (γ t)) := by
  have hMaps (t : ℝ) : γ t ∈ Sᶜ := by
    intro ht
    exact (show γ t ∈ (range γ)ᶜ from hγ.components.1 ▸ h ht) (mem_range_self _)
  refine hDecay.integrable_bromwich hγ (continuous_iff_continuousAt.mpr fun t => ?_)
  exact (hf.differentiableAt (hS.isOpen_compl.mem_nhds (hMaps t))).continuousAt.comp hγ.continuous.continuousAt

theorem bromwich_compare_on_strings {f : ℂ → ℂ} {L R : Set ℂ}
    (hFin : ∀ B, ((L ∪ R) ∩ realStrip B).Finite) (hIm : imStripBounded (L ∪ R))
    (hf : DifferentiableOn ℂ f (L ∪ R)ᶜ) (hDecay : HasGaussianStripDecay f)
    {γ γ' : ℝ → ℂ} {l r l' r' : Set ℂ}
    (hγ : IsBromwichSeparator γ l r) (hγ' : IsBromwichSeparator γ' l' r')
    (hl : L ⊆ l) (hr : R ⊆ r) (hl' : L ⊆ l') (hr' : R ⊆ r') :
    (∫ t, deriv γ t • f (γ t)) = ∫ t, deriv γ' t • f (γ' t) := by
  have hClosed := isClosed_of_finite_in_vertical_strip hFin
  have hCont {p : ℝ → ℂ} {a b : Set ℂ} (hp : IsBromwichSeparator p a b) (hS : L ∪ R ⊆ a ∪ b) :
      Continuous (f ∘ p) := by
    have hMaps (t : ℝ) : p t ∈ (L ∪ R)ᶜ := by
      intro ht
      exact (show p t ∈ (range p)ᶜ from hp.components.1 ▸ hS ht) (mem_range_self _)
    exact continuous_iff_continuousAt.mpr fun t =>
      (hf.differentiableAt (hClosed.isOpen_compl.mem_nhds (hMaps t))).continuousAt.comp hp.continuous.continuousAt
  obtain ⟨B₀,_,h₀⟩ := isBromwichSeparator_coordinate_bounds hγ
  obtain ⟨B₁,_,h₁⟩ := isBromwichSeparator_coordinate_bounds hγ'
  obtain ⟨A,_,hA⟩ := hIm
  exact bromwichIntegral_eq hClosed hf hγ hγ'
    (hDecay.integrable_bromwich hγ (hCont hγ (Set.union_subset_union hl hr)))
    (hDecay.integrable_bromwich hγ' (hCont hγ' (Set.union_subset_union hl' hr')))
    (B := max B₀ B₁) (fun t => (h₀ t).1.trans (le_max_left _ _)) (fun t => (h₁ t).1.trans (le_max_right _ _))
    hA hFin (fun z hz => hz.elim (fun h => Or.inl ⟨hl h,hl' h⟩) (fun h => Or.inr ⟨hr h,hr' h⟩))
    hDecay.bromwich_decay

structure BromwichStrings where
  leftHeads : Finset ℂ
  rightHeads : Finset ℂ

namespace BromwichStrings

def left (S : BromwichStrings) : Set ℂ := ⋃ a ∈ S.leftHeads, leftBarnesString a
def right (S : BromwichStrings) : Set ℂ := ⋃ a ∈ S.rightHeads, rightBarnesString a

theorem finite_in_strip (S : BromwichStrings) (B : ℝ) :
    ((S.left ∪ S.right) ∩ realStrip B).Finite := by
  apply finite_union_in_strip
  · unfold left
    simp_rw [iUnion_inter]
    exact S.leftHeads.finite_toSet.biUnion fun a _ => leftString_finite_in_strip a B
  · unfold right
    simp_rw [iUnion_inter]
    exact S.rightHeads.finite_toSet.biUnion fun a _ => rightString_finite_in_strip a B

theorem imBounded (S : BromwichStrings) : imStripBounded (S.left ∪ S.right) := by
  let A := ∑ h ∈ S.leftHeads ∪ S.rightHeads, |h.im|
  refine ⟨A,Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  rintro z (hz|hz)
  · obtain ⟨a,ha,⟨n,rfl⟩⟩ := mem_iUnion₂.mp hz
    have hb := Finset.single_le_sum (fun k _ => abs_nonneg k.im) (Finset.mem_union_left S.rightHeads ha)
    have hf : (a-2*(n : ℂ)).im = a.im := by simp [Complex.sub_im,Complex.mul_im]
    simpa only [hf] using hb
  · obtain ⟨a,ha,⟨n,rfl⟩⟩ := mem_iUnion₂.mp hz
    have hb := Finset.single_le_sum (fun k _ => abs_nonneg k.im) (Finset.mem_union_right S.leftHeads ha)
    have hf : (a+2*(n : ℂ)).im = a.im := by simp [Complex.add_im,Complex.mul_im]
    simpa only [hf] using hb

theorem exists_separator (S : BromwichStrings) (hD : Disjoint S.left S.right) :
    ∃ (γ : ℝ → ℂ) (l r : Set ℂ), IsBromwichSeparator γ l r ∧
      ContDiff ℝ 1 γ ∧ S.left ⊆ l ∧ S.right ⊆ r ∧
      ∃ η > (0 : ℝ), ∀ w ∈ S.left ∪ S.right, ∀ t, η ≤ dist w (γ t) := by
  let B := (∑ a ∈ S.leftHeads ∪ S.rightHeads, |a.re|)+1
  have hB : 0 < B := by dsimp [B]; positivity
  have hL (z : ℂ) (hz : z ∈ S.left) : z.re < B := by
    obtain ⟨a,ha,⟨n,rfl⟩⟩ := mem_iUnion₂.mp hz
    have hb := Finset.single_le_sum (fun k _ => abs_nonneg k.re) (Finset.mem_union_left S.rightHeads ha)
    rw [show (a-2*(n : ℂ)).re = a.re-2*(n : ℝ) by norm_num [Complex.sub_re,Complex.mul_re]]
    dsimp [B]
    linarith [le_abs_self a.re,Nat.cast_nonneg (α := ℝ) n]
  have hR (z : ℂ) (hz : z ∈ S.right) : -B < z.re := by
    obtain ⟨a,ha,⟨n,rfl⟩⟩ := mem_iUnion₂.mp hz
    have hb := Finset.single_le_sum (fun k _ => abs_nonneg k.re) (Finset.mem_union_right S.leftHeads ha)
    rw [show (a+2*(n : ℂ)).re = a.re+2*(n : ℝ) by norm_num [Complex.add_re,Complex.mul_re]]
    dsimp [B]
    linarith [neg_le_abs a.re,Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨k,f,hf,hγ,hl,hr,_⟩ := exists_barnesShearedGraph_of_finite_strip S.left S.right ∅ B hB hL hR hD
    (by rw [union_empty]; exact S.finite_in_strip B)
  refine ⟨_,_,_,hγ,barnesShearedGraph_contDiff k hf,hl,hr,?_⟩
  refine fixed_separator_clearance hγ S.finite_in_strip S.imBounded (Set.disjoint_left.mpr ?_)
  intro z hz ht
  have hz' : z ∈ (range (barnesShearedGraph k f))ᶜ :=
    hγ.components.1 ▸ Set.union_subset_union hl hr hz
  exact hz' ht

end BromwichStrings

end KPZJT
