import KPZJT.Proofs.FiniteAWQuartet
import KPZJT.Proofs.FiniteAWTransition

open Set MeasureTheory
open scoped Topology BigOperators

namespace KPZJT

def AWFamily.prefix {d : ℕ} (C : AWFamily (d+2)) : AWFamily (d+1) where
  γ i := C.γ i.castSucc
  pieces i := C.pieces i.castSucc
  knots i := C.knots i.castSucc
  knot_first i := C.knot_first i.castSucc
  knot_last i := C.knot_last i.castSucc
  knot_order i := C.knot_order i.castSucc

theorem awQuartet_prefix {d : ℕ} (R : BoundaryRoots) (t : Fin (d+2) → ℂ)
    (C : AWFamily (d+2)) (i : Fin (d+1)) (p : Fin i.val → ℝ) :
    awQuartet R (t ∘ Fin.castSucc) C.prefix i p = awQuartet R t C i.castSucc p := by
  by_cases hi : i.val = 0
  · rw [awQuartet, awQuartet, dite_eq_left hi]
    rw [dite_eq_left (show i.castSucc.val = 0 from hi)]
    rfl
  · rw [awQuartet, awQuartet, dite_eq_right hi]
    rw [dite_eq_right (show i.castSucc.val ≠ 0 from hi)]
    rfl

theorem awAvoidance_prefix_subset {d : ℕ} (q : ℝ) (t : Fin (d+2) → ℂ) (i : Fin (d+1)) :
    awAvoidance q (t ∘ Fin.castSucc) i ⊆ awAvoidance q t i.castSucc := by
  by_cases hi : i.val < d
  · unfold awAvoidance
    rw [dite_eq_left hi, dite_eq_left (show i.castSucc.val < d+1 from i.isLt)]
    exact Subset.rfl
  · unfold awAvoidance
    rw [dite_eq_right hi]
    exact empty_subset _

theorem awRegularTilts_prefix {d : ℕ} {q : ℝ} {R : BoundaryRoots} {t : Fin (d+2) → ℂ}
    (ht : awRegularTilts q R t) : awRegularTilts q R (t ∘ Fin.castSucc) := by
  obtain ⟨h₀,hκ,hC,hD,hCD,hpair⟩ := ht
  refine ⟨fun i => h₀ i.castSucc,?_,hC,hD,hCD,fun i => hpair i.castSucc⟩
  intro i
  exact hκ i.castSucc

theorem AWAdmissible.prefix {d : ℕ} {q : ℝ} {R : BoundaryRoots} {t : Fin (d+2) → ℂ}
    {C : AWFamily (d+2)} (hC : AWAdmissible q R t C) : AWAdmissible q R (t ∘ Fin.castSucc) C.prefix := by
  obtain ⟨hγ,hD,⟨B,hB⟩,⟨K,hK,hK₀,htr⟩,hSlice,δ,hδ,hSep⟩ := hC
  refine ⟨fun i => hγ i.castSucc,fun i => hD i.castSucc,
    ⟨B,fun i => hB i.castSucc⟩,⟨K,hK,hK₀,fun i => htr i.castSucc⟩,?_,⟨δ,hδ,?_⟩⟩
  · intro i p hp
    rw [awQuartet_prefix]
    exact hSlice i.castSucc p hp
  · intro i p hp z hz w hw
    apply hSep i.castSucc p hp z hz w
    rw [awQuartet_prefix] at hw
    exact (union_subset_union Subset.rfl (awAvoidance_prefix_subset q t i)) hw

theorem awEarlier_snoc_castSucc {r : ℕ} (p : Fin r → ℝ) (x : ℝ) (i : Fin r) :
    awEarlier (Fin.snoc p x) i.castSucc = awEarlier p i := by
  funext j
  exact Fin.snoc_castSucc _ _ ⟨j.val,j.isLt.trans i.isLt⟩

theorem awEarlier_snoc_last {r : ℕ} (p : Fin r → ℝ) (x : ℝ) :
    awEarlier (Fin.snoc p x) (Fin.last r) = p := by
  funext j
  exact Fin.snoc_castSucc _ _ j

theorem awPoint_snoc_castSucc {d : ℕ} (C : AWFamily (d+2))
    (p : Fin (d+1) → ℝ) (x : ℝ) (i : Fin (d+1)) :
    awPoint C (Fin.snoc p x) i.castSucc = awPoint C.prefix p i := by
  simp only [awPoint, awEarlier_snoc_castSucc, Fin.snoc_castSucc, AWFamily.prefix]

theorem awPoint_snoc_last {r : ℕ} (C : AWFamily (r+1))
    (p : Fin r → ℝ) (x : ℝ) :
    awPoint C (Fin.snoc p x) (Fin.last r) = C.γ (Fin.last r) p x := by
  simp only [awPoint, awEarlier_snoc_last, Fin.snoc_last]

theorem inUnitCube_snoc {r : ℕ} (p : Fin r → ℝ) (x : ℝ) :
    inUnitCube (Fin.snoc p x) ↔ inUnitCube p ∧ x ∈ Icc (0 : ℝ) 1 := by
  constructor
  · intro h
    exact ⟨fun j => by simpa only [Fin.snoc_castSucc] using h j.castSucc,
      by simpa only [Fin.snoc_last] using h (Fin.last r)⟩
  · rintro ⟨hp,hx⟩ j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [Fin.snoc_last]; exact hx
    · rw [Fin.snoc_castSucc]; exact hp i

private theorem awCube_eq_pi_set (r : ℕ) :
    {θ : Fin r → ℝ | inUnitCube θ} = univ.pi (fun _ : Fin r => Icc (0 : ℝ) 1) := by
  simp [inUnitCube, Set.pi]

private theorem awCube_measure_eq_pi (r : ℕ) :
    (volume : Measure (Fin r → ℝ)).restrict {θ | inUnitCube θ} =
      Measure.pi (fun _ : Fin r => volume.restrict (Icc (0 : ℝ) 1)) := by
  rw [awCube_eq_pi_set, volume_pi, Measure.restrict_pi_pi]

theorem measurableSet_inUnitCube (r : ℕ) : MeasurableSet {θ : Fin r → ℝ | inUnitCube θ} := by
  rw [awCube_eq_pi_set]
  exact MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Icc)

theorem integral_awCube_last {r : ℕ} (F : (Fin (r+1) → ℝ) → ℂ)
    (hF : IntegrableOn F {θ | inUnitCube θ}) :
    (∫ θ in {θ | inUnitCube θ}, F θ) =
      ∫ p in {p | inUnitCube p}, ∫ x in Icc (0 : ℝ) 1, F (Fin.snoc p x) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r+1) => ℝ) (Fin.last r)
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  have he : MeasurePreserving e (Measure.pi (fun _ : Fin (r+1) => μ))
      (μ.prod (Measure.pi (fun _ : Fin r => μ))) :=
    measurePreserving_piFinSuccAbove (fun _ => μ) (Fin.last r)
  have hfun : ∀ u : ℝ × (Fin r → ℝ), e.symm u = Fin.snoc u.2 u.1 := by
    intro u
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
      Fin.insertNth_last']
  rw [IntegrableOn, awCube_measure_eq_pi] at hF
  rw [awCube_measure_eq_pi, awCube_measure_eq_pi, ← he.symm.integral_comp']
  have hF' := he.symm.integrable_comp_of_integrable hF
  simpa only [Function.comp_def,hfun] using integral_prod_symm _ hF'

theorem IntegrableOn.awCube_integral_last {r : ℕ} {F : (Fin (r+1) → ℝ) → ℂ}
    (hF : IntegrableOn F {θ | inUnitCube θ}) :
    IntegrableOn (fun p => ∫ x in Icc (0 : ℝ) 1, F (Fin.snoc p x)) {p | inUnitCube p} := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r+1) => ℝ) (Fin.last r)
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  have he : MeasurePreserving e (Measure.pi (fun _ : Fin (r+1) => μ))
      (μ.prod (Measure.pi (fun _ : Fin r => μ))) :=
    measurePreserving_piFinSuccAbove (fun _ => μ) (Fin.last r)
  have hfun : ∀ u : ℝ × (Fin r → ℝ), e.symm u = Fin.snoc u.2 u.1 := by
    intro u
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
      Fin.insertNth_last']
  rw [IntegrableOn, awCube_measure_eq_pi] at hF ⊢
  have hF' := he.symm.integrable_comp_of_integrable hF
  simpa only [Function.comp_apply,hfun] using hF'.integral_prod_right

end KPZJT
