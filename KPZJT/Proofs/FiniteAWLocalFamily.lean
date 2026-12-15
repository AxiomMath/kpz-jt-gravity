import KPZJT.Proofs.FiniteAWSlice
import KPZJT.Proofs.FiniteAWFinitePoles
import KPZJT.Proofs.FiniteAWQuartet

open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace KPZJT

theorem exists_aw_quartet_loop {d : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {t : Fin (d+1) → ℂ} (ht : ∀ i, t i ≠ 0) (i : Fin (d+1))
    (a : Fin 4 → ℂ) (hreg : ∀ j k, a j * a k ∉ qCollision q) :
    ∃ L : AWSmoothLoop, L.separates (insert 0 (awInteriorStrings q a))
      (awExteriorStrings q a) (awAvoidance q t i) := by
  let I := insert 0 (awInteriorStrings q a)
  let E := awExteriorStrings q a
  let V := awAvoidance q t i
  have h₀ : 0 ∈ I := mem_insert _ _
  have hIE : Disjoint I E := awInteriorStrings_disjoint_exterior hq hq₁ a hreg
  have hcount : (I ∪ E ∪ V).Countable :=
    (((countable_awInteriorStrings q a).insert 0).union (countable_awExteriorStrings q a)).union
      (countable_awAvoidance hq ht i)
  have hbound : ∃ A : ℝ, ∀ z ∈ I, ‖z‖ ≤ A := by
    obtain ⟨A,hA⟩ := (isCompact_awInteriorStrings_with_zero hq hq₁ a).isBounded.subset_closedBall 0
    exact ⟨A,fun z hz => by simpa only [Metric.mem_closedBall, dist_zero_right] using hA hz⟩
  have hsep : ∃ ε > 0, ∀ z ∈ E, ε ≤ ‖z‖ := by
    have hE := isClosed_awExteriorStrings hq hq₁ a
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hE.isOpen_compl 0 (Set.disjoint_left.mp hIE h₀)
    exact ⟨ε,hε,fun z hz => not_lt.mp (fun hh => hball (by simpa using hh) hz)⟩
  refine exists_aw_smooth_loop I E V h₀ hIE hcount hbound hsep ?_
  intro r M hr
  refine (((finite_awInteriorStrings_above_norm hq hq₁ a hr).union
    (finite_awExteriorStrings_below_norm hq hq₁ a M)).union
    (finite_awAvoidance_annulus hq hq₁ ht i hr M)).subset ?_
  rintro z ⟨((hz | hz) | hz),hzr,hzM⟩
  · exact Or.inl (Or.inl ⟨hz,hzr⟩)
  · exact Or.inl (Or.inr ⟨hz,hzM⟩)
  · exact Or.inr ⟨hz,hzr,hzM⟩

theorem AWSmoothLoop.separation_distance {d : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {t : Fin (d+1) → ℂ} (ht : ∀ i, t i ≠ 0) (i : Fin (d+1))
    (a : Fin 4 → ℂ) (L : AWSmoothLoop)
    (hL : L.separates (insert 0 (awInteriorStrings q a)) (awExteriorStrings q a) (awAvoidance q t i)) :
    ∃ δ > 0, ∀ z ∈ L.trace, ∀ w ∈ insert 0 (awInteriorStrings q a) ∪
      awExteriorStrings q a ∪ awAvoidance q t i, δ ≤ dist z w := by
  let F := insert 0 (awInteriorStrings q a) ∪ awExteriorStrings q a ∪ insert 0 (awAvoidance q t i)
  have hF : IsClosed F := ((isCompact_awInteriorStrings_with_zero hq hq₁ a).isClosed.union
    (isClosed_awExteriorStrings hq hq₁ a)).union (isClosed_awAvoidance_with_zero hq hq₁ ht i)
  have hLF : Disjoint L.trace F := by
    have hL' := Set.disjoint_left.mp hL.1
    apply Set.disjoint_left.mpr
    intro z hz hzF
    apply hL' hz
    rcases hzF with hzF | hzV
    · exact Or.inl hzF
    · rcases mem_insert_iff.mp hzV with he | hv
      · exact Or.inl (Or.inl (Or.inl he))
      · exact Or.inr hv
  obtain ⟨δ,hδ,h⟩ := Metric.exists_pos_forall_lt_edist L.isCompact_trace hF hLF
  have hδreal : 0 < (δ : ℝ) := hδ
  refine ⟨δ,hδreal,fun z hz w hw => ?_⟩
  have hwF : w ∈ F := by
    rcases hw with (hi | he) | hv
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr he)
    · exact Or.inr (Or.inr hv)
  exact (ENNReal.toReal_mono (edist_ne_top _ _) (h z hz w hwF).le).trans (by rw [edist_dist]; simp)

def awFamilyOfLoops {r : ℕ} (L : (i : Fin r) → (Fin i.val → ℝ) → AWSmoothLoop) : AWFamily r where
  γ i p := (L i p).param
  pieces _ := 1
  knots _ := ![0,1]
  knot_first _ := rfl
  knot_last _ := rfl
  knot_order _ := by
    rw [Fin.strictMono_iff_lt_succ]
    intro j
    fin_cases j
    exact zero_lt_one

theorem awDerivative_familyOfLoops {r : ℕ} (L : (i : Fin r) → (Fin i.val → ℝ) → AWSmoothLoop)
    (i : Fin r) (p : Fin i.val → ℝ) (θ : ℝ) :
    awDerivative (awFamilyOfLoops L) i p θ =
      if θ ∈ Ioo (0 : ℝ) 1 then deriv (L i p).param θ else 0 := by
  classical
  change (∑ j : Fin 1, _) = _
  rw [Fin.sum_univ_one]
  change (if θ ∈ Ioo (0 : ℝ) 1 then derivWithin (L i p).param (Icc 0 1) θ else 0) = _
  split_ifs with h
  · exact derivWithin_of_mem_nhds (Icc_mem_nhds h.1 h.2)
  · rfl

theorem exists_aw_admissible_one_block {q : ℝ} {R : BoundaryRoots} {t : Fin 1 → ℂ}
    (hR : physicalRoots q R) (ha : awRegularRoots q R) (ht : awRegularTilts q R t) :
    ∃ C : AWFamily 1, AWAdmissible (d := 0) q R t C := by
  let a : Fin 4 → ℂ := ![R.A*t 0,R.B*t 0,R.C/t 0,R.D/t 0]
  obtain ⟨L,hL⟩ := exists_aw_quartet_loop hR.1 hR.2.1 ht.1 0 a (awFirstQuartet_regular hR ha ht)
  let C : AWFamily 1 := awFamilyOfLoops (fun _ _ => L)
  have hquartet (i : Fin 1) (p : Fin i.val → ℝ) : awQuartet R t C i p = a := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  obtain ⟨δ,hδ,hdist⟩ := L.separation_distance hR.1 hR.2.1 ht.1 0 a hL
  have hderiv : Continuous (deriv L.param) := L.smooth.continuous_deriv le_rfl
  obtain ⟨B,hB⟩ := (isCompact_Icc.image hderiv).isBounded.subset_closedBall (0 : ℂ)
  have hB' (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) : ‖deriv L.param θ‖ ≤ B := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hB (mem_image_of_mem _ hθ)
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB' 0 (left_mem_Icc.mpr zero_le_one))
  have hzero : 0 ∉ L.trace := fun h => (Set.disjoint_left.mp hL.1) h (Or.inl (Or.inl (mem_insert _ _)))
  have hpc : TauCeti.IsPiecewiseC1On L.param 0 1 := .of_contDiffOn L.smooth.contDiffOn
  have hw (i : Fin 1) (p : Fin i.val → ℝ) (z : ℂ) (hz : z ∉ L.trace) :
      awWinding C i p z = TauCeti.Contour.windingNumber L.param 0 1 z :=
    awWinding_eq_tauCeti_of_piecewise C i p hpc hz
  refine ⟨C,?_,?_,⟨B,?_⟩,⟨L.trace,L.isCompact_trace,hzero,fun _ _ _ => Subset.rfl⟩,?_,⟨δ,hδ,?_⟩⟩
  · intro i
    exact L.smooth.continuous.measurable.comp (measurable_snd.comp measurable_subtype_coe)
  · intro i
    simp only [C, awDerivative_familyOfLoops]
    exact (hderiv.measurable.piecewise measurableSet_Ioo measurable_const).comp
      (measurable_snd.comp measurable_subtype_coe)
  · intro i p hp
    calc
      _ ≤ ∫ _ in Icc (0 : ℝ) 1, B := by
        apply integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (integrable_const _)
        refine ae_of_all _ (fun θ => ?_)
        change ‖awDerivative C i p θ‖ ≤ B
        rw [show awDerivative C i p θ =
          if θ ∈ Ioo (0 : ℝ) 1 then deriv L.param θ else 0 from awDerivative_familyOfLoops _ _ _ _]
        split_ifs with h
        · exact hB' θ (Ioo_subset_Icc_self h)
        · simpa using hB₀
      _ = B := by simp
  · intro i p hp
    have hNot (z : ℂ) (hz : z ∈ insert 0 (awInteriorStrings q a) ∪
        awExteriorStrings q a ∪ awAvoidance q t 0) : z ∉ L.trace :=
      fun hz' => (Set.disjoint_left.mp hL.1) hz' hz
    refine ⟨L.smooth.continuous.continuousOn,L.closed,L.simple,fun _ => L.smooth.contDiffOn,
      fun z hz => (hw i p z hz).symm ▸ L.positive z hz, (hw i p 0 hzero).trans (hL.2.1 0 (mem_insert _ _)),
      ?_,?_⟩
    · intro z hz
      rw [hquartet] at hz
      exact (hw i p z (hNot z (Or.inl (Or.inl (Or.inr hz))))).trans (hL.2.1 z (Or.inr hz))
    · intro z hz
      rw [hquartet] at hz
      exact (hw i p z (hNot z (Or.inl (Or.inr hz)))).trans (hL.2.2 z hz)
  · intro i p hp z hz w hw
    have hi : i = 0 := Fin.ext (by have h := i.isLt; omega)
    rw [hquartet, hi] at hw
    rcases hw with (h | h) | h
    · exact hdist z hz w (Or.inl (Or.inl (Or.inr h)))
    · exact hdist z hz w (Or.inl (Or.inr h))
    · exact hdist z hz w (Or.inr h)

end KPZJT
