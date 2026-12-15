import KPZJT.Defs.SpectralBarnes
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import Mathlib.Topology.Connected.LocallyPathConnected

open Set

namespace KPZJT

theorem IsBromwichSeparator.isPiecewiseC1On {γ : ℝ → ℂ} {l r : Set ℂ}
    (hγ : IsBromwichSeparator γ l r) {a b : ℝ} (hab : a < b) :
    TauCeti.IsPiecewiseC1On γ a b := by
  classical
  obtain ⟨cut,hcut⟩ := hγ.piecewiseC1 a b hab
  let K := cut.filter (· ∈ Ioo a b)
  let S := (insert a (insert b cut)).filter (· ∈ Icc a b)
  apply TauCeti.IsPiecewiseC1On.of_breakpoints hγ.continuous.continuousOn K
  · exact fun t ht => by simpa only [min_eq_left hab.le,max_eq_right hab.le] using (Finset.mem_filter.mp ht).2
  intro c d hcd hdis
  rcases lt_trichotomy c d with h | he | h
  · rw [uIcc_of_le hab.le] at hcd
    obtain ⟨hac,hdb⟩ := (Icc_subset_Icc_iff h.le).mp hcd
    let X := S.filter (· ≤ c)
    let Y := S.filter (d ≤ ·)
    have hX : X.Nonempty := ⟨a,Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_insert_self ..,⟨le_rfl,hab.le⟩⟩,hac⟩⟩
    have hY : Y.Nonempty := ⟨b,Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..),⟨hab.le,le_rfl⟩⟩,hdb⟩⟩
    let x := X.max' hX
    let y := Y.min' hY
    have hx : x ∈ X := X.max'_mem hX
    have hy : y ∈ Y := Y.min'_mem hY
    obtain ⟨hxS,hxc⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyS,hdy⟩ := Finset.mem_filter.mp hy
    obtain ⟨hxcut,hxI⟩ := Finset.mem_filter.mp hxS
    obtain ⟨hycut,hyI⟩ := Finset.mem_filter.mp hyS
    have hxy : x < y := hxc.trans_lt (h.trans_le hdy)
    have hAvoid : Disjoint (Ioo x y) (↑cut : Set ℝ) := by
      refine Set.disjoint_left.mpr fun t ht htcut => ?_
      have htS : t ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem htcut),
          ⟨hxI.1.trans ht.1.le,ht.2.le.trans hyI.2⟩⟩
      by_cases htc : t ≤ c
      · exact not_lt_of_ge (X.le_max' _ (Finset.mem_filter.mpr ⟨htS,htc⟩)) ht.1
      by_cases hdt : d ≤ t
      · exact not_lt_of_ge (Y.min'_le _ (Finset.mem_filter.mpr ⟨htS,hdt⟩)) ht.2
      exact Set.disjoint_left.mp hdis (Finset.mem_filter.mpr
        ⟨htcut,⟨hxI.1.trans_lt ht.1,ht.2.trans_le hyI.2⟩⟩) ⟨lt_of_not_ge htc,lt_of_not_ge hdt⟩
    exact (hcut x y (by simpa using hxcut) (by simpa using hycut) hxI.1 hxy hyI.2 hAvoid).mono
      (Icc_subset_Icc hxc hdy)
  · subst d
    rw [Icc_self]
    exact fun t ht => (Set.mem_singleton_iff.mp ht) ▸ contDiffWithinAt_singleton
  · rw [Icc_eq_empty_of_lt h]
    exact contDiffOn_empty

theorem IsBromwichSeparator.isClosed_range {γ : ℝ → ℂ} {l r : Set ℂ}
    (hγ : IsBromwichSeparator γ l r) : IsClosed (range γ) := by
  obtain ⟨T,hT,x,y,hx,hy⟩ := hγ.verticalTails
  let N := {z : ℂ | z.re = x ∧ z.im ≤ -T}
  let P := {z : ℂ | z.re = y ∧ T ≤ z.im}
  have hN : IsClosed N := (isClosed_eq Complex.continuous_re continuous_const).inter
    (isClosed_le Complex.continuous_im continuous_const)
  have hP : IsClosed P := (isClosed_eq Complex.continuous_re continuous_const).inter
    (isClosed_le continuous_const Complex.continuous_im)
  have hRange : range γ = γ '' Icc (-T) T ∪ N ∪ P := by
    ext z
    constructor
    · rintro ⟨s,rfl⟩
      by_cases hs : s ≤ -T
      · exact Or.inl (Or.inr (by simp [N,hx _ hs,Complex.mul_re,Complex.mul_im,hs]))
      by_cases hs' : T ≤ s
      · exact Or.inr (by simp [P,hy _ hs',Complex.mul_re,Complex.mul_im,hs'])
      exact Or.inl (Or.inl ⟨s,⟨le_of_not_ge hs,le_of_not_ge hs'⟩,rfl⟩)
    · rintro ((⟨s,_,rfl⟩ | h) | h)
      · exact mem_range_self s
      · refine ⟨z.im,?_⟩
        rw [hx _ h.2]
        exact Complex.ext (by simp [h.1,Complex.mul_re]) (by simp [Complex.mul_im])
      · refine ⟨z.im,?_⟩
        rw [hy _ h.2]
        exact Complex.ext (by simp [h.1,Complex.mul_re]) (by simp [Complex.mul_im])
  rw [hRange]
  exact (((isCompact_Icc.image hγ.continuous).isClosed).union hN).union hP

theorem IsBromwichSeparator.isPathConnected_left {γ : ℝ → ℂ} {l r : Set ℂ}
    (hγ : IsBromwichSeparator γ l r) : IsPathConnected l := by
  obtain ⟨z,hz,hl⟩ := hγ.components.2.2.1
  have hz' : z ∈ (range γ)ᶜ := hγ.components.1 ▸ (Or.inl hz : z ∈ l ∪ r)
  rw [hl]
  exact hγ.isClosed_range.isOpen_compl.connectedComponentIn.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr hz')

theorem IsBromwichSeparator.isPathConnected_right {γ : ℝ → ℂ} {l r : Set ℂ}
    (hγ : IsBromwichSeparator γ l r) : IsPathConnected r := by
  obtain ⟨z,hz,hr⟩ := hγ.components.2.2.2
  have hz' : z ∈ (range γ)ᶜ := hγ.components.1 ▸ (Or.inr hz : z ∈ l ∪ r)
  rw [hr]
  exact hγ.isClosed_range.isOpen_compl.connectedComponentIn.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr hz')

end KPZJT
