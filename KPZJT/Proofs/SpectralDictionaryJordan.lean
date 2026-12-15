import KPZJT.Proofs.SpectralDictionaryLift
import KPZJT.Proofs.SpectralDictionaryLimit
import KPZJT.Proofs.SpectralDictionaryRatio
import KPZJT.Proofs.FiniteAWContour
import KPZJT.Claims.SpectralContour
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.JordanCurve.Interval
import TauCeti.Analysis.Contour.Winding.LocallyConstant
import TauCeti.Analysis.Contour.Winding.UnboundedComponent

open Set Filter
open scoped Topology

namespace KPZJT

private theorem liftedJordanSides_of_mem_filledHull {eps : ℝ} (he : 0 < eps)
    {trace : Set ℂ} (hJ : TauCeti.IsJordanCurve trace)
    (h0 : (0 : ℂ) ∈ TauCeti.filledHull trace \ trace) :
    LiftedJordanSides eps trace (TauCeti.filledHull trace \ trace)
      (trace ∪ (TauCeti.filledHull trace \ trace))ᶜ := by
  obtain ⟨e, he0, heT, heL, _⟩ := hJ.exists_homeomorph_image_sphere_of_mem h0
  simpa only [heT, heL] using liftedJordanSides_of_homeomorph he e he0

theorem jordanSides_of_pos {eps : ℝ} (he : 0 < eps) : JordanSides eps := by
  intro γ hC hc hI trace inside h0 hB
  have hJ : TauCeti.IsJordanCurve trace := TauCeti.isJordanCurve_image_Icc zero_lt_one hC hc hI
  have hf : (0 : ℂ) ∈ TauCeti.filledHull trace \ trace :=
    ⟨TauCeti.mem_filledHull_iff.mpr hB, h0⟩
  simpa only [hJ.filledHull_sdiff_eq_connectedComponentIn hf] using
    liftedJordanSides_of_mem_filledHull he hJ hf

private theorem awWinding_filledHull_sides {d : ℕ} {q : ℝ} {R : BoundaryRoots}
    {t : Fin (d+1) → ℂ} {C : AWFamily (d+1)} (h : AWAdmissible q R t C)
    (i : Fin (d+1)) (p : Fin i.val → ℝ) (hp : inUnitCube p) :
    let trace := awTrace C i p
    let inside := TauCeti.filledHull trace \ trace
    TauCeti.IsJordanCurve trace ∧ (0 : ℂ) ∈ inside ∧
      inside = {z | z ∉ trace ∧ awWinding C i p z = 1} ∧
      (trace ∪ inside)ᶜ = {z | z ∉ trace ∧ awWinding C i p z = 0} := by
  intro trace inside
  obtain ⟨hC, hEnd, hI, _, _, hW, _⟩ := h.2.2.2.2.1 i p hp
  obtain ⟨K, _, h0K, hTK⟩ := h.2.2.2.1
  have h0 : (0 : ℂ) ∉ trace := fun hz => h0K (hTK i p hp hz)
  have hJ : TauCeti.IsJordanCurve trace := TauCeti.isJordanCurve_image_Icc zero_lt_one hC hEnd hI
  have hγ := h.isPiecewiseC1On i p hp
  have hOutside (z : ℂ) (hz : z ∉ trace) (hF : z ∉ TauCeti.filledHull trace) :
      awWinding C i p z = 0 := by
    rw [h.winding_eq_tauCeti i p hp hz]
    apply hγ.windingNumber_eq_zero_of_unbounded_component hEnd
    simpa only [uIcc_of_le zero_le_one, ← TauCeti.mem_filledHull_iff, trace, awTrace] using hF
  have hF0 : (0 : ℂ) ∈ TauCeti.filledHull trace := by
    by_contra hh
    exact one_ne_zero (hW.symm.trans (hOutside 0 h0 hh))
  have h0i : (0 : ℂ) ∈ inside := ⟨hF0, h0⟩
  have hInside (z : ℂ) (hz : z ∈ inside) : awWinding C i p z = 1 := by
    rw [← hW, h.winding_eq_tauCeti i p hp hz.2, h.winding_eq_tauCeti i p hp h0]
    apply hγ.windingNumber_eq_of_mem_connectedComponentIn hEnd
    rw [uIcc_of_le zero_le_one]
    change z ∈ connectedComponentIn traceᶜ 0
    rw [← hJ.filledHull_sdiff_eq_connectedComponentIn h0i]
    exact hz
  refine ⟨hJ, h0i, ?_, ?_⟩
  · ext z
    constructor
    · exact fun hz => ⟨hz.2, hInside z hz⟩
    · rintro ⟨hz, hw⟩
      refine ⟨?_, hz⟩
      by_contra hh
      exact one_ne_zero (hw.symm.trans (hOutside z hz hh))
  · ext z
    constructor
    · intro hz
      refine ⟨fun ha => hz (Or.inl ha), hOutside z (fun ha => hz (Or.inl ha)) ?_⟩
      intro hF
      exact hz (Or.inr ⟨hF, fun ha => hz (Or.inl ha)⟩)
    · rintro ⟨hz, hw⟩ (ha | ha)
      · exact hz ha
      · exact one_ne_zero ((hInside z ha).symm.trans hw)

theorem dictionaryLiftedSides_of_pos {d : ℕ} {eps : ℝ} (he : 0 < eps)
    (R : BoundaryRoots) (t : Fin (d+1) → ℂ) :
    dictionaryLiftedSides eps R t := by
  intro C h i p hp trace
  obtain ⟨hJ, h0, hLeft, hRight⟩ := awWinding_filledHull_sides h i p hp
  rw [← hLeft, ← hRight]
  exact liftedJordanSides_of_mem_filledHull he hJ h0

theorem dictionaryClaim_of_resolved_ratio (barnes : BarnesContourClaim)
    (ratio : ∀ {L : ℝ} {d : ℕ} (hL : 0 < L) (x : Partition L (d+1))
      (u v r s : ℝ), 0 < r → 0 < s → DictionaryRatioClaim hL x u v r s) :
    DictionaryClaim := by
  refine ⟨fun _ he => jordanSides_of_pos he, barnesPinchData, ?_⟩
  intro L hL d x
  refine ⟨barnes.resolve hL x, barnes.resolve hL (oneBlock L hL), ?_⟩
  intro u v r s hr hs
  refine ⟨fun lam => dictionaryRegular_all_meshes hr hs lam,
    fun lam eps he => dictionaryPoleClaim_of_liftedSides he u v r s lam
      (dictionaryLiftedSides_of_pos he _ _),
    dictionaryNegativeLines_eventually_disjoint,
    dictionaryIntegrandClaim x u v r s (add_pos hr hs), ratio hL x u v r s hr hs⟩

theorem dictionaryClaim_of_limits (finite : MainQContourClaim) (grading : AWHeightGradingClaim)
    (asep : ASEPLimitClaim) (amp : AmplitudeClaim) (barnes : BarnesContourClaim) : DictionaryClaim :=
  dictionaryClaim_of_resolved_ratio barnes fun hL x _ _ _ _ hr hs =>
    dictionaryRatioClaim_of_limits finite grading asep amp barnes hL x hr hs

end KPZJT
