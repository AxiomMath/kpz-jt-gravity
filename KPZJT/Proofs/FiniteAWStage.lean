import KPZJT.Proofs.FiniteAWStability
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

open Set MeasureTheory
open scoped Topology

namespace KPZJT

structure AWStage where
  loops : ℕ → AWSmoothLoop
  finite_loops : (range loops).Finite
  chooseLoop : ℂ → ℕ
  measurable_choice : Measurable chooseLoop
  separation : ℝ
  separation_pos : 0 < separation

def AWStage.selected (S : AWStage) (z : ℂ) : AWSmoothLoop := S.loops (S.chooseLoop z)

def AWStage.trace (S : AWStage) : Set ℂ := ⋃ L ∈ range S.loops, AWSmoothLoop.trace L

theorem AWStage.mem_trace (S : AWStage) (j : ℕ) {z : ℂ}
    (hz : z ∈ (S.loops j).trace) : z ∈ S.trace :=
  mem_iUnion₂.mpr ⟨S.loops j,mem_range_self j,hz⟩

theorem AWStage.isCompact_trace (S : AWStage) : IsCompact S.trace :=
  S.finite_loops.isCompact_biUnion fun L _ => L.isCompact_trace

theorem AWStage.nonempty_trace (S : AWStage) : S.trace.Nonempty :=
  ⟨(S.loops 0).param 0,S.mem_trace 0 ⟨0,left_mem_Icc.mpr zero_le_one,rfl⟩⟩

theorem AWStage.measurable_eval (S : AWStage) :
    Measurable (fun v : ℂ × ℝ => (S.selected v.1).param v.2) := by
  have h : Measurable (fun v : ℕ × ℝ => (S.loops v.1).param v.2) :=
    measurable_from_prod_countable_right (fun j => (S.loops j).smooth.continuous.measurable)
  exact h.comp ((S.measurable_choice.comp measurable_fst).prodMk measurable_snd)

theorem AWStage.measurable_deriv (S : AWStage) :
    Measurable (fun v : ℂ × ℝ => deriv (S.selected v.1).param v.2) := by
  have h : Measurable (fun v : ℕ × ℝ => deriv (S.loops v.1).param v.2) :=
    measurable_from_prod_countable_right
      (fun j => ((S.loops j).smooth.continuous_deriv le_rfl).measurable)
  exact h.comp ((S.measurable_choice.comp measurable_fst).prodMk measurable_snd)

def AWStage.good (S : AWStage) (q : ℝ) (a : Fin 4 → ℂ) (V : Set ℂ) (v : ℂ) : Prop :=
  (S.selected v).separates (insert 0 (awInteriorStrings q a)) (awExteriorStrings q a) V ∧
  ∀ z ∈ (S.selected v).trace, ∀ w ∈ insert 0 (awInteriorStrings q a) ∪ awExteriorStrings q a ∪ V,
    S.separation ≤ dist z w

theorem exists_aw_stage {d : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {t : Fin (d+1) → ℂ} (ht : ∀ i, t i ≠ 0) (i : Fin (d+1)) {K D : Set ℂ}
    (hK : IsCompact K) (hnK : K.Nonempty) (hD : IsOpen D) (hKD : K ⊆ D)
    (a : ℂ → Fin 4 → ℂ) (ha : ContinuousOn a D)
    (hreg : ∀ v ∈ K, ∀ j k, a v j * a v k ∉ qCollision q) :
    ∃ S : AWStage,
      (∀ v ∈ K, S.good q (a v) (awAvoidance q t i) v) ∧
      (∀ j, ∃ v ∈ K, (S.loops j).separates (insert 0 (awInteriorStrings q (a v)))
        (awExteriorStrings q (a v)) (awAvoidance q t i)) := by
  classical
  choose L hL using fun x : K => exists_aw_quartet_loop hq hq₁ ht i (a x) (hreg x x.2)
  choose W hW hWa δ hδ hWδ using
    fun x : K => (L x).separates_open_quartets hq hq₁ ht i (hL x)
  let U (x : K) := D ∩ a ⁻¹' W x
  have hU (x : K) : IsOpen (U x) := ha.isOpen_inter_preimage hD (hW x)
  have hUx (x : K) : (x : ℂ) ∈ U x := ⟨hKD x.property,hWa x⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U hU (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hUx ⟨x,hx⟩⟩)
  have hsn : s.Nonempty := by
    obtain ⟨v,hv⟩ := hnK
    obtain ⟨j,hj,_⟩ := mem_iUnion₂.mp (hs hv)
    exact ⟨j,hj⟩
  let e := Fintype.equivFin {x // x ∈ s}
  let n := Fintype.card {x // x ∈ s}
  let sample (j : ℕ) : K := if h : j < n then (e.symm ⟨j,h⟩ : K) else hsn.choose
  let regions (j : ℕ) : Set ℂ := if j < n then U (sample j) else univ
  have hcover (z : ℂ) : ∃ j, z ∈ regions j := ⟨n, by simp [regions]⟩
  let chosen (z : ℂ) := Nat.find (hcover z)
  have hchosen : Measurable chosen := by
    apply measurable_find hcover
    intro j
    change MeasurableSet (regions j)
    unfold regions
    split_ifs
    · exact (hU _).measurableSet
    · exact MeasurableSet.univ
  let scale := (s.image δ).min' (hsn.image δ)
  have hscale : 0 < scale := by
    have hsδ : scale ∈ s.image δ := Finset.min'_mem _ (hsn.image δ)
    obtain ⟨x,_,he⟩ := Finset.mem_image.mp hsδ
    simpa only [← he] using hδ x
  have hsamp (j : ℕ) : sample j ∈ s := by
    unfold sample
    split_ifs
    · exact (e.symm _).2
    · exact hsn.choose_spec
  let S : AWStage :=
    ⟨L ∘ sample, ((s.finite_toSet.image L).subset (fun _ ⟨j,hj⟩ => ⟨sample j,hsamp j,hj⟩)),
      chosen,hchosen,scale,hscale⟩
  refine ⟨S,?_,fun j => ⟨sample j,(sample j).property,hL _⟩⟩
  intro z hz
  obtain ⟨x,hx,hxU⟩ := mem_iUnion₂.mp (hs hz)
  let j := e ⟨x,hx⟩
  have hj : sample j.val = x := by
    unfold sample
    rw [dite_eq_left j.isLt]
    change ((e.symm (e ⟨x,hx⟩)).val : K) = x
    simp
  have hc : chosen z < n := by
    have hsome : z ∈ regions j.val := by
      dsimp only [regions]
      rwa [ite_eq_left j.isLt, hj]
    exact (Nat.find_min' (hcover z) hsome).trans_lt j.isLt
  have hu : z ∈ U (sample (chosen z)) := by
    have hh := Nat.find_spec (hcover z)
    simpa only [regions, chosen, ite_eq_left hc] using hh
  obtain ⟨hsep,hd⟩ := hWδ (sample (chosen z)) (a z) hu.2
  refine ⟨hsep,?_⟩
  intro w hw y hy
  have hscale' : scale ≤ δ (sample (chosen z)) :=
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨_,hsamp _,rfl⟩)
  exact hscale'.trans (hd w hw y hy)

end KPZJT
