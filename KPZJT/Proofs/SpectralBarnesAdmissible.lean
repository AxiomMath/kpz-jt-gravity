module

public import KPZJT.Proofs.SpectralBarnesUniform
public import KPZJT.Proofs.SpectralBarnesStability
public import KPZJT.Proofs.SpectralBarnesDomain

public section

open Set MeasureTheory Filter
open scoped Topology BigOperators

namespace KPZJT

private structure BarnesStage where
  eta : ℝ
  reBound : ℝ
  derivativeBound : ℝ
  eta_pos : 0 < eta
  reBound_nonneg : 0 ≤ reBound
  derivativeBound_nonneg : 0 ≤ derivativeBound
  path : ℂ × ℝ → ℂ
  derivative : ℂ × ℝ → ℂ
  measurable_path : Measurable path
  measurable_derivative : Measurable derivative

private def BarnesStage.certifies {d : ℕ} (s : BarnesStage) (q : BarnesParams (d+1))
    (i : Fin (d+1)) (z : ℂ) : Prop :=
  BarnesSliceBounds q i z s.eta s.reBound s.derivativeBound (fun t => s.path (z,t)) ∧
    ∀ t, s.derivative (z,t) = deriv (fun r => s.path (z,r)) t

private def BarnesStage.allowed {d : ℕ} (s : BarnesStage) (q : BarnesParams (d+1))
    (i : Fin (d+1)) : Set ℂ :=
  {z | |z.re| ≤ s.reBound ∧ ∀ w ∈ barnesAvoidance q i, s.eta ≤ dist z w}

private theorem exists_barnesStage {d : ℕ} (q : BarnesParams (d+1))
    (hq : q ∈ barnesDomain d) (i : Fin (d+1)) {S H : Set ℂ} {A δ : ℝ}
    (hA : 0 ≤ A) (hδ : 0 < δ)
    (hS : ∀ z ∈ S, |z.re| ≤ A)
    (hSafe : ∀ z ∈ S, ∀ w ∈ H, δ ≤ dist z w)
    (hHit : ∀ z, ¬Disjoint (barnesLeftPoles q i z ∪ barnesPropagatedLeft q i)
      (barnesRightPoles q i z ∪ barnesPropagatedRight q i) → z ∈ H) :
    ∃ s : BarnesStage, ∀ z ∈ S, s.certifies q i z := by
  obtain ⟨η,B,D,hη,hB,hD,hs⟩ := exists_uniform_barnes_slices q hq i hA hδ hS hSafe hHit
  obtain ⟨g,g',hg,hg',hc⟩ := exists_measurable_uniform_barnes_slices q i S hη hs
  exact ⟨⟨η/2,B,D,by positivity,hB,hD,g,g',hg,hg'⟩,hc⟩

private theorem exists_barnesStage_zero {d : ℕ} (q : BarnesParams (d+1)) (hq : q ∈ barnesDomain d) :
    ∃ s : BarnesStage, s.certifies q 0 0 := by
  obtain ⟨s,hs⟩ := exists_barnesStage q hq 0 (S := {0}) (H := ∅) (A := 0) (δ := 1)
    le_rfl zero_lt_one (by simp) (by simp)
    (fun z h => (h (barnesPoles_with_propagation_disjoint_at_zero q hq z)).elim)
  exact ⟨s,hs 0 (mem_singleton 0)⟩

private theorem exists_barnesStage_successor {d : ℕ} (q : BarnesParams (d+1)) (hq : q ∈ barnesDomain d)
    (i : Fin d) (prev : BarnesStage) :
    ∃ s : BarnesStage, ∀ z ∈ prev.allowed q i.castSucc, s.certifies q i.succ z :=
  exists_barnesStage q hq i.succ prev.reBound_nonneg prev.eta_pos
    (fun z hz => hz.1) (fun z hz => hz.2) (fun z h => by
      by_contra h'
      exact h (barnesPoles_with_propagation_disjoint_succ q hq i z h'))

private noncomputable def barnesStages {d : ℕ} (q : BarnesParams (d+1)) (hq : q ∈ barnesDomain d)
    (i : Fin (d+1)) : BarnesStage :=
  if hi : 0 < i.val then
    let j : Fin d := ⟨i.val-1,by omega⟩
    (exists_barnesStage_successor q hq j (barnesStages q hq j.castSucc)).choose
  else (exists_barnesStage_zero q hq).choose
termination_by i.val
decreasing_by dsimp [j]; omega

private theorem barnesStages_at_zero {d : ℕ} (q : BarnesParams (d+1)) (hq : q ∈ barnesDomain d) :
    (barnesStages q hq 0).certifies q 0 0 := by
  have h0 : ¬0 < (0 : Fin (d+1)).val := Nat.not_lt_zero _
  rw [barnesStages, dite_eq_right h0]
  exact (exists_barnesStage_zero q hq).choose_spec

private theorem barnesStages_at_succ {d : ℕ} (q : BarnesParams (d+1)) (hq : q ∈ barnesDomain d)
    (j : Fin d) (z : ℂ) (hz : z ∈ (barnesStages q hq j.castSucc).allowed q j.castSucc) :
    (barnesStages q hq j.succ).certifies q j.succ z := by
  have hj : 0 < j.succ.val := by simp
  have hj' : (⟨j.succ.val-1,by omega⟩ : Fin d) = j := by ext; simp
  rw [barnesStages, dite_eq_left hj, show (let j' : Fin d := ⟨j.succ.val-1,by omega⟩
       (exists_barnesStage_successor q hq j' (barnesStages q hq j'.castSucc)).choose) =
      (exists_barnesStage_successor q hq j (barnesStages q hq j.castSucc)).choose by rw [hj']]
  exact (exists_barnesStage_successor q hq j (barnesStages q hq j.castSucc)).choose_spec z hz

private def barnesPreviousCoordinate {n : ℕ} (i : Fin n) (z : {j : Fin n // j < i} → ℂ) : ℂ :=
  if hi : 0 < i.val then z ⟨⟨i.val-1,by omega⟩,by
    change i.val-1 < i.val
    omega⟩ else 0

private theorem measurable_barnesPreviousCoordinate {n : ℕ} (i : Fin n) :
    Measurable (barnesPreviousCoordinate i) := by
  unfold barnesPreviousCoordinate
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const

private noncomputable def nestedBarnesFamily {d : ℕ} (q : BarnesParams (d+1))
    (hq : q ∈ barnesDomain d) : BarnesContourFamily (d+1) where
  gamma i p := (barnesStages q hq i).path (barnesPreviousCoordinate i p.1,p.2)
  derivative i p := (barnesStages q hq i).derivative (barnesPreviousCoordinate i p.1,p.2)
  measurable_gamma i := (barnesStages q hq i).measurable_path.comp
    (((measurable_barnesPreviousCoordinate i).comp measurable_fst).prodMk measurable_snd)
  measurable_derivative i := (barnesStages q hq i).measurable_derivative.comp
    (((measurable_barnesPreviousCoordinate i).comp measurable_fst).prodMk measurable_snd)

private theorem nestedBarnesFamily_slice {d : ℕ} (q : BarnesParams (d+1)) (hq : q ∈ barnesDomain d)
    (s : Fin (d+1) → ℝ) (i : Fin (d+1)) (t : ℝ) :
    (nestedBarnesFamily q hq).slice s i t =
      (barnesStages q hq i).path ((nestedBarnesFamily q hq).previous s i,t) := by
  simp only [BarnesContourFamily.slice, BarnesContourFamily.previous, nestedBarnesFamily, barnesPreviousCoordinate]

private theorem BarnesContourFamily.point_eq_slice {n : ℕ} (C : BarnesContourFamily n)
    (s : Fin n → ℝ) (i : Fin n) : C.point s i = C.slice s i (s i) := by
  rw [BarnesContourFamily.point, BarnesContourFamily.slice]

private theorem nestedBarnesFamily_certifies {d : ℕ}
    (q : BarnesParams (d+1)) (hq : q ∈ barnesDomain d) (s : Fin (d+1) → ℝ) (i : Fin (d+1)) :
    (barnesStages q hq i).certifies q i ((nestedBarnesFamily q hq).previous s i) := by
  by_cases hi : 0 < i.val
  · let j : Fin d := ⟨i.val-1,by omega⟩
    have hj : j.succ = i := Fin.ext (by dsimp only [j,Fin.val_succ]; omega)
    have hprev : (nestedBarnesFamily q hq).previous s i =
        (nestedBarnesFamily q hq).point s j.castSucc := by
      rw [BarnesContourFamily.previous,dite_eq_left hi]
      rfl
    have h := (nestedBarnesFamily_certifies q hq s j.castSucc).1
    have hpoint : (nestedBarnesFamily q hq).point s j.castSucc =
        (barnesStages q hq j.castSucc).path
          ((nestedBarnesFamily q hq).previous s j.castSucc,s j.castSucc) := by
      rw [BarnesContourFamily.point_eq_slice,nestedBarnesFamily_slice]
    rw [hprev,hpoint,← hj]
    apply barnesStages_at_succ
    exact ⟨(h.coordinates (s j.castSucc)).1, fun w hw => by
      rw [dist_comm]
      exact h.clearance w (Or.inr hw) _⟩
  · have hz : i = 0 := Fin.ext (by dsimp; omega)
    subst i
    rw [BarnesContourFamily.previous,dite_eq_right hi]
    exact barnesStages_at_zero q hq
termination_by i.val
decreasing_by dsimp [j]; omega

private theorem nestedBarnesFamily_clearance_at_point {d : ℕ}
    (q : BarnesParams (d+1)) (hq : q ∈ barnesDomain d) (s : Fin (d+1) → ℝ) (i : Fin (d+1))
    (w : ℂ) (hw : w ∈
      (barnesLeftPoles q i ((nestedBarnesFamily q hq).previous s i) ∪ barnesPropagatedLeft q i) ∪
      (barnesRightPoles q i ((nestedBarnesFamily q hq).previous s i) ∪ barnesPropagatedRight q i) ∪
      barnesAvoidance q i) :
    (barnesStages q hq i).eta ≤ dist w ((nestedBarnesFamily q hq).point s i) := by
  rw [BarnesContourFamily.point_eq_slice,nestedBarnesFamily_slice]
  exact (nestedBarnesFamily_certifies q hq s i).1.clearance w hw _

private theorem dist_Gamma_pole_of_shift {η : ℝ} {x z w c : ℂ} {n : ℕ}
    (hc : ‖c‖ = 1) (h : w-z = 2*c*(x+(n : ℂ))) (hD : η ≤ dist w z) :
    η/2 ≤ dist x (-(n : ℂ)) := by
  rw [dist_eq_norm, h, norm_mul, norm_mul, Complex.norm_two, hc, mul_one] at hD
  rw [dist_eq_norm,sub_neg_eq_add]
  linarith

private theorem barnesFamily_firstGamma_clearance {d : ℕ}
    (q : BarnesParams (d+1)) (C : BarnesContourFamily (d+1)) (s : Fin (d+1) → ℝ)
    (η : Fin (d+1) → ℝ)
    (hClear : ∀ j w, w ∈ (barnesLeftPoles q j (C.previous s j) ∪ barnesPropagatedLeft q j) ∪
      (barnesRightPoles q j (C.previous s j) ∪ barnesPropagatedRight q j) → η j ≤ dist w (C.point s j)) (a : Bool) (n : ℕ) :
    η 0/2 ≤ dist
      (q.1+(q.2.2 0+barnesSign a*C.point s 0)/2) (-(n : ℂ)) := by
  let z := C.point s 0
  have h0 : ¬0 < (0 : Fin (d+1)).val := Nat.not_lt_zero _
  cases a
  · let w := 2*q.1+q.2.2 0+2*(n : ℂ)
    have hr : w ∈ barnesRightPoles q 0 (C.previous s 0) := by
      rw [barnesRightPoles,dite_eq_right h0]
      exact Or.inl ⟨n,rfl⟩
    exact dist_Gamma_pole_of_shift (w := w) (z := z) (c := 1) (by simp)
      (by simp [barnesSign,w]; ring)
      (hClear 0 w (Or.inr (Or.inl hr)))
  · let w := -2*q.1-q.2.2 0-2*(n : ℂ)
    have hl : w ∈ barnesLeftPoles q 0 (C.previous s 0) := by
      rw [barnesLeftPoles,dite_eq_right h0]
      exact Or.inl ⟨n,rfl⟩
    exact dist_Gamma_pole_of_shift (w := w) (z := z) (c := -1) (by simp)
      (by simp [barnesSign,w]; ring)
      (hClear 0 w (Or.inl (Or.inl hl)))

private theorem barnesFamily_lastGamma_clearance {d : ℕ}
    (q : BarnesParams (d+1)) (C : BarnesContourFamily (d+1)) (s : Fin (d+1) → ℝ)
    (η : Fin (d+1) → ℝ)
    (hClear : ∀ j w, w ∈ (barnesLeftPoles q j (C.previous s j) ∪ barnesPropagatedLeft q j) ∪
      (barnesRightPoles q j (C.previous s j) ∪ barnesPropagatedRight q j) → η j ≤ dist w (C.point s j)) (a : Bool) (n : ℕ) :
    η (Fin.last d)/2 ≤ dist
      (q.2.1-(q.2.2 (Fin.last d)+barnesSign a*C.point s (Fin.last d))/2)
        (-(n : ℂ)) := by
  let j := Fin.last d
  let z := C.point s j
  cases a
  · let w := q.2.2 j-2*q.2.1-2*(n : ℂ)
    have hl : w ∈ barnesPropagatedLeft q j := ⟨n,rfl⟩
    exact dist_Gamma_pole_of_shift (w := w) (z := z) (c := -1) (by simp)
      (by simp [barnesSign,w,j]; ring)
      (hClear j w (Or.inl (Or.inr hl)))
  · let w := 2*q.2.1-q.2.2 j+2*(n : ℂ)
    have hr : w ∈ barnesPropagatedRight q j := ⟨n,rfl⟩
    exact dist_Gamma_pole_of_shift (w := w) (z := z) (c := 1) (by simp)
      (by simp [barnesSign,w,j]; ring)
      (hClear j w (Or.inr (Or.inr hr)))

private theorem barnesFamily_transitionGamma_clearance {d : ℕ}
    (q : BarnesParams (d+1)) (C : BarnesContourFamily (d+1)) (s : Fin (d+1) → ℝ)
    (η : Fin (d+1) → ℝ)
    (hClear : ∀ j w, w ∈ (barnesLeftPoles q j (C.previous s j) ∪ barnesPropagatedLeft q j) ∪
      (barnesRightPoles q j (C.previous s j) ∪ barnesPropagatedRight q j) → η j ≤ dist w (C.point s j)) (i : Fin d)
    (a b : Bool) (n : ℕ) :
    η i.succ/2 ≤
      dist (barnesTransitionArg q (C.point s) i a b) (-(n : ℂ)) := by
  let z := C.point s i.succ
  let p := C.point s i.castSucc
  let δ := barnesDelta q i
  have hs : 0 < i.succ.val := by simp
  have hi : (⟨i.succ.val-1,by omega⟩ : Fin d) = i := by ext; simp
  have hP : C.previous s i.succ = p := by
    rw [BarnesContourFamily.previous,dite_eq_left hs]
    congr 1
  cases b
  · let w := -δ+barnesSign a*p+2*(n : ℂ)
    have hr : w ∈ barnesRightPoles q i.succ (C.previous s i.succ) := by
      rw [barnesRightPoles,dite_eq_left hs,hi,hP]
      apply Or.inl
      cases a
      · exact Or.inr ⟨n,by simp [barnesSign,w,δ]; ring⟩
      · exact Or.inl ⟨n,by simp [barnesSign,w,δ]⟩
    exact dist_Gamma_pole_of_shift (w := w) (z := z) (c := 1) (by simp)
      (by rw [barnesTransitionArg, show barnesSign false = -1 by simp [barnesSign]]
          <;> dsimp only [w,z,δ,p] <;> ring)
      (hClear i.succ w (Or.inr (Or.inl hr)))
  · let w := δ-barnesSign a*p-2*(n : ℂ)
    have hl : w ∈ barnesLeftPoles q i.succ (C.previous s i.succ) := by
      rw [barnesLeftPoles,dite_eq_left hs,hi,hP]
      apply Or.inl
      cases a
      · exact Or.inl ⟨n,by simp [barnesSign,w,δ]⟩
      · exact Or.inr ⟨n,by simp [barnesSign,w,δ]⟩
    exact dist_Gamma_pole_of_shift (w := w) (z := z) (c := -1) (by simp)
      (by rw [barnesTransitionArg, show barnesSign true = 1 by simp [barnesSign]]
          <;> dsimp only [w,z,δ,p] <;> ring)
      (hClear i.succ w (Or.inl (Or.inl hl)))

private theorem nestedBarnesFamily_firstGamma_clearance {d : ℕ}
    (q : BarnesParams (d+1)) (hq : q ∈ barnesDomain d) (s : Fin (d+1) → ℝ) (a : Bool) (n : ℕ) :
    (barnesStages q hq 0).eta/2 ≤ dist
      (q.1+(q.2.2 0+barnesSign a*(nestedBarnesFamily q hq).point s 0)/2) (-(n : ℂ)) :=
  barnesFamily_firstGamma_clearance q (nestedBarnesFamily q hq) s
    (fun i => (barnesStages q hq i).eta)
    (fun i w hw => nestedBarnesFamily_clearance_at_point q hq s i w (Or.inl hw)) a n

private theorem nestedBarnesFamily_lastGamma_clearance {d : ℕ}
    (q : BarnesParams (d+1)) (hq : q ∈ barnesDomain d) (s : Fin (d+1) → ℝ) (a : Bool) (n : ℕ) :
    (barnesStages q hq (Fin.last d)).eta/2 ≤ dist
      (q.2.1-(q.2.2 (Fin.last d)+barnesSign a*(nestedBarnesFamily q hq).point s (Fin.last d))/2)
      (-(n : ℂ)) :=
  barnesFamily_lastGamma_clearance q (nestedBarnesFamily q hq) s
    (fun i => (barnesStages q hq i).eta)
    (fun i w hw => nestedBarnesFamily_clearance_at_point q hq s i w (Or.inl hw)) a n

private theorem nestedBarnesFamily_transitionGamma_clearance {d : ℕ}
    (q : BarnesParams (d+1)) (hq : q ∈ barnesDomain d) (s : Fin (d+1) → ℝ) (i : Fin d)
    (a b : Bool) (n : ℕ) :
    (barnesStages q hq i.succ).eta/2 ≤
      dist (barnesTransitionArg q ((nestedBarnesFamily q hq).point s) i a b) (-(n : ℂ)) :=
  barnesFamily_transitionGamma_clearance q (nestedBarnesFamily q hq) s
    (fun i => (barnesStages q hq i).eta)
    (fun i w hw => nestedBarnesFamily_clearance_at_point q hq s i w (Or.inl hw)) i a b n

private theorem nestedBarnesFamily_coordinate_bound {d : ℕ}
    (q : BarnesParams (d+1)) (hq : q ∈ barnesDomain d) (s : Fin (d+1) → ℝ) (i : Fin (d+1)) :
    |((nestedBarnesFamily q hq).point s i).re| ≤ (barnesStages q hq i).reBound ∧
      |((nestedBarnesFamily q hq).point s i).im-s i| ≤ (barnesStages q hq i).reBound := by
  rw [BarnesContourFamily.point_eq_slice,nestedBarnesFamily_slice]
  exact (nestedBarnesFamily_certifies q hq s i).1.coordinates _

private theorem nestedBarnesFamily_derivative_eq {d : ℕ}
    (q : BarnesParams (d+1)) (hq : q ∈ barnesDomain d) (s : Fin (d+1) → ℝ) (i : Fin (d+1)) (t : ℝ) :
    (nestedBarnesFamily q hq).derivative i (fun j => (nestedBarnesFamily q hq).point s j.1,t) =
      deriv (fun r => (barnesStages q hq i).path ((nestedBarnesFamily q hq).previous s i,r)) t := by
  have h := (nestedBarnesFamily_certifies q hq s i).2 t
  simp only [BarnesContourFamily.previous,nestedBarnesFamily,barnesPreviousCoordinate] at h ⊢
  split_ifs at h ⊢ <;> exact h

private theorem barnes_half_re (z : ℂ) : (z/2).re = z.re/2 := by
  rw [show z/2 = z*((1/2 : ℝ) : ℂ) by push_cast; ring,Complex.mul_re]
  norm_num
  ring

private theorem barnes_signed_abs_re (a : Bool) (w : ℂ) : |(barnesSign a*w).re| = |w.re| := by
  cases a <;> simp [barnesSign]

private theorem nestedBarnesFamily_integrable {d : ℕ}
    (tau : Fin (d+1) → ℝ) (htau : ∀ i, 0 < tau i)
    (q : BarnesParams (d+1)) (hq : q ∈ barnesDomain d) :
    Integrable (barnesPullback tau q (nestedBarnesFamily q hq)) volume := by
  let C := nestedBarnesFamily q hq
  let B := ∑ i : Fin (d+1), (barnesStages q hq i).reBound
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => (barnesStages q hq i).reBound_nonneg
  have hCoord (s : Fin (d+1) → ℝ) (i : Fin (d+1)) :
      |(C.point s i).re| ≤ B ∧ |(C.point s i).im-s i| ≤ B := by
    have h := nestedBarnesFamily_coordinate_bound q hq s i
    have hI : (barnesStages q hq i).reBound ≤ B :=
      Finset.single_le_sum (fun j _ => (barnesStages q hq j).reBound_nonneg) (Finset.mem_univ _)
    exact ⟨h.1.trans hI,h.2.trans hI⟩
  let BL := |q.1.re|+(|(q.2.2 0).re|+B)/2
  let BR := |q.2.1.re|+(|(q.2.2 (Fin.last d)).re|+B)/2
  let BT := fun i : Fin d => (|(barnesDelta q i).re|+B+B)/2
  obtain ⟨L,hL,hGL⟩ := norm_Gamma_bdd_on_strip (B := BL) (δ := (barnesStages q hq 0).eta/2)
    (by dsimp only [BL]; positivity) (by linarith [(barnesStages q hq 0).eta_pos])
  obtain ⟨R,hR,hGR⟩ := norm_Gamma_bdd_on_strip (B := BR)
    (δ := (barnesStages q hq (Fin.last d)).eta/2)
    (by dsimp only [BR]; positivity) (by linarith [(barnesStages q hq (Fin.last d)).eta_pos])
  have ht (i : Fin d) := norm_Gamma_bdd_on_strip (B := BT i) (δ := (barnesStages q hq i.succ).eta/2)
    (by dsimp only [BT]; positivity) (by linarith [(barnesStages q hq i.succ).eta_pos])
  choose T hT hGT using ht
  let G := (∏ _ : Bool, L*R) * (∏ i : Fin d, ∏ _ : Bool, ∏ _ : Bool, T i) *
    ∏ i : Fin (d+1), (barnesStages q hq i).derivativeBound
  have hG : 0 ≤ G := mul_nonneg
    (mul_nonneg (Finset.prod_nonneg fun _ _ => mul_nonneg hL hR)
      (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hT i))
    (Finset.prod_nonneg fun i _ => (barnesStages q hq i).derivativeBound_nonneg)
  refine barnesPullback_integrable_of_bounds tau htau q C hG hCoord fun s => ?_
  have hFirst (a : Bool) : ‖Complex.Gamma (q.1+(q.2.2 0+barnesSign a*C.point s 0)/2)‖ ≤ L := by
    refine hGL _ ?_ (nestedBarnesFamily_firstGamma_clearance q hq s a)
    rw [Complex.add_re,barnes_half_re]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_div,abs_of_pos (show 0 < (2 : ℝ) by norm_num),Complex.add_re]
    refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) (by norm_num)
    rw [barnes_signed_abs_re]
    exact (hCoord s 0).1
  have hLast (a : Bool) : ‖Complex.Gamma
      (q.2.1-(q.2.2 (Fin.last d)+barnesSign a*C.point s (Fin.last d))/2)‖ ≤ R := by
    refine hGR _ ?_ (nestedBarnesFamily_lastGamma_clearance q hq s a)
    rw [Complex.sub_re,barnes_half_re]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_div,abs_of_pos (show 0 < (2 : ℝ) by norm_num),Complex.add_re]
    refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) (by norm_num)
    rw [barnes_signed_abs_re]
    exact (hCoord s (Fin.last d)).1
  have hTrans (i : Fin d) (a b : Bool) : ‖Complex.Gamma (barnesTransitionArg q (C.point s) i a b)‖ ≤ T i := by
    refine hGT i _ ?_ (nestedBarnesFamily_transitionGamma_clearance q hq s i a b)
    rw [barnesTransitionArg,barnes_half_re,abs_div,abs_of_pos (show 0 < (2 : ℝ) by norm_num),
      Complex.add_re,Complex.add_re,
      Complex.neg_re]
    refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (by norm_num)
    · exact (abs_add_le _ _).trans (by rw [abs_neg, barnes_signed_abs_re]; gcongr; exact (hCoord s i.castSucc).1)
    · rw [barnes_signed_abs_re]
      exact (hCoord s i.succ).1
  have hJ (i : Fin (d+1)) :
      ‖C.derivative i (fun j => C.point s j.1,s i)‖ ≤ (barnesStages q hq i).derivativeBound := by
    dsimp only [C]
    rw [nestedBarnesFamily_derivative_eq]
    exact (nestedBarnesFamily_certifies q hq s i).1.jacobian _
  dsimp only [G]
  simp only [norm_mul,norm_prod]
  gcongr
  · exact mul_nonneg (Finset.prod_nonneg fun _ _ => mul_nonneg hL hR)
      (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hT i)
  · apply hFirst
  · apply hLast
  · apply hTrans
  · apply hJ

theorem exists_barnes_admissible {d : ℕ} (tau : Fin (d+1) → ℝ) (htau : ∀ i, 0 < tau i)
    (q : BarnesParams (d+1)) (hq : q ∈ barnesDomain d) : ∃ C, BarnesAdmissible tau q C := by
  let C := nestedBarnesFamily q hq
  have hE (s : Fin (d+1) → ℝ) (i : Fin (d+1)) :
      C.slice s i = (fun t => (barnesStages q hq i).path (C.previous s i,t)) :=
    funext (nestedBarnesFamily_slice q hq s i)
  refine ⟨C, ⟨?_,?_,?_,?_,nestedBarnesFamily_integrable tau htau q hq⟩⟩
  · intro s i
    rw [hE]
    have h := (nestedBarnesFamily_certifies q hq s i).1
    obtain ⟨l,r,hsep,hL,hR⟩ := h.separation
    refine ⟨l,r,hsep,Set.Subset.trans ?_ hL,Set.Subset.trans ?_ hR,?_⟩
    · exact Set.union_subset_union_right _ Set.sdiff_subset
    · exact Set.union_subset_union_right _ Set.sdiff_subset
    · apply Set.disjoint_left.mpr
      rintro _ ⟨t,rfl⟩ hc
      have hg := h.clearance _ (Or.inr (Or.inl (Or.inl hc))) t
      rw [dist_self] at hg
      exact (barnesStages q hq i).eta_pos.not_ge hg
  · intro s i t ht
    dsimp only [C]
    rw [nestedBarnesFamily_derivative_eq,funext (nestedBarnesFamily_slice q hq s i)]
    exact (ht.hasDerivAt)
  · intro T hT i
    refine ⟨(barnesStages q hq i).eta,(barnesStages q hq i).eta_pos,fun s hs w hw t => ?_⟩
    rw [hE]
    have h := (nestedBarnesFamily_certifies q hq s i).1
    apply h.clearance w _ t
    rcases hw with (hw|hw)|hw
    · exact Or.inl (Or.inl ((Set.union_subset_union_right _ Set.sdiff_subset) hw))
    · exact Or.inl (Or.inr ((Set.union_subset_union_right _ Set.sdiff_subset) hw))
    · exact Or.inr (Or.inl (Or.inl hw))
  · intro s
    refine ⟨?_,?_,?_⟩
    · intro a
      rintro ⟨n,hn⟩
      have h := nestedBarnesFamily_firstGamma_clearance q hq s a n
      change -(n : ℂ) = _ at hn
      rw [← hn,dist_self] at h
      linarith [(barnesStages q hq (0 : Fin (d+1))).eta_pos]
    · intro a
      rintro ⟨n,hn⟩
      have h := nestedBarnesFamily_lastGamma_clearance q hq s a n
      change -(n : ℂ) = _ at hn
      rw [← hn,dist_self] at h
      linarith [(barnesStages q hq (Fin.last d)).eta_pos]
    · intro i a b
      rintro ⟨n,hn⟩
      have h := nestedBarnesFamily_transitionGamma_clearance q hq s i a b n
      change -(n : ℂ) = _ at hn
      rw [← hn,dist_self] at h
      linarith [(barnesStages q hq i.succ).eta_pos]

private theorem norm_barnesParameters_first_le {d : ℕ} (q : BarnesParams (d+1)) :
    ‖q.1‖ ≤ ‖q‖ := by rw [Prod.norm_def]; exact le_max_left _ _

private theorem norm_barnesParameters_last_le {d : ℕ} (q : BarnesParams (d+1)) :
    ‖q.2.1‖ ≤ ‖q‖ := by rw [Prod.norm_def, Prod.norm_def q.2]; exact (le_max_left _ _).trans (le_max_right _ _)

private theorem norm_barnesParameters_tilt_le {d : ℕ} (q : BarnesParams (d+1)) (i : Fin (d+1)) :
    ‖q.2.2 i‖ ≤ ‖q‖ := by
  rw [Prod.norm_def, Prod.norm_def q.2]
  exact (norm_le_pi_norm _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

private theorem barnesFamily_factor_bound {d : ℕ} (C : BarnesContourFamily (d+1))
    {B D M η : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (hM₀ : 0 ≤ M) (hη : 0 < η)
    (hCoord : ∀ s i, |(C.point s i).re| ≤ B ∧ |(C.point s i).im - s i| ≤ B)
    (hDeriv : ∀ s i, ‖C.derivative i (fun j => C.point s j.1,s i)‖ ≤ D) :
    ∃ G ≥ (0 : ℝ), ∀ q : BarnesParams (d+1), ‖q‖ ≤ M →
      (∀ s j w, w ∈ (barnesLeftPoles q j (C.previous s j) ∪ barnesPropagatedLeft q j) ∪
        (barnesRightPoles q j (C.previous s j) ∪ barnesPropagatedRight q j) → η ≤ dist w (C.point s j)) →
      ∀ s, ‖(∏ a : Bool,
        Complex.Gamma (q.1 + (q.2.2 0 + barnesSign a * C.point s 0) / 2) *
        Complex.Gamma (q.2.1 - (q.2.2 (Fin.last d) + barnesSign a * C.point s (Fin.last d)) / 2)) *
        (∏ i : Fin d, ∏ a : Bool, ∏ b : Bool, Complex.Gamma (barnesTransitionArg q (C.point s) i a b)) *
        (∏ i, C.derivative i (fun j => C.point s j.1, s i))‖ ≤ G := by
  let BL := M+(M+B)/2
  let BR := M+(M+B)/2
  let BT := fun _ : Fin d => (2*M+B+B)/2
  have hM₁ (q : BarnesParams (d+1)) (hq : ‖q‖ ≤ M) : |q.1.re| ≤ M :=
    (Complex.abs_re_le_norm _).trans ((norm_barnesParameters_first_le q).trans hq)
  have hM₂ (q : BarnesParams (d+1)) (hq : ‖q‖ ≤ M) : |q.2.1.re| ≤ M :=
    (Complex.abs_re_le_norm _).trans ((norm_barnesParameters_last_le q).trans hq)
  have hM₃ (q : BarnesParams (d+1)) (hq : ‖q‖ ≤ M) (i : Fin (d+1)) : |(q.2.2 i).re| ≤ M :=
    (Complex.abs_re_le_norm _).trans ((norm_barnesParameters_tilt_le q i).trans hq)
  have hMδ (q : BarnesParams (d+1)) (hq : ‖q‖ ≤ M) (i : Fin d) : |(barnesDelta q i).re| ≤ 2*M := by
    rw [barnesDelta,Complex.sub_re]
    exact (abs_sub _ _).trans (by linarith [hM₃ q hq i.castSucc,hM₃ q hq i.succ])
  obtain ⟨L,hL,hGL⟩ := norm_Gamma_bdd_on_strip (B := BL) (δ := η/2)
    (by dsimp only [BL]; positivity) (by positivity)
  obtain ⟨R,hR,hGR⟩ := norm_Gamma_bdd_on_strip (B := BR)
    (δ := η/2)
    (by dsimp only [BR]; positivity) (by positivity)
  have ht (i : Fin d) := norm_Gamma_bdd_on_strip (B := BT i) (δ := η/2)
    (by dsimp only [BT]; positivity) (by positivity)
  choose T hT hGT using ht
  let G := (∏ _ : Bool, L*R) * (∏ i : Fin d, ∏ _ : Bool, ∏ _ : Bool, T i) *
    ∏ _ : Fin (d+1), D
  have hG : 0 ≤ G := mul_nonneg
    (mul_nonneg (Finset.prod_nonneg fun _ _ => mul_nonneg hL hR)
      (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hT i))
    (Finset.prod_nonneg fun _ _ => hD)
  refine ⟨G,hG, fun q (hM : ‖q‖ ≤ M) hClear s => ?_⟩
  have hFirst (a : Bool) : ‖Complex.Gamma (q.1+(q.2.2 0+barnesSign a*C.point s 0)/2)‖ ≤ L := by
    refine hGL _ ?_ (barnesFamily_firstGamma_clearance q C s (fun _ => η) (hClear s) a)
    rw [Complex.add_re,barnes_half_re]
    refine (abs_add_le _ _).trans (add_le_add (hM₁ _ hM) ?_)
    rw [abs_div,abs_of_pos (show 0 < (2 : ℝ) by norm_num),Complex.add_re]
    refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add (hM₃ _ hM 0) ?_)) (by norm_num)
    rw [barnes_signed_abs_re]
    exact (hCoord s 0).1
  have hLast (a : Bool) : ‖Complex.Gamma
      (q.2.1-(q.2.2 (Fin.last d)+barnesSign a*C.point s (Fin.last d))/2)‖ ≤ R := by
    refine hGR _ ?_ (barnesFamily_lastGamma_clearance q C s (fun _ => η) (hClear s) a)
    rw [Complex.sub_re,barnes_half_re]
    refine (abs_sub _ _).trans (add_le_add (hM₂ _ hM) ?_)
    rw [abs_div,abs_of_pos (show 0 < (2 : ℝ) by norm_num),Complex.add_re]
    refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add (hM₃ _ hM _) ?_)) (by norm_num)
    rw [barnes_signed_abs_re]
    exact (hCoord s (Fin.last d)).1
  have hTrans (i : Fin d) (a b : Bool) : ‖Complex.Gamma (barnesTransitionArg q (C.point s) i a b)‖ ≤ T i := by
    refine hGT i _ ?_ (barnesFamily_transitionGamma_clearance q C s (fun _ => η) (hClear s) i a b)
    rw [barnesTransitionArg,barnes_half_re,abs_div,abs_of_pos (show 0 < (2 : ℝ) by norm_num),
      Complex.add_re,Complex.add_re,
      Complex.neg_re]
    refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (by norm_num)
    · exact (abs_add_le _ _).trans (by rw [abs_neg, barnes_signed_abs_re]; gcongr; exacts [hMδ q hM i,(hCoord s i.castSucc).1])
    · rw [barnes_signed_abs_re]
      exact (hCoord s i.succ).1
  have hJ (i : Fin (d+1)) : ‖C.derivative i (fun j => C.point s j.1,s i)‖ ≤ D := hDeriv s i
  dsimp only [G]
  simp only [norm_mul,norm_prod]
  gcongr
  · exact mul_nonneg (Finset.prod_nonneg fun _ _ => mul_nonneg hL hR)
      (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hT i)
  · apply hFirst
  · apply hLast
  · apply hTrans
  · apply hJ

/-- One fixed nested contour family stays admissible on a parameter neighborhood and has
a uniform integrable majorant there. -/
theorem exists_local_barnes_family {d : ℕ} (tau : Fin (d+1) → ℝ) (htau : ∀ i, 0 < tau i)
    (q : BarnesParams (d+1)) (hq : q ∈ barnesDomain d) :
    ∃ C : BarnesContourFamily (d+1), ∃ δ > (0 : ℝ), ∃ g : (Fin (d+1) → ℝ) → ℝ,
      Integrable g ∧ ∀ q' ∈ Metric.ball q δ, BarnesAdmissible tau q' C ∧
        ∀ s, ‖barnesPullback tau q' C s‖ ≤ g s := by
  let C := nestedBarnesFamily q hq
  let B := ∑ i : Fin (d+1), (barnesStages q hq i).reBound
  let D := ∑ i : Fin (d+1), (barnesStages q hq i).derivativeBound
  let M := ‖q‖+1
  have hB₀ : 0 ≤ B := Finset.sum_nonneg fun i _ => (barnesStages q hq i).reBound_nonneg
  have hD₀ : 0 ≤ D := Finset.sum_nonneg fun i _ => (barnesStages q hq i).derivativeBound_nonneg
  have hM₀ : 0 ≤ M := by dsimp [M]; positivity
  have hCoord (s : Fin (d+1) → ℝ) (i : Fin (d+1)) :
      |(C.point s i).re| ≤ B ∧ |(C.point s i).im-s i| ≤ B := by
    have h := nestedBarnesFamily_coordinate_bound q hq s i
    have hI : (barnesStages q hq i).reBound ≤ B :=
      Finset.single_le_sum (fun j _ => (barnesStages q hq j).reBound_nonneg) (Finset.mem_univ _)
    exact ⟨h.1.trans hI,h.2.trans hI⟩
  have hDeriv (s : Fin (d+1) → ℝ) (i : Fin (d+1)) : ‖C.derivative i (fun j => C.point s j.1,s i)‖ ≤ D := by
    dsimp only [C]
    rw [nestedBarnesFamily_derivative_eq]
    exact ((nestedBarnesFamily_certifies q hq s i).1.jacobian _).trans
      (Finset.single_le_sum (fun j _ => (barnesStages q hq j).derivativeBound_nonneg) (Finset.mem_univ _))
  obtain ⟨i₀,_,hI⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (d+1)))
    (fun i => (barnesStages q hq i).eta) ⟨0,Finset.mem_univ _⟩
  let η := (barnesStages q hq i₀).eta
  have hη : 0 < η := (barnesStages q hq i₀).eta_pos
  obtain ⟨r,hr,hrq⟩ := Metric.mem_nhds_iff.mp ((isOpen_barnesDomain d).mem_nhds hq)
  let δ := min (min r 1) (η/6)
  have hδ : 0 < δ := lt_min (lt_min hr zero_lt_one) (by positivity)
  have hδ₁ : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδη : δ ≤ η/6 := min_le_right _ _
  have hδr : δ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hNear (q' : BarnesParams (d+1)) (hq' : q' ∈ Metric.ball q δ) : q' ∈ barnesDomain d :=
    hrq (Metric.ball_subset_ball hδr hq')
  have hNorm (q' : BarnesParams (d+1)) (hq' : q' ∈ Metric.ball q δ) : ‖q'‖ ≤ M := by
    have hd := (Metric.mem_ball.mp hq').le.trans hδ₁
    rw [dist_eq_norm] at hd
    dsimp [M]
    calc
      ‖q'‖ = ‖q'-q + q‖ := by rw [sub_add_cancel]
      _ ≤ ‖q'-q‖ + ‖q‖ := norm_add_le _ _
      _ ≤ ‖q‖ + 1 := by linarith
  have hData (q' : BarnesParams (d+1)) (hq' : q' ∈ Metric.ball q δ) (s : Fin (d+1) → ℝ) (i : Fin (d+1)) :
      ∃ l r, IsBromwichSeparator (C.slice s i) l r ∧
        (barnesLeftPoles q' i (C.previous s i) ∪ barnesPropagatedLeft q' i) ⊆ l ∧
        (barnesRightPoles q' i (C.previous s i) ∪ barnesPropagatedRight q' i) ⊆ r ∧
        ∀ w ∈ (barnesLeftPoles q' i (C.previous s i) ∪ barnesPropagatedLeft q' i) ∪
          (barnesRightPoles q' i (C.previous s i) ∪ barnesPropagatedRight q' i) ∪ barnesAvoidance q' i,
          ∀ t, η/2 ≤ dist w (C.slice s i t) := by
    have h := (nestedBarnesFamily_certifies q hq s i).1
    obtain ⟨l,r,hγ,hL,hR⟩ := h.separation
    have hE : C.slice s i = fun t => (barnesStages q hq i).path (C.previous s i,t) :=
      funext (nestedBarnesFamily_slice q hq s i)
    rw [← hE] at hγ
    have hd := (Metric.mem_ball.mp hq').le
    rw [dist_eq_norm] at hd
    have hu : dist q'.1 q.1 ≤ δ := by
      rw [dist_eq_norm]
      exact (norm_barnesParameters_first_le (q'-q)).trans hd
    have hv : dist q'.2.1 q.2.1 ≤ δ := by
      rw [dist_eq_norm]
      exact (norm_barnesParameters_last_le (q'-q)).trans hd
    have hTilt (j : Fin (d+1)) : dist (q'.2.2 j) (q.2.2 j) ≤ δ := by
      rw [dist_eq_norm]
      exact (norm_barnesParameters_tilt_le (q'-q) j).trans hd
    have hGap (w : ℂ) (hw : w ∈ (barnesLeftPoles q i (C.previous s i) ∪ barnesPropagatedLeft q i) ∪
        (barnesRightPoles q i (C.previous s i) ∪ barnesPropagatedRight q i) ∪ barnesAvoidance q i) (t : ℝ) :
        η ≤ dist w (C.slice s i t) := by
      rw [hE]
      exact (hI i (Finset.mem_univ i)).trans (h.clearance w hw t)
    obtain ⟨hL',hR',hClear⟩ := barnesSlice_separator_stable_parameters hq (hNear q' hq') i hγ
      hδ.le (by linarith) hu hv hTilt hL hR hGap
    exact ⟨l,r,hγ,hL',hR',fun w hw t => (show η/2 ≤ η-3*δ by linarith).trans (hClear w hw t)⟩
  have hClear (q' : BarnesParams (d+1)) (hq' : q' ∈ Metric.ball q δ) :
      ∀ s i w, w ∈ (barnesLeftPoles q' i (C.previous s i) ∪ barnesPropagatedLeft q' i) ∪
        (barnesRightPoles q' i (C.previous s i) ∪ barnesPropagatedRight q' i) →
        η/2 ≤ dist w (C.point s i) := by
    intro s i w hw
    obtain ⟨_,_,_,_,_,hc⟩ := hData q' hq' s i
    rw [BarnesContourFamily.point_eq_slice]
    exact hc w (Or.inl hw) _
  obtain ⟨G,hG,hGB⟩ := barnesFamily_factor_bound C hB₀ hD₀ hM₀ (half_pos hη) hCoord hDeriv
  let E := fun i : Fin (d+1) => barnesGaussianEnvelope B (tau i/4) (M : ℂ)
  have hE (i : Fin (d+1)) : Integrable (E i) := integrable_barnesGaussianEnvelope B
    (div_pos (htau _) (by norm_num)) _
  have hprod : Integrable (fun s : Fin (d+1) → ℝ => ∏ i, E i (s i)) volume :=
    Integrable.fintype_prod hE
  let g := fun s : Fin (d+1) → ℝ => (∏ i, E i (s i))*G
  have hg : Integrable g := hprod.mul_const G
  refine ⟨C,δ,hδ,g,hg,fun q' hq' => ?_⟩
  have hDom (s : Fin (d+1) → ℝ) : ‖barnesPullback tau q' C s‖ ≤ g s := by
    refine (barnesPullback_norm_le_of_bounds tau htau q' C hCoord (hGB q' (hNorm q' hq') (hClear q' hq')) s).trans ?_
    apply mul_le_mul_of_nonneg_right _ hG
    apply Finset.prod_le_prod₀ (fun _ _ => barnesGaussianEnvelope_nonneg _ _ _ _) 
    intro i _
    exact barnesGaussianEnvelope_le_of_norm_le (div_nonneg (htau i).le (by norm_num))
      ((norm_barnesParameters_tilt_le q' i).trans (hNorm q' hq'))
  refine ⟨⟨?_,?_,?_,?_,hg.mono' (barnesPullback_measurable tau q' C).aestronglyMeasurable (ae_of_all _ hDom)⟩,hDom⟩
  · intro s i
    obtain ⟨l,r,hγ,hL,hR,hc⟩ := hData q' hq' s i
    refine ⟨l,r,hγ,(Set.union_subset_union_right _ Set.sdiff_subset).trans hL,
      (Set.union_subset_union_right _ Set.sdiff_subset).trans hR,?_⟩
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨t,rfl⟩ hz
    have H := hc _ (Or.inr (Or.inl (Or.inl hz))) t
    rw [dist_self] at H
    linarith
  · intro s i t ht
    dsimp only [C]
    rw [nestedBarnesFamily_derivative_eq,funext (nestedBarnesFamily_slice q hq s i)]
    exact ht.hasDerivAt
  · intro T _ i
    refine ⟨η/2,half_pos hη,fun s _ w hw t => ?_⟩
    obtain ⟨_,_,_,_,_,hc⟩ := hData q' hq' s i
    apply hc w _ t
    rcases hw with (hw|hw)|hw
    · exact Or.inl (Or.inl ((Set.union_subset_union_right _ Set.sdiff_subset) hw))
    · exact Or.inl (Or.inr ((Set.union_subset_union_right _ Set.sdiff_subset) hw))
    · exact Or.inr (Or.inl (Or.inl hw))
  · intro s
    refine ⟨?_,?_,?_⟩
    · intro a
      rintro ⟨n,hn⟩
      have h := barnesFamily_firstGamma_clearance q' C s (fun _ => η/2) (hClear q' hq' s) a n
      change -(n : ℂ) = _ at hn
      rw [← hn,dist_self] at h
      linarith
    · intro a
      rintro ⟨n,hn⟩
      have h := barnesFamily_lastGamma_clearance q' C s (fun _ => η/2) (hClear q' hq' s) a n
      change -(n : ℂ) = _ at hn
      rw [← hn,dist_self] at h
      linarith
    · intro i a b
      rintro ⟨n,hn⟩
      have h := barnesFamily_transitionGamma_clearance q' C s (fun _ => η/2) (hClear q' hq' s) i a b n
      change -(n : ℂ) = _ at hn
      rw [← hn,dist_self] at h
      linarith

end KPZJT
