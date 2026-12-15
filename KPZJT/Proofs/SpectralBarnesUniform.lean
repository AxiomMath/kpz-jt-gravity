module

public import KPZJT.Proofs.SpectralBarnesFamily

public section

open Set MeasureTheory Filter
open scoped Topology BigOperators

namespace KPZJT

private noncomputable def truncatedPoleFunctions (H : Finset (ℂ × ℂ))
    (sgn : ℝ) (N : ℕ) : Finset (ℂ × ℂ) :=
  (H ×ˢ Finset.range N).image (fun p => (p.1.1,p.1.2+(sgn : ℂ)*2*(p.2 : ℂ)))

private theorem truncatedPoleFunctions_subset {H : Finset (ℂ × ℂ)} {sgn : ℝ} {N : ℕ} {z : ℂ} :
    (↑((truncatedPoleFunctions H sgn N).image (fun p => p.1*z+p.2)) : Set ℂ) ⊆
      ⋃ p ∈ H, Set.range (fun n : ℕ => p.1*z+p.2+(sgn : ℂ)*2*(n : ℂ)) := by
  intro w hw
  rcases Finset.mem_image.mp hw with ⟨p,hp,rfl⟩
  rcases Finset.mem_image.mp hp with ⟨⟨q,n⟩,hq,rfl⟩
  exact mem_iUnion₂.mpr ⟨q,(Finset.mem_product.mp hq).1,⟨n,by ring⟩⟩

private theorem truncatedPoleFunctions_covers {H : Finset (ℂ × ℂ)} {sgn B C : ℝ} {N : ℕ} {z : ℂ}
    (hs : sgn = -1 ∨ sgn = 1) (hN : B+C < (N : ℝ))
    (hc : ∀ p ∈ H, |(p.1*z+p.2).re| ≤ C) :
    ((⋃ p ∈ H, Set.range (fun n : ℕ => p.1*z+p.2+(sgn : ℂ)*2*(n : ℂ))) ∩
      {w | |w.re| ≤ B}) ⊆
      (↑((truncatedPoleFunctions H sgn N).image (fun p => p.1*z+p.2)) : Set ℂ) := by
  rintro w ⟨hw,hB⟩
  rcases mem_iUnion₂.mp hw with ⟨p,hp,⟨n,rfl⟩⟩
  have hC := abs_le.mp (hc p hp)
  change |(p.1*z+p.2+(sgn : ℂ)*2*(n : ℂ)).re| ≤ B at hB
  have hRe : ((sgn : ℂ)*2*(n : ℂ)).re = sgn*2*(n : ℝ) := by
    rw [show (sgn : ℂ)*2*(n : ℂ) = ((sgn*2*(n : ℝ) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  rw [Complex.add_re, hRe] at hB
  obtain ⟨hBl,hBu⟩ := abs_le.mp hB
  have hn : n < N := by
    rcases hs with rfl | rfl <;> exact_mod_cast
      (show (n : ℝ) < (N : ℝ) by linarith [hBl,hBu,hC.1,hC.2,Nat.cast_nonneg (α := ℝ) n])
  refine Finset.mem_image.mpr ⟨(p.1,p.2+(sgn : ℂ)*2*(n : ℂ)), ?_, by ring⟩
  exact Finset.mem_image.mpr ⟨(p,n),Finset.mem_product.mpr ⟨hp,Finset.mem_range.mpr hn⟩,rfl⟩

private theorem truncatedPoleFunctions_card_le (H : Finset (ℂ × ℂ)) (sgn : ℝ) (N : ℕ) :
    (truncatedPoleFunctions H sgn N).card ≤ H.card*N := by
  unfold truncatedPoleFunctions
  exact Finset.card_image_le.trans_eq (by simp)

private theorem barnesPole_leftMargin {h z : ℂ} {C : ℝ}
    (hc : |h.re| ≤ C) (hz : z ∈ leftBarnesString h) : z.re ≤ C := by
  rcases hz with ⟨n,rfl⟩
  have hre : ((2 : ℂ)*(n : ℂ)).re = 2*(n : ℝ) := by
    rw [show (2 : ℂ)*(n : ℂ) = ((2*(n : ℝ) : ℝ) : ℂ) by push_cast; ring,Complex.ofReal_re]
  rw [Complex.sub_re,hre]
  linarith [(abs_le.mp hc).2,Nat.cast_nonneg (α := ℝ) n]

private theorem barnesPole_rightMargin {h z : ℂ} {C : ℝ}
    (hc : |h.re| ≤ C) (hz : z ∈ rightBarnesString h) : -C ≤ z.re := by
  rcases hz with ⟨n,rfl⟩
  have hre : ((2 : ℂ)*(n : ℂ)).re = 2*(n : ℝ) := by
    rw [show (2 : ℂ)*(n : ℂ) = ((2*(n : ℝ) : ℝ) : ℂ) by push_cast; ring,Complex.ofReal_re]
  rw [Complex.add_re,hre]
  linarith [(abs_le.mp hc).1,Nat.cast_nonneg (α := ℝ) n]

/-- The full pole labels and avoidance clearance for a smooth slice. -/
structure BarnesSliceBounds {d : ℕ} (q : BarnesParams (d+1)) (i : Fin (d+1)) (z : ℂ)
    (η B D : ℝ) (γ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ 1 γ
  separation : ∃ left right : Set ℂ, IsBromwichSeparator γ left right ∧
    (barnesLeftPoles q i z ∪ barnesPropagatedLeft q i) ⊆ left ∧
    (barnesRightPoles q i z ∪ barnesPropagatedRight q i) ⊆ right
  clearance : ∀ w ∈ (barnesLeftPoles q i z ∪ barnesPropagatedLeft q i) ∪
    (barnesRightPoles q i z ∪ barnesPropagatedRight q i) ∪ barnesAvoidance q i,
    ∀ t, η ≤ dist w (γ t)
  coordinates : ∀ t, |(γ t).re| ≤ B ∧ |(γ t).im-t| ≤ B
  jacobian : ∀ t, ‖deriv γ t‖ ≤ D

/-- All prefixes in a bounded real strip and with a fixed clearance from collisions
have slices with the same clearance, coordinate, and Jacobian bounds. -/
theorem exists_uniform_barnes_slices {d : ℕ} (q : BarnesParams (d+1))
    (hq : q ∈ barnesDomain d) (i : Fin (d+1)) {S H : Set ℂ} {A δ : ℝ}
    (hA : 0 ≤ A) (hδ : 0 < δ)
    (hS : ∀ z ∈ S, |z.re| ≤ A)
    (hSafe : ∀ z ∈ S, ∀ w ∈ H, δ ≤ dist z w)
    (hHit : ∀ z, ¬Disjoint (barnesLeftPoles q i z ∪ barnesPropagatedLeft q i)
      (barnesRightPoles q i z ∪ barnesPropagatedRight q i) → z ∈ H) :
    ∃ η B D : ℝ, 0 < η ∧ 0 ≤ B ∧ 0 ≤ D ∧ ∀ z ∈ S,
      ∃ γ, BarnesSliceBounds q i z η B D γ := by
  classical
  obtain ⟨L,R,hsgn,hL,hR⟩ := exists_barnes_affine_pole_heads q i
  let C := A+∑ p ∈ L ∪ R, |p.2.re|
  let B₀ := C+2
  have hC : 0 ≤ C := add_nonneg hA (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hB₀ : 0 < B₀ := by dsimp only [B₀]; linarith
  have hBound (z : ℂ) (hz : z ∈ S) (p : ℂ × ℂ) (hp : p ∈ L ∪ R) :
      |(p.1*z+p.2).re| ≤ C := by
    have hsum := Finset.single_le_sum (f := fun p : ℂ × ℂ => |p.2.re|)
      (fun p _ => abs_nonneg _) hp
    rw [Complex.add_re]
    refine (abs_add_le _ _).trans (add_le_add ?_ hsum)
    rcases hsgn p hp with h | h | h
    · simpa [h] using hA
    · simpa [h] using hS z hz
    · simpa [h] using hS z hz
  obtain ⟨N,hN⟩ := exists_nat_gt (B₀+1+C)
  let LL := truncatedPoleFunctions L (-1) N
  let RR := truncatedPoleFunctions R 1 N
  let Val := fun z : ℂ => fun p : ℂ × ℂ => p.1*z+p.2
  let LP := fun z => barnesLeftPoles q i z ∪ barnesPropagatedLeft q i
  let RP := fun z => barnesRightPoles q i z ∪ barnesPropagatedRight q i
  let F := {w : ℂ | |w.re| ≤ B₀+1}
  have hLP (z : ℂ) : LP z = ⋃ p ∈ L, Set.range
      (fun n : ℕ => p.1*z+p.2+((-1 : ℝ) : ℂ)*2*(n : ℂ)) := by
    rw [show LP z = _ from hL z]
    simp [leftBarnesString,sub_eq_add_neg,neg_mul]
  have hRP (z : ℂ) : RP z = ⋃ p ∈ R, Set.range
      (fun n : ℕ => p.1*z+p.2+(1 : ℂ)*2*(n : ℂ)) := by
    rw [show RP z = _ from hR z]
    simp [rightBarnesString]
  have hLLsub (z : ℂ) : (↑(LL.image (Val z)) : Set ℂ) ⊆ LP z := by
    rw [hLP]
    exact truncatedPoleFunctions_subset
  have hRRsub (z : ℂ) : (↑(RR.image (Val z)) : Set ℂ) ⊆ RP z := by
    rw [hRP]
    simpa only [Complex.ofReal_one] using
      (truncatedPoleFunctions_subset (H := R) (sgn := 1) (N := N) (z := z))
  have hLLcov (z : ℂ) (hz : z ∈ S) : LP z ∩ F ⊆ (↑(LL.image (Val z)) : Set ℂ) := by
    rw [hLP]
    exact truncatedPoleFunctions_covers (Or.inl rfl) hN
      (fun p hp => hBound z hz p (Finset.mem_union.mpr (Or.inl hp)))
  have hRRcov (z : ℂ) (hz : z ∈ S) : RP z ∩ F ⊆ (↑(RR.image (Val z)) : Set ℂ) := by
    rw [hRP]
    simpa only [Complex.ofReal_one] using
      (truncatedPoleFunctions_covers (sgn := 1) (N := N) (Or.inr rfl) hN
        (fun p hp => hBound z hz p (Finset.mem_union.mpr (Or.inr hp))))
  have hCrossHit (p : ℂ × ℂ) (hp : p ∈ LL) (r : ℂ × ℂ) (hr : r ∈ RR)
      (z : ℂ) (h : Val z p = Val z r) : z ∈ H := by
    have hl : Val z p ∈ LP z := hLLsub z (Finset.mem_image_of_mem _ hp)
    have hr' : Val z r ∈ RP z := hRRsub z (Finset.mem_image_of_mem _ hr)
    exact hHit z (fun H => Set.disjoint_left.mp H hl (h.symm ▸ hr'))
  obtain ⟨η₀,hη₀,hgap⟩ := exists_barnesAffine_cross_gap LL RR hδ hSafe hCrossHit
  have hFinite : (barnesAvoidance q i ∩ F).Finite :=
    barnesAvoidance_finite_in_strip q hq i (B₀+1)
  let E := hFinite.toFinset
  let m := min η₀ 1
  have hm : 0 < m := lt_min hη₀ zero_lt_one
  have hmB : m ≤ B₀ := (min_le_right _ _).trans (by dsimp only [B₀]; linarith)
  let e := m/2^E.card
  have he : 0 < e := by dsimp only [e]; positivity
  have he₁ : e ≤ 1 := (div_le_self hm.le (one_le_pow₀ (by norm_num))).trans (min_le_right _ _)
  let T := L.card*N+R.card*N+E.card
  let M := T^2+T
  obtain ⟨D₀,hD₀,hshear⟩ :=
    exists_barnesShearedGraph_of_separated_labels hB₀.le he M
  let η := e/(1+D₀*(1+(M : ℝ)))
  let B := max B₀ ((M : ℝ)*B₀)
  let D := 1+(1+(M : ℝ))*D₀
  have hη : 0 < η := by dsimp only [η]; positivity
  refine ⟨η,B,D,hη,by dsimp only [B]; positivity,by dsimp only [D]; positivity,fun z hz => ?_⟩
  let l := LL.image (Val z)
  let r := RR.image (Val z)
  have hLRe (w : ℂ) (hw : w ∈ LP z) : w.re ≤ C := by
    rw [show LP z = _ from hL z] at hw
    obtain ⟨p,hp,hw'⟩ := mem_iUnion₂.mp hw
    exact barnesPole_leftMargin (hBound z hz p (Finset.mem_union.mpr (Or.inl hp))) hw'
  have hRRe (w : ℂ) (hw : w ∈ RP z) : -C ≤ w.re := by
    rw [show RP z = _ from hR z] at hw
    obtain ⟨p,hp,hw'⟩ := mem_iUnion₂.mp hw
    exact barnesPole_rightMargin (hBound z hz p (Finset.mem_union.mpr (Or.inr hp))) hw'
  have hL0 (w : ℂ) (hw : w ∈ l) : w.re ≤ B₀-m := by
    have h := hLRe w (hLLsub z hw)
    dsimp only [B₀]
    linarith [min_le_right η₀ (1 : ℝ)]
  have hR0 (w : ℂ) (hw : w ∈ r) : -B₀+m ≤ w.re := by
    have h := hRRe w (hRRsub z hw)
    dsimp only [B₀]
    linarith [min_le_right η₀ (1 : ℝ)]
  have hlr (w : ℂ) (hw : w ∈ l) (v : ℂ) (hv : v ∈ r) : m ≤ dist w v := by
    rcases Finset.mem_image.mp hw with ⟨p,hp,rfl⟩
    rcases Finset.mem_image.mp hv with ⟨p',hp',rfl⟩
    exact (min_le_left _ _).trans (hgap z hz p hp p' hp')
  obtain ⟨l',r',hl,hr,hH,hcard,hL',hR',hcross⟩ := exists_barnes_labels_covering hm hmB l r E hL0 hR0 hlr
  have hcount : l'.card+r'.card ≤ T := by
    have hlc := (Finset.card_image_le (s := LL) (f := Val z)).trans (truncatedPoleFunctions_card_le L (-1) N)
    have hrc := (Finset.card_image_le (s := RR) (f := Val z)).trans (truncatedPoleFunctions_card_le R 1 N)
    dsimp only [l,r] at hcard
    dsimp only [T]
    omega
  have hprod : l'.card*r'.card ≤ T^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨k,f,hk,hf,hfd,hfD,hfT,hfL,hfR⟩ := hshear l' r'
    (hcount.trans (Nat.le_add_left _ _)) (hprod.trans (Nat.le_add_right _ _)) hcross
  let γ := barnesShearedGraph k f
  have hkM : |(k : ℝ)| ≤ (M : ℝ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hk
  have hExt (w : ℂ) (hw : w ∉ F) : e ≤ |w.re-f (barnesShearHeight k w)| := by
    have hAbs : B₀+1 < |w.re| := not_le.mp hw
    have hTri := abs_sub_le w.re (f (barnesShearHeight k w)) 0
    rw [sub_zero,sub_zero] at hTri
    linarith [hf (barnesShearHeight k w),he₁]
  have hLineL (w : ℂ) (hw : w ∈ LP z) :
      w ∈ barnesShearedLeft k f ∧ e ≤ |w.re-f (barnesShearHeight k w)| := by
    by_cases hW : w ∈ F
    · have hw' := hl (hLLcov z hz ⟨hw,hW⟩)
      have h := hL' w hw'
      change w.re < f (barnesShearHeight k w) ∧ _
      rw [hfL w hw']
      exact ⟨by linarith, by linarith [neg_le_abs (w.re-B₀)]⟩
    · have hl' : w.re < -B₀ := by
        by_contra! H
        apply hW
        change |w.re| ≤ B₀+1
        apply abs_le.mpr
        dsimp only [B₀] at H ⊢
        exact ⟨by linarith,by linarith [hLRe w hw]⟩
      exact ⟨hl'.trans_le (abs_le.mp (hf _)).1, hExt w hW⟩
  have hLineR (w : ℂ) (hw : w ∈ RP z) :
      w ∈ barnesShearedRight k f ∧ e ≤ |w.re-f (barnesShearHeight k w)| := by
    by_cases hW : w ∈ F
    · have hw' := hr (hRRcov z hz ⟨hw,hW⟩)
      have h := hR' w hw'
      change f (barnesShearHeight k w) < w.re ∧ _
      rw [hfR w hw']
      exact ⟨by linarith, by linarith [le_abs_self (w.re-(-B₀))]⟩
    · have hr' : B₀ < w.re := by
        by_contra! H
        apply hW
        change |w.re| ≤ B₀+1
        apply abs_le.mpr
        dsimp only [B₀] at H ⊢
        exact ⟨by linarith [hRRe w hw],by linarith⟩
      exact ⟨(abs_le.mp (hf _)).2.trans_lt hr', hExt w hW⟩
  have hLineE (w : ℂ) (hw : w ∈ barnesAvoidance q i) :
      e ≤ |w.re-f (barnesShearHeight k w)| := by
    by_cases h' : w ∈ F
    · rcases Finset.mem_union.mp (hH (hFinite.mem_toFinset.mpr ⟨hw,h'⟩)) with h' | h'
      · rw [hfL w h']
        linarith [hL' w h',neg_le_abs (w.re-B₀)]
      · rw [hfR w h']
        linarith [hR' w h',le_abs_self (w.re-(-B₀))]
    · exact hExt w h'
  refine ⟨γ,barnesShearedGraph_contDiff k hfd, ⟨_,_,barnesShearedGraph_separator k hfd ⟨B₀,hf⟩ hfT,
    fun w hw => (hLineL w hw).1,fun w hw => (hLineR w hw).1⟩, ?_, ?_, ?_⟩
  · intro w hw t
    have h : e ≤ |w.re-f (barnesShearHeight k w)| := by
      rcases hw with (hw|hw)|hw
      · exact (hLineL w hw).2
      · exact (hLineR w hw).2
      · exact hLineE w hw
    refine (?_ : η ≤ e/(1+D₀*(1+|(k : ℝ)|))).trans (barnesShearedGraph_clearance hfd hfD hD₀ h t)
    apply div_le_div_of_nonneg_left he.le (by positivity)
    gcongr
  · intro t
    have h := barnesShearedGraph_bounds (k := (k : ℝ)) hfd hf hfD t
    exact ⟨h.1.trans (le_max_left _ _),
      (h.2.1.trans (mul_le_mul_of_nonneg_right hkM hB₀.le)).trans (le_max_right _ _)⟩
  · intro t
    refine (barnesShearedGraph_bounds (k := (k : ℝ)) hfd hf hfD t).2.2.trans ?_
    dsimp only [D]
    gcongr

/-- A collection of locally valid slices can be chosen measurably with half the clearance
of the reference contours. -/
theorem exists_measurable_uniform_barnes_slices {d : ℕ} (q : BarnesParams (d+1)) (i : Fin (d+1))
    (S : Set ℂ) {η B D : ℝ} (hη : 0 < η)
    (hSlice : ∀ z ∈ S, ∃ γ, BarnesSliceBounds q i z η B D γ) :
    ∃ g g' : ℂ × ℝ → ℂ, Measurable g ∧ Measurable g' ∧
      ∀ z ∈ S, BarnesSliceBounds q i z (η/2) B D (fun t => g (z,t)) ∧
      ∀ t, g' (z,t) = deriv (fun r => g (z,r)) t := by
  classical
  by_cases hNonempty : S.Nonempty
  · letI : Nonempty S := hNonempty.to_subtype
    choose γ hγ using (fun z : S => hSlice z z.2)
    let U := fun z : S => Metric.ball (z : ℂ) (η/2)
    have hU (z : S) : IsOpen (U z) := Metric.isOpen_ball
    have hS : S ⊆ ⋃ z : S, U z := fun z hz =>
      mem_iUnion.mpr ⟨⟨z,hz⟩, Metric.mem_ball_self (by positivity)⟩
    obtain ⟨g,g',hg,hg',hs⟩ :=
      exists_measurable_barnes_slices U hU hS γ (fun z => (hγ z).smooth)
    refine ⟨g,g',hg,hg',fun z hz => ?_⟩
    obtain ⟨x,hx,hgEq,hg'Eq⟩ := hs z hz
    obtain ⟨l,r,hsep,hL,hR⟩ := (hγ x).separation
    have hD : dist z x < η/2 := hx
    have hE : dist z x < η := hD.trans (by linarith)
    obtain ⟨hLS,hRS,hgap⟩ :=
      barnesSlice_separator_stable q i hsep hL hR (hγ x).clearance hE
    rw [funext hgEq]
    exact ⟨⟨(hγ x).smooth, ⟨l,r,hsep,hLS,hRS⟩,
      fun w hw t => (by linarith : η/2 ≤ η-dist z x).trans (hgap w hw t),
      (hγ x).coordinates, (hγ x).jacobian⟩, hg'Eq⟩
  · exact ⟨fun _ => 0, fun _ => 0, measurable_const, measurable_const, fun z hz => (hNonempty ⟨z,hz⟩).elim⟩

end KPZJT
