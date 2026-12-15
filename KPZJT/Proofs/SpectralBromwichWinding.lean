import KPZJT.Proofs.SpectralBromwichClosure

noncomputable section

open Set Filter

namespace KPZJT

private theorem joinedIn_eventually_norm_le {S : Set ℂ} {v w : ℂ} (h : JoinedIn S v w) :
    ∀ᶠ M : ℝ in atTop, JoinedIn {z | z ∈ S ∧ ‖z‖ ≤ M} v w := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨R,hR⟩ := (isCompact_range p.continuous).exists_bound_of_continuousOn continuousOn_id
  filter_upwards [eventually_ge_atTop R] with M hM
  exact ⟨p,fun t => ⟨hp t,(hR (p t) (mem_range_self t)).trans hM⟩⟩

theorem eventually_separator_end_heights {γ : ℝ → ℂ} {l r : Set ℂ}
    (hγ : IsBromwichSeparator γ l r) : ∀ᶠ T : ℝ in atTop, (γ T).im = T ∧ (γ (-T)).im = -T := by
  obtain ⟨T,hT,x,y,hx,hy⟩ := hγ.verticalTails
  filter_upwards [eventually_ge_atTop T] with s hs
  rw [hy s hs,hx (-s) (neg_le_neg hs)]
  simp [Complex.mul_im]

private theorem notMem_separator_of_mem_side {γ : ℝ → ℂ} {l r : Set ℂ}
    (hγ : IsBromwichSeparator γ l r) {z : ℂ} (hz : z ∈ l ∪ r) : z ∉ range γ := by
  change z ∈ (range γ)ᶜ
  rw [← hγ.components.1]
  exact hz

/-- Truncated closures of separators give the same winding number at each of
their common left and right poles. The closure line must miss the poles, and it
can be chosen independently of the truncation height. -/
theorem eventually_windingNumber_rightClosedBromwich_eq_on {γ₀ γ₁ : ℝ → ℂ} {l₀ r₀ l₁ r₁ : Set ℂ}
    (hγ₀ : IsBromwichSeparator γ₀ l₀ r₀) (hγ₁ : IsBromwichSeparator γ₁ l₁ r₁)
    {S : Set ℂ} {B A : ℝ} (h₀ : ∀ s, |(γ₀ s).re| ≤ B) (h₁ : ∀ s, |(γ₁ s).re| ≤ B)
    (hIm : ∀ w ∈ S, |w.im| ≤ A) (hFinite : (S ∩ {w | |w.re| ≤ B}).Finite)
    (hSides : ∀ w ∈ S, (w ∈ l₀ ∧ w ∈ l₁) ∨ (w ∈ r₀ ∧ w ∈ r₁)) :
    ∃ R₀ : ℝ, B ≤ R₀ ∧ ∀ R : ℝ, R₀ < R → (∀ w ∈ S, w.re ≠ R) →
      ∀ᶠ T : ℝ in atTop, 0 < T ∧ ∀ w ∈ S,
        TauCeti.Contour.windingNumber (rightClosedBromwich γ₀ T R) (-T) (T+3) w =
          TauCeti.Contour.windingNumber (rightClosedBromwich γ₁ T R) (-T) (T+3) w := by
  classical
  let C := S ∩ {w | |w.re| ≤ B}
  let : Finite C := hFinite.to_subtype
  obtain ⟨⟨a₀,ha₀⟩,⟨b₀,hb₀⟩⟩ := hγ₀.realTails
  obtain ⟨⟨a₁,ha₁⟩,⟨b₁,hb₁⟩⟩ := hγ₁.realTails
  let a := min (min a₀ a₁) (-B)-1
  let b := max (max b₀ b₁) B+1
  have ha : a < -B := (sub_lt_self _ zero_lt_one).trans_le (min_le_right ..)
  have hb : B < b := (le_max_right ..).trans_lt (lt_add_one _)
  have ha0 : (a : ℂ) ∈ l₀ := ha₀ a ((sub_lt_self _ zero_lt_one).trans_le ((min_le_left ..).trans (min_le_left ..)))
  have ha1 : (a : ℂ) ∈ l₁ := ha₁ a ((sub_lt_self _ zero_lt_one).trans_le ((min_le_left ..).trans (min_le_right ..)))
  have hb0 : (b : ℂ) ∈ r₀ := hb₀ b (((le_max_left ..).trans (le_max_left ..)).trans_lt (lt_add_one _))
  have hb1 : (b : ℂ) ∈ r₁ := hb₁ b (((le_max_right ..).trans (le_max_left ..)).trans_lt (lt_add_one _))
  let ref (w : C) : ℂ := if w.val ∈ l₀ then (a : ℂ) else (b : ℂ)
  have hPath (w : C) : ∀ᶠ M : ℝ in atTop,
      JoinedIn {z | z ∉ range γ₀ ∧ ‖z‖ ≤ M} w.val (ref w) ∧
      JoinedIn {z | z ∉ range γ₁ ∧ ‖z‖ ≤ M} w.val (ref w) := by
    rcases hSides w.val w.property.1 with h | h
    · rw [show ref w = (a : ℂ) by simp [ref,h.1]]
      refine ((joinedIn_eventually_norm_le (hγ₀.isPathConnected_left.joinedIn _ h.1 _ ha0)).and
        (joinedIn_eventually_norm_le (hγ₁.isPathConnected_left.joinedIn _ h.2 _ ha1))).mono ?_
      exact fun M h => ⟨h.1.mono (fun _ hz => ⟨notMem_separator_of_mem_side hγ₀ (Or.inl hz.1),hz.2⟩),
        h.2.mono (fun _ hz => ⟨notMem_separator_of_mem_side hγ₁ (Or.inl hz.1),hz.2⟩)⟩
    · have hn : w.val ∉ l₀ := fun hl => Set.disjoint_left.mp hγ₀.components.2.1 hl h.1
      rw [show ref w = (b : ℂ) by simp [ref,hn]]
      refine ((joinedIn_eventually_norm_le (hγ₀.isPathConnected_right.joinedIn _ h.1 _ hb0)).and
        (joinedIn_eventually_norm_le (hγ₁.isPathConnected_right.joinedIn _ h.2 _ hb1))).mono ?_
      exact fun M h => ⟨h.1.mono (fun _ hz => ⟨notMem_separator_of_mem_side hγ₀ (Or.inr hz.1),hz.2⟩),
        h.2.mono (fun _ hz => ⟨notMem_separator_of_mem_side hγ₁ (Or.inr hz.1),hz.2⟩)⟩
  obtain ⟨M,hM⟩ := (Filter.eventually_all.mpr hPath).exists
  refine ⟨max B (max M b),le_max_left ..,fun R hR hRS => ?_⟩
  have hRM : M < R := ((le_max_left ..).trans (le_max_right ..)).trans_lt hR
  have hRB : B ≤ R := (le_max_left ..).trans hR.le
  have hRb : b < R := ((le_max_right ..).trans (le_max_right ..)).trans_lt hR
  filter_upwards [eventually_gt_atTop (max 0 (max M A)), eventually_separator_end_heights hγ₀,
    eventually_separator_end_heights hγ₁] with T hT hT₀ hT₁
  have hT0 : 0 < T := (le_max_left ..).trans_lt hT
  have hTM : M < T := ((le_max_left ..).trans (le_max_right ..)).trans_lt hT
  have hTA : A < T := ((le_max_right ..).trans (le_max_right ..)).trans_lt hT
  have hB : 0 ≤ B := (abs_nonneg _).trans (h₀ 0)
  have hLeft {z : ℂ} (hz : z.re < -B) := windingNumber_rightClosedBromwich_eq_left hγ₀ hγ₁ hT0
    (R := R) (fun s => (abs_le.mp (h₀ s)).1) (fun s => (abs_le.mp (h₁ s)).1)
      ((neg_nonpos.mpr hB).trans (hB.trans hRB)) hz
  have hRight {z : ℂ} (hz : B < z.re) (hi : |z.im| < T) (hr : z.re ≠ R) :=
    windingNumber_rightClosedBromwich_eq_right hγ₀ hγ₁ hT0 (fun s => (abs_le.mp (h₀ s)).2)
      (fun s => (abs_le.mp (h₁ s)).2) hT₀.1 hT₁.1 hT₀.2 hT₁.2 hz hi hr
  refine ⟨hT0,fun w hw => ?_⟩
  by_cases hwl : w.re < -B
  · exact hLeft hwl
  by_cases hwr : B < w.re
  · exact hRight hwr ((hIm w hw).trans_lt hTA) (hRS w hw)
  let cw : C := ⟨w,hw,abs_le.mpr ⟨le_of_not_gt hwl,le_of_not_gt hwr⟩⟩
  have hbdd (z : ℂ) (hz : ‖z‖ ≤ M) : |z.im| < T ∧ z.re < R :=
    ⟨(Complex.abs_im_le_norm z).trans_lt (hz.trans_lt hTM),
      ((le_abs_self _).trans (Complex.abs_re_le_norm z)).trans_lt (hz.trans_lt hRM)⟩
  have H₀ := windingNumber_rightClosedBromwich_eq_of_joinedIn hγ₀ hT0 hT₀.1 hT₀.2
    ((hM cw).1.mono fun _ h => ⟨h.1,hbdd _ h.2⟩)
  have H₁ := windingNumber_rightClosedBromwich_eq_of_joinedIn hγ₁ hT0 hT₁.1 hT₁.2
    ((hM cw).2.mono fun _ h => ⟨h.1,hbdd _ h.2⟩)
  refine H₀.trans ((?_ : _ = _).trans H₁.symm)
  by_cases hr : w ∈ l₀
  · rw [show ref cw = (a : ℂ) by simp [ref,cw,hr]]
    exact hLeft (by simpa using ha)
  · rw [show ref cw = (b : ℂ) by simp [ref,cw,hr]]
    exact hRight (by simpa using hb) (by simpa using hT0) (by simpa using hRb.ne)

end KPZJT
