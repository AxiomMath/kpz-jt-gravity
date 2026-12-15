import KPZJT.Proofs.SpectralBromwichTopology
import TauCeti.Analysis.Contour.Winding.Proximity
import TauCeti.Analysis.Contour.Winding.LocallyConstant
import TauCeti.Analysis.Contour.Curve.Integrability

noncomputable section

open Set MeasureTheory Filter
open scoped Interval Topology

namespace KPZJT

private def upperCorner (T R : ℝ) : ℂ := (R : ℂ)+Complex.I*(T : ℂ)

private def lowerCorner (T R : ℝ) : ℂ := (R : ℂ)-Complex.I*(T : ℂ)

private def closingEdge (x y : ℂ) (start t : ℝ) : ℂ :=
  (1-(t-start)) • x + (t-start) • y

private theorem closingEdge_contDiff (x y : ℂ) (start : ℝ) : ContDiff ℝ 1 (closingEdge x y start) := by
  unfold closingEdge
  fun_prop

@[simp] private theorem closingEdge_start (x y : ℂ) (start : ℝ) : closingEdge x y start start = x := by
  simp [closingEdge]

@[simp] private theorem closingEdge_end (x y : ℂ) (start : ℝ) : closingEdge x y start (start+1) = y := by
  simp [closingEdge]

private theorem closingEdge_re (x y : ℂ) (a t : ℝ) :
    (closingEdge x y a t).re = (1-(t-a))*x.re+(t-a)*y.re := by
  simp [closingEdge,Complex.real_smul,Complex.add_re,Complex.mul_re]

private theorem closingEdge_im (x y : ℂ) (a t : ℝ) :
    (closingEdge x y a t).im = (1-(t-a))*x.im+(t-a)*y.im := by
  simp [closingEdge,Complex.real_smul,Complex.add_im,Complex.mul_im]

/-- Close a truncated upward contour on a vertical line to its right. -/
def rightClosedBromwich (γ : ℝ → ℂ) (T R t : ℝ) : ℂ :=
  if t ≤ T then γ t
  else if t ≤ T+1 then closingEdge (γ T) (upperCorner T R) T t
  else if t ≤ T+2 then closingEdge (upperCorner T R) (lowerCorner T R) (T+1) t
  else closingEdge (lowerCorner T R) (γ (-T)) (T+2) t

theorem rightClosedBromwich_closed (γ : ℝ → ℂ) {T : ℝ} (hT : 0 < T) (R : ℝ) :
    rightClosedBromwich γ T R (-T) = rightClosedBromwich γ T R (T+3) := by
  have h₁ : -T ≤ T := by linarith
  have h₂ : ¬ T+3 ≤ T := by linarith
  have h₃ : ¬ T+3 ≤ T+1 := by linarith
  have h₄ : ¬ T+3 ≤ T+2 := by linarith
  rw [rightClosedBromwich,rightClosedBromwich,ite_eq_left h₁,ite_eq_right h₂,ite_eq_right h₃,ite_eq_right h₄,
    show T+3 = (T+2)+1 by ring, closingEdge_end]

theorem rightClosedBromwich_isPiecewiseC1On {γ : ℝ → ℂ} {l r : Set ℂ}
    (hγ : IsBromwichSeparator γ l r) {T : ℝ} (hT : 0 < T) (R : ℝ) :
    TauCeti.IsPiecewiseC1On (rightClosedBromwich γ T R) (-T) (T+3) := by
  let x := γ T
  let y := upperCorner T R
  let z := lowerCorner T R
  let w := γ (-T)
  have h₁ : TauCeti.IsPiecewiseC1On (closingEdge x y T) T (T+1) :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (closingEdge_contDiff ..).contDiffOn
  have h₂ : TauCeti.IsPiecewiseC1On (closingEdge y z (T+1)) (T+1) (T+2) :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (closingEdge_contDiff ..).contDiffOn
  have h₃ : TauCeti.IsPiecewiseC1On (closingEdge z w (T+2)) (T+2) (T+3) :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (closingEdge_contDiff ..).contDiffOn
  have h₂₃ := h₂.if_le h₃ (by linarith) (by linarith) (by
    rw [show T+2=(T+1)+1 by ring,closingEdge_end,closingEdge_start])
  have h₁₂₃ := h₁.if_le h₂₃ (by linarith) (by linarith) (by
    rw [ite_eq_left (show T+1≤T+2 by linarith),closingEdge_end,closingEdge_start])
  have h₀ := hγ.isPiecewiseC1On (show -T<T by linarith)
  exact h₀.if_le h₁₂₃ (by linarith) (by linarith) (by
    rw [ite_eq_left (show T≤T+1 by linarith),closingEdge_start])

private theorem rightClosedBromwich_segment_avoids_right {γ₀ γ₁ : ℝ → ℂ} {T R B : ℝ} {w : ℂ}
    (h₀ : ∀ s, (γ₀ s).re ≤ B) (h₁ : ∀ s, (γ₁ s).re ≤ B)
    (hTop₀ : (γ₀ T).im = T) (hTop₁ : (γ₁ T).im = T)
    (hBot₀ : (γ₀ (-T)).im = -T) (hBot₁ : (γ₁ (-T)).im = -T)
    (hw : B < w.re) (hi : |w.im| < T) (hR : w.re ≠ R) (s : ℝ) :
    w ∉ segment ℝ (rightClosedBromwich γ₀ T R s) (rightClosedBromwich γ₁ T R s) := by
  intro hz
  obtain ⟨a,b,ha,hb,hab,heq⟩ := hz
  rcases abs_lt.mp hi with ⟨hi₁,hi₂⟩
  by_cases hs₀ : s ≤ T
  · have hr := congrArg Complex.re heq
    simp only [rightClosedBromwich,ite_eq_left hs₀,Complex.add_re,Complex.real_smul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hr
    have hle := add_le_add (mul_le_mul_of_nonneg_left (h₀ s) ha) (mul_le_mul_of_nonneg_left (h₁ s) hb)
    rw [← add_mul,hab,one_mul,hr] at hle
    exact hw.not_ge hle
  by_cases hs₁ : s ≤ T+1
  · have hr := congrArg Complex.im heq
    simp only [rightClosedBromwich,ite_eq_right hs₀,ite_eq_left hs₁,Complex.add_im,Complex.real_smul,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,closingEdge_im,hTop₀,hTop₁,
      upperCorner,Complex.I_re,Complex.I_im,one_mul,zero_add] at hr
    have : a*((1-(s-T))*T+(s-T)*T)+b*((1-(s-T))*T+(s-T)*T) = T := by nlinarith
    linarith
  by_cases hs₂ : s ≤ T+2
  · have hr := congrArg Complex.re heq
    simp only [rightClosedBromwich,ite_eq_right hs₀,ite_eq_right hs₁,ite_eq_left hs₂,Complex.add_re,Complex.real_smul,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,closingEdge_re,
      upperCorner,lowerCorner,Complex.sub_re,Complex.I_re,mul_zero] at hr
    have : a*((1-(s-(T+1)))*R+(s-(T+1))*R)+b*((1-(s-(T+1)))*R+(s-(T+1))*R) = R := by
      calc
        _ = (a+b)*R := by ring
        _ = R := by rw [hab,one_mul]
    exact hR (hr.symm.trans this)
  · have hr := congrArg Complex.im heq
    simp only [rightClosedBromwich,ite_eq_right hs₀,ite_eq_right hs₁,ite_eq_right hs₂,Complex.add_im,Complex.real_smul,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,closingEdge_im,hBot₀,hBot₁,
      lowerCorner,Complex.sub_im,Complex.I_re,Complex.I_im,one_mul,zero_sub] at hr
    have : a*((1-(s-(T+2)))*(-T)+(s-(T+2))*(-T))+b*((1-(s-(T+2)))*(-T)+(s-(T+2))*(-T)) = -T := by nlinarith
    linarith

/-- Closing two separators on the same line gives equal indices to the right of
the strip containing both open contours, between their horizontal connectors. -/
theorem windingNumber_rightClosedBromwich_eq_right {γ₀ γ₁ : ℝ → ℂ} {l₀ r₀ l₁ r₁ : Set ℂ}
    (hγ₀ : IsBromwichSeparator γ₀ l₀ r₀) (hγ₁ : IsBromwichSeparator γ₁ l₁ r₁)
    {T R B : ℝ} (hT : 0 < T) (h₀ : ∀ s, (γ₀ s).re ≤ B) (h₁ : ∀ s, (γ₁ s).re ≤ B)
    (hTop₀ : (γ₀ T).im = T) (hTop₁ : (γ₁ T).im = T)
    (hBot₀ : (γ₀ (-T)).im = -T) (hBot₁ : (γ₁ (-T)).im = -T) {w : ℂ}
    (hw : B < w.re) (hi : |w.im| < T) (hR : w.re ≠ R) :
    TauCeti.Contour.windingNumber (rightClosedBromwich γ₀ T R) (-T) (T+3) w =
      TauCeti.Contour.windingNumber (rightClosedBromwich γ₁ T R) (-T) (T+3) w := by
  exact ((rightClosedBromwich_isPiecewiseC1On hγ₀ hT R).windingNumber_eq_of_notMem_segment
    (rightClosedBromwich_isPiecewiseC1On hγ₁ hT R) (rightClosedBromwich_closed _ hT _)
    (rightClosedBromwich_closed _ hT _) (fun s _ =>
      rightClosedBromwich_segment_avoids_right h₀ h₁ hTop₀ hTop₁ hBot₀ hBot₁ hw hi hR s)).symm

private theorem closingEdge_le_re {x y : ℂ} {B a t : ℝ} (hx : B ≤ x.re) (hy : B ≤ y.re)
    (ht : t ∈ Icc a (a+1)) : B ≤ (closingEdge x y a t).re := by
  rw [closingEdge_re]
  calc
    B = (1-(t-a))*B+(t-a)*B := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx (by linarith [ht.2]))
      (mul_le_mul_of_nonneg_left hy (by linarith [ht.1]))

private theorem rightClosedBromwich_le_re {γ : ℝ → ℂ} {T R B : ℝ} (hγ : ∀ s, B ≤ (γ s).re)
    (hR : B ≤ R) {t : ℝ} (ht : t ≤ T+3) : B ≤ (rightClosedBromwich γ T R t).re := by
  have hU : B ≤ (upperCorner T R).re := by simpa [upperCorner,Complex.add_re,Complex.mul_re] using hR
  have hL : B ≤ (lowerCorner T R).re := by simpa [lowerCorner,Complex.sub_re,Complex.mul_re] using hR
  by_cases h₀ : t ≤ T
  · simpa only [rightClosedBromwich,ite_eq_left h₀] using hγ t
  by_cases h₁ : t ≤ T+1
  · simpa only [rightClosedBromwich,ite_eq_right h₀,ite_eq_left h₁] using
      closingEdge_le_re (hγ T) hU ⟨le_of_not_ge h₀,h₁⟩
  by_cases h₂ : t ≤ T+2
  · simpa only [rightClosedBromwich,ite_eq_right h₀,ite_eq_right h₁,ite_eq_left h₂] using
      closingEdge_le_re hU hL ⟨le_of_not_ge h₁,by linarith⟩
  · simpa only [rightClosedBromwich,ite_eq_right h₀,ite_eq_right h₁,ite_eq_right h₂] using
      closingEdge_le_re hL (hγ (-T)) ⟨le_of_not_ge h₂,by linarith⟩

private theorem closingEdge_re_le {x y : ℂ} {B a t : ℝ} (hx : x.re ≤ B) (hy : y.re ≤ B)
    (ht : t ∈ Icc a (a+1)) : (closingEdge x y a t).re ≤ B := by
  rw [closingEdge_re]
  calc
    _ ≤ (1-(t-a))*B+(t-a)*B := add_le_add (mul_le_mul_of_nonneg_left hx (by linarith [ht.2]))
      (mul_le_mul_of_nonneg_left hy (by linarith [ht.1]))
    _ = B := by ring

private theorem rightClosedBromwich_re_le {γ : ℝ → ℂ} {T R : ℝ} (hγ : ∀ s, (γ s).re ≤ R)
    {t : ℝ} (ht : t ≤ T+3) : (rightClosedBromwich γ T R t).re ≤ R := by
  have hU : (upperCorner T R).re ≤ R := by simp [upperCorner,Complex.add_re,Complex.mul_re]
  have hL : (lowerCorner T R).re ≤ R := by simp [lowerCorner,Complex.sub_re,Complex.mul_re]
  by_cases h₀ : t ≤ T
  · simpa only [rightClosedBromwich,ite_eq_left h₀] using hγ t
  by_cases h₁ : t ≤ T+1
  · simpa only [rightClosedBromwich,ite_eq_right h₀,ite_eq_left h₁] using
      closingEdge_re_le (hγ T) hU ⟨le_of_not_ge h₀,h₁⟩
  by_cases h₂ : t ≤ T+2
  · simpa only [rightClosedBromwich,ite_eq_right h₀,ite_eq_right h₁,ite_eq_left h₂] using
      closingEdge_re_le hU hL ⟨le_of_not_ge h₁,by linarith⟩
  · simpa only [rightClosedBromwich,ite_eq_right h₀,ite_eq_right h₁,ite_eq_right h₂] using
      closingEdge_re_le hL (hγ (-T)) ⟨le_of_not_ge h₂,by linarith⟩

theorem rightClosedBromwich_re_mem {γ : ℝ → ℂ} {T R B : ℝ}
    (hγ : ∀ s, |(γ s).re| ≤ B) (hR : B ≤ R) {t : ℝ} (ht : t ≤ T+3) :
    (rightClosedBromwich γ T R t).re ∈ Icc (-B) R := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hγ 0)
  exact ⟨rightClosedBromwich_le_re (fun s => (abs_le.mp (hγ s)).1)
    ((neg_nonpos.mpr hB).trans (hB.trans hR)) ht,
    rightClosedBromwich_re_le (fun s => (abs_le.mp (hγ s)).2.trans hR) ht⟩

theorem windingNumber_rightClosedBromwich_eq_left {γ₀ γ₁ : ℝ → ℂ} {l₀ r₀ l₁ r₁ : Set ℂ}
    (hγ₀ : IsBromwichSeparator γ₀ l₀ r₀) (hγ₁ : IsBromwichSeparator γ₁ l₁ r₁)
    {T R B : ℝ} (hT : 0 < T) (h₀ : ∀ s, B ≤ (γ₀ s).re) (h₁ : ∀ s, B ≤ (γ₁ s).re)
    (hR : B ≤ R) {w : ℂ} (hw : w.re < B) :
    TauCeti.Contour.windingNumber (rightClosedBromwich γ₀ T R) (-T) (T+3) w =
      TauCeti.Contour.windingNumber (rightClosedBromwich γ₁ T R) (-T) (T+3) w := by
  symm
  apply (rightClosedBromwich_isPiecewiseC1On hγ₀ hT R).windingNumber_eq_of_notMem_segment
    (rightClosedBromwich_isPiecewiseC1On hγ₁ hT R) (rightClosedBromwich_closed _ hT _)
    (rightClosedBromwich_closed _ hT _)
  intro s hs hw'
  obtain ⟨a,b,ha,hb,hab,heq⟩ := hw'
  have hs' : s ≤ T+3 := by
    rw [uIcc_of_le (show -T≤T+3 by linarith)] at hs
    exact hs.2
  have hle := add_le_add (mul_le_mul_of_nonneg_left (rightClosedBromwich_le_re h₀ hR hs') ha)
    (mul_le_mul_of_nonneg_left (rightClosedBromwich_le_re h₁ hR hs') hb)
  have hr := congrArg Complex.re heq
  simp only [Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at hr
  rw [← add_mul,hab,one_mul,hr] at hle
  exact hw.not_ge hle

private theorem rightClosedBromwich_notMem_of_inner {γ : ℝ → ℂ} {T R : ℝ}
    (hTop : (γ T).im = T) (hBot : (γ (-T)).im = -T)
    {w : ℂ} (hγ : w ∉ range γ) (hi : |w.im| < T) (hR : w.re ≠ R) :
    w ∉ rightClosedBromwich γ T R '' uIcc (-T) (T+3) := by
  rintro ⟨s,_,heq⟩
  rcases abs_lt.mp hi with ⟨hleft,hright⟩
  by_cases h₀ : s ≤ T
  · exact hγ ⟨s,(ite_eq_left h₀).symm.trans heq⟩
  by_cases h₁ : s ≤ T+1
  · have h := congrArg Complex.im heq
    simp [rightClosedBromwich,h₀,h₁,closingEdge_im,upperCorner,hTop,Complex.add_im,Complex.mul_im] at h
    nlinarith
  by_cases h₂ : s ≤ T+2
  · have h := congrArg Complex.re heq
    simp [rightClosedBromwich,h₀,h₁,h₂,closingEdge_re,upperCorner,lowerCorner,Complex.add_re,Complex.sub_re,Complex.mul_re] at h
    apply hR
    linarith
  · have h := congrArg Complex.im heq
    simp [rightClosedBromwich,h₀,h₁,h₂,closingEdge_im,lowerCorner,hBot,Complex.sub_im,Complex.mul_im] at h
    nlinarith

/-- A path avoiding the unbounded separator and the three added edges preserves
the winding number of the truncated closure. -/
theorem windingNumber_rightClosedBromwich_eq_of_joinedIn {γ : ℝ → ℂ} {l r : Set ℂ}
    (hγ : IsBromwichSeparator γ l r) {T R : ℝ} (hT : 0 < T)
    (hTop : (γ T).im = T) (hBot : (γ (-T)).im = -T) {v w : ℂ}
    (h : JoinedIn {z | z ∉ range γ ∧ |z.im| < T ∧ z.re < R} v w) :
    TauCeti.Contour.windingNumber (rightClosedBromwich γ T R) (-T) (T+3) v =
      TauCeti.Contour.windingNumber (rightClosedBromwich γ T R) (-T) (T+3) w := by
  obtain ⟨p,hp⟩ := h
  have hsub : range p ⊆ (rightClosedBromwich γ T R '' uIcc (-T) (T+3))ᶜ := by
    rintro z ⟨t,rfl⟩
    exact rightClosedBromwich_notMem_of_inner hTop hBot (hp t).1 (hp t).2.1 (hp t).2.2.ne
  have hC : IsPreconnected (range p) := isPreconnected_range p.continuous
  have hv : v ∈ range p := ⟨0,p.source⟩
  have hw : w ∈ range p := ⟨1,p.target⟩
  exact ((rightClosedBromwich_isPiecewiseC1On hγ hT R).windingNumber_eq_of_mem_connectedComponentIn
    (rightClosedBromwich_closed γ hT R) (hC.subset_connectedComponentIn hv hsub hw)).symm

theorem rightClosedBromwich_avoids {γ : ℝ → ℂ} {T R : ℝ}
    (hTop : (γ T).im = T) (hBot : (γ (-T)).im = -T)
    {S : Set ℂ} (hγ : Disjoint (range γ) S) (hIm : ∀ w ∈ S, |w.im| < T)
    (hR : ∀ w ∈ S, w.re ≠ R) : ∀ t ∈ uIcc (-T) (T+3), rightClosedBromwich γ T R t ∉ S := by
  intro t ht hw
  have hn : rightClosedBromwich γ T R t ∉ range γ := fun h => (Set.disjoint_left.mp hγ h hw)
  exact rightClosedBromwich_notMem_of_inner hTop hBot hn (hIm _ hw) (hR _ hw) ⟨t,ht,rfl⟩

private theorem intervalIntegral_deriv_smul_congr {γ η : ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b) (he : EqOn γ η (Icc a b)) (f : ℂ → ℂ) :
    (∫ t in a..b, deriv γ t • f (γ t)) = ∫ t in a..b, deriv η t • f (η t) := by
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have h : γ =ᶠ[𝓝 t] η := Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2)
    (fun _ hx => he (Ioo_subset_Icc_self hx))
  change deriv γ t • f (γ t) = deriv η t • f (η t)
  rw [h.deriv_eq,he (Ioo_subset_Icc_self ht)]

private theorem rightClosedBromwich_upper_eqOn (γ : ℝ → ℂ) (T R : ℝ) :
    EqOn (rightClosedBromwich γ T R) (closingEdge (γ T) (upperCorner T R) T) (Icc T (T+1)) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht₁
  · simp [rightClosedBromwich]
  · rw [rightClosedBromwich,ite_eq_right ht₁.not_ge,ite_eq_left ht.2]

private theorem rightClosedBromwich_vertical_eqOn (γ : ℝ → ℂ) (T R : ℝ) :
    EqOn (rightClosedBromwich γ T R) (closingEdge (upperCorner T R) (lowerCorner T R) (T+1))
      (Icc (T+1) (T+2)) := by
  intro t ht
  rw [rightClosedBromwich,ite_eq_right (by linarith [ht.1] : ¬ t ≤ T)]
  rcases ht.1.eq_or_lt with rfl | ht₁
  · simp
  · rw [ite_eq_right ht₁.not_ge,ite_eq_left ht.2]

private theorem rightClosedBromwich_lower_eqOn (γ : ℝ → ℂ) (T R : ℝ) :
    EqOn (rightClosedBromwich γ T R) (closingEdge (lowerCorner T R) (γ (-T)) (T+2))
      (Icc (T+2) (T+3)) := by
  intro t ht
  rw [rightClosedBromwich,ite_eq_right (by linarith [ht.1] : ¬ t ≤ T),
    ite_eq_right (by linarith [ht.1] : ¬ t ≤ T+1)]
  rcases ht.1.eq_or_lt with rfl | ht₁
  · rw [ite_eq_left le_rfl, show T+2=(T+1)+1 by ring,closingEdge_end]
    simp
  · rw [ite_eq_right ht₁.not_ge]

/-- The two horizontal terms introduced by the closure. -/
def rightClosingHorizontalIntegral (f : ℂ → ℂ) (γ : ℝ → ℂ) (T R : ℝ) : ℂ :=
  (∫ t in T..T+1, deriv (closingEdge (γ T) (upperCorner T R) T) t • f (closingEdge (γ T) (upperCorner T R) T t)) +
    ∫ t in T+2..T+3, deriv (closingEdge (lowerCorner T R) (γ (-T)) (T+2)) t •
      f (closingEdge (lowerCorner T R) (γ (-T)) (T+2) t)

private def rightClosingVerticalIntegral (f : ℂ → ℂ) (T R : ℝ) : ℂ :=
  ∫ t in T+1..T+2, deriv (closingEdge (upperCorner T R) (lowerCorner T R) (T+1)) t •
    f (closingEdge (upperCorner T R) (lowerCorner T R) (T+1) t)

private theorem rightClosedBromwich_integral_split {f : ℂ → ℂ} {γ : ℝ → ℂ} {T R : ℝ}
    (hT : 0 < T) (hInt : IntervalIntegrable (fun t => deriv (rightClosedBromwich γ T R) t •
      f (rightClosedBromwich γ T R t)) volume (-T) (T+3)) :
    (∫ t in -T..T+3, deriv (rightClosedBromwich γ T R) t • f (rightClosedBromwich γ T R t)) =
    (∫ t in -T..T, deriv γ t • f (γ t)) + rightClosingHorizontalIntegral f γ T R +
      rightClosingVerticalIntegral f T R := by
  let G := fun t => deriv (rightClosedBromwich γ T R) t • f (rightClosedBromwich γ T R t)
  have hI {a b : ℝ} (ha : -T ≤ a) (hab : a ≤ b) (hb : b ≤ T+3) :
      IntervalIntegrable G volume a b := hInt.mono_set (by
    rw [uIcc_of_le hab,uIcc_of_le (show -T≤T+3 by linarith)]
    exact Icc_subset_Icc ha hb)
  change (∫ t in -T..T+3, G t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI le_rfl (by linarith : -T≤T+2) (by linarith))
    (hI (by linarith) (by linarith : T+2≤T+3) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (hI le_rfl (by linarith : -T≤T+1) (by linarith))
    (hI (by linarith) (by linarith : T+1≤T+2) (by linarith)),
    ← intervalIntegral.integral_add_adjacent_intervals (hI le_rfl (by linarith : -T≤T) (by linarith))
    (hI (by linarith) (by linarith : T≤T+1) (by linarith))]
  unfold G rightClosingHorizontalIntegral rightClosingVerticalIntegral
  rw [intervalIntegral_deriv_smul_congr (γ := rightClosedBromwich γ T R) (η := γ)
      (by linarith : -T≤T) (fun t ht => ite_eq_left ht.2),
    intervalIntegral_deriv_smul_congr (by linarith) (rightClosedBromwich_upper_eqOn γ T R),
    intervalIntegral_deriv_smul_congr (by linarith) (rightClosedBromwich_vertical_eqOn γ T R),
    intervalIntegral_deriv_smul_congr (by linarith) (rightClosedBromwich_lower_eqOn γ T R)]
  abel

theorem intervalIntegral_eq_of_rightClosedBromwich_integral_eq {f : ℂ → ℂ} {γ₀ γ₁ : ℝ → ℂ} {T R : ℝ}
    (hT : 0 < T) (hInt₀ : IntervalIntegrable (fun t => deriv (rightClosedBromwich γ₀ T R) t •
      f (rightClosedBromwich γ₀ T R t)) volume (-T) (T+3))
    (hInt₁ : IntervalIntegrable (fun t => deriv (rightClosedBromwich γ₁ T R) t •
      f (rightClosedBromwich γ₁ T R t)) volume (-T) (T+3))
    (h : (∫ t in -T..T+3, deriv (rightClosedBromwich γ₀ T R) t • f (rightClosedBromwich γ₀ T R t)) =
      ∫ t in -T..T+3, deriv (rightClosedBromwich γ₁ T R) t • f (rightClosedBromwich γ₁ T R t)) :
    (∫ t in -T..T, deriv γ₀ t • f (γ₀ t)) + rightClosingHorizontalIntegral f γ₀ T R =
      (∫ t in -T..T, deriv γ₁ t • f (γ₁ t)) + rightClosingHorizontalIntegral f γ₁ T R := by
  rw [rightClosedBromwich_integral_split hT hInt₀,rightClosedBromwich_integral_split hT hInt₁] at h
  exact add_right_cancel h

private theorem deriv_closingEdge (x y : ℂ) (a t : ℝ) : deriv (closingEdge x y a) t = y-x := by
  have he : closingEdge x y a = fun s => x+(s-a) • (y-x) := by
    funext s
    simp only [closingEdge,sub_smul,one_smul,smul_sub]
    abel
  rw [he]
  simpa only [one_smul,id_eq] using ((((hasDerivAt_id t).sub_const a).smul_const (y-x)).const_add x).deriv

private theorem norm_rightClosingHorizontalIntegral_le {f : ℂ → ℂ} {γ : ℝ → ℂ} {T R B ε : ℝ}
    (hT : 0 < T) (hR : B ≤ R) (hγ : ∀ s, |(γ s).re| ≤ B)
    (hTop : (γ T).im = T) (hBot : (γ (-T)).im = -T)
    (hf : ∀ z, |z.re| ≤ R → |z.im| = T → ‖f z‖ ≤ ε) :
    ‖rightClosingHorizontalIntegral f γ T R‖ ≤ 2*(R+B)*ε := by
  let U := closingEdge (γ T) (upperCorner T R) T
  let L := closingEdge (lowerCorner T R) (γ (-T)) (T+2)
  have hU : ‖upperCorner T R-γ T‖ ≤ R+B := by
    have hEq : upperCorner T R-γ T = ((R-(γ T).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [upperCorner,Complex.sub_re,Complex.sub_im,Complex.add_re,
        Complex.add_im,Complex.mul_im,Complex.mul_re,hTop]
    rw [hEq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ((abs_le.mp (hγ T)).2.trans hR))]
    linarith [(abs_le.mp (hγ T)).1]
  have hL : ‖γ (-T)-lowerCorner T R‖ ≤ R+B := by
    have hEq : γ (-T)-lowerCorner T R = ((-(R-(γ (-T)).re) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [lowerCorner,Complex.sub_re,Complex.sub_im,Complex.mul_im,Complex.mul_re,hBot]
    rw [hEq,Complex.norm_real,Real.norm_eq_abs,abs_neg,
      abs_of_nonneg (sub_nonneg.mpr ((abs_le.mp (hγ (-T))).2.trans hR))]
    linarith [(abs_le.mp (hγ (-T))).1]
  have hD {u : ℂ} (hR' : u.re ∈ Icc (-B) R) (hI : |u.im| = T) :=
    hf u (abs_le.mpr ⟨(neg_le_neg hR).trans hR'.1,hR'.2⟩) hI
  have hUpper : ‖∫ t in T..T+1, deriv U t • f (U t)‖ ≤ (R+B)*ε := by
    have hB : 0 ≤ B := (abs_nonneg _).trans (hγ 0)
    have hC : 0 ≤ R+B := add_nonneg (hB.trans hR) hB
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := T) (b := T+1)
      (C := (R+B)*ε) (f := fun t => deriv U t • f (U t)) ?_
    · simpa [show T+1-T = 1 by ring] using h
    · intro t ht
      have hle : T ≤ T+1 := by linarith
      rw [uIoc_of_le hle] at ht
      have ht' : t ∈ Icc T (T+1) := Ioc_subset_Icc_self ht
      have htI : |(U t).im| = T := by
        have hCorner : (upperCorner T R).im = T := by simp [upperCorner,Complex.add_im,Complex.mul_im]
        unfold U
        rw [closingEdge_im,hTop,hCorner]
        rw [show (1-(t-T))*T+(t-T)*T = T by ring,abs_of_pos hT]
      have htR : (U t).re ∈ Icc (-B) R := by
        unfold U
        rw [← rightClosedBromwich_upper_eqOn γ T R ht']
        exact rightClosedBromwich_re_mem hγ hR (by linarith [ht.2])
      rw [norm_smul,show deriv U t = _ from deriv_closingEdge ..]
      exact mul_le_mul hU (hD htR htI) (norm_nonneg _) hC
  have hLower : ‖∫ t in T+2..T+3, deriv L t • f (L t)‖ ≤ (R+B)*ε := by
    have hB : 0 ≤ B := (abs_nonneg _).trans (hγ 0)
    have hC : 0 ≤ R+B := add_nonneg (hB.trans hR) hB
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := T+2) (b := T+3)
      (C := (R+B)*ε) (f := fun t => deriv L t • f (L t)) ?_
    · simpa [show T+3-(T+2) = 1 by ring] using h
    · intro t ht
      have hle : T+2 ≤ T+3 := by linarith
      rw [uIoc_of_le hle] at ht
      have ht' : t ∈ Icc (T+2) (T+3) := Ioc_subset_Icc_self ht
      have htI : |(L t).im| = T := by
        have hCorner : (lowerCorner T R).im = -T := by simp [lowerCorner,Complex.sub_im,Complex.mul_im]
        unfold L
        rw [closingEdge_im,hBot,hCorner]
        rw [show (1-(t-(T+2)))*(-T)+(t-(T+2))*(-T) = -T by ring,abs_neg,abs_of_pos hT]
      have htR : (L t).re ∈ Icc (-B) R := by
        unfold L
        rw [← rightClosedBromwich_lower_eqOn γ T R ht']
        exact rightClosedBromwich_re_mem hγ hR ht.2
      rw [norm_smul,show deriv L t = _ from deriv_closingEdge ..]
      exact mul_le_mul hL (hD htR htI) (norm_nonneg _) hC
  exact (norm_add_le _ _).trans ((add_le_add hUpper hLower).trans_eq (by ring))

/-- Uniform decay on horizontal lines forces the two horizontal connector integrals to vanish. -/
theorem tendsto_rightClosingHorizontalIntegral {f : ℂ → ℂ} {γ : ℝ → ℂ} {l r : Set ℂ}
    (hγ : IsBromwichSeparator γ l r) {R B : ℝ} (hR : B ≤ R) (hB : ∀ s, |(γ s).re| ≤ B)
    (hf : ∀ ε > 0, ∀ᶠ T : ℝ in atTop, ∀ z, |z.re| ≤ R → |z.im| = T → ‖f z‖ ≤ ε) :
    Tendsto (fun T => rightClosingHorizontalIntegral f γ T R) atTop (𝓝 0) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  let C := 2*(R+B)
  have hC : 0 ≤ C := by dsimp only [C]; linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨T₀,hT₀,x,y,hx,hy⟩ := hγ.verticalTails
  filter_upwards [eventually_ge_atTop T₀, hf (ε / (C+1)) (by positivity)] with T hT hFT
  have hTop : (γ T).im = T := by rw [hy _ hT]; simp [Complex.mul_im]
  have hBot : (γ (-T)).im = -T := by rw [hx _ (neg_le_neg hT)]; simp [Complex.mul_im]
  rw [dist_zero_right]
  refine (norm_rightClosingHorizontalIntegral_le (hT₀.trans_le hT) hR hB hTop hBot hFT).trans_lt ?_
  change C*(ε/(C+1)) < ε
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity : 0 < C+1)]
  linarith

end KPZJT
