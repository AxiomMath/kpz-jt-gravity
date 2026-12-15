module

public import KPZJT.Defs.SpectralBarnes
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv

public section

open Set MeasureTheory Finset Filter
open scoped Topology BigOperators

namespace KPZJT

/-- Height in oblique coordinates. The shear makes the heights of a finite configuration distinct. -/
def barnesShearHeight (k : ℝ) (z : ℂ) : ℝ := z.im + k*z.re

/-- A graph in oblique coordinates. It agrees with the imaginary axis wherever the profile vanishes. -/
@[expose] noncomputable def barnesShearedGraph (k : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℂ :=
  (f t : ℂ) + Complex.I * ((t - k*f t : ℝ) : ℂ)

@[expose] def barnesShearedLeft (k : ℝ) (f : ℝ → ℝ) : Set ℂ := {z | z.re < f (barnesShearHeight k z)}

@[expose] def barnesShearedRight (k : ℝ) (f : ℝ → ℝ) : Set ℂ := {z | f (barnesShearHeight k z) < z.re}

private theorem shearedGraph_re (k : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    (barnesShearedGraph k f t).re = f t := by
  simp [barnesShearedGraph, Complex.mul_re]

private theorem shearedGraph_im (k : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    (barnesShearedGraph k f t).im = t-k*f t := by
  simp [barnesShearedGraph, Complex.mul_im]

theorem shearHeight_shearedGraph (k : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    barnesShearHeight k (barnesShearedGraph k f t) = t := by
  rw [barnesShearHeight, shearedGraph_re, shearedGraph_im, sub_add_cancel]

theorem range_barnesShearedGraph (k : ℝ) (f : ℝ → ℝ) :
    range (barnesShearedGraph k f) = {z | z.re = f (barnesShearHeight k z)} := by
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    rw [mem_ofPred_eq, shearedGraph_re, shearHeight_shearedGraph]
  · intro h
    change z.re = f (barnesShearHeight k z) at h
    refine ⟨barnesShearHeight k z, ?_⟩
    apply Complex.ext
    · rw [shearedGraph_re, ← h]
    · rw [shearedGraph_im, ← h, barnesShearHeight, add_sub_cancel_right]

private noncomputable def liftShearedGraph (k : ℝ) (f : ℝ → ℝ) (v : ℝ × ℝ) : ℂ :=
  ((f v.2 + v.1 : ℝ) : ℂ) +
    Complex.I * ((v.2-k*(f v.2+v.1) : ℝ) : ℂ)

private theorem liftShearedGraph_re (k : ℝ) (f : ℝ → ℝ) (v : ℝ × ℝ) :
    (liftShearedGraph k f v).re = f v.2 + v.1 := by
  simp [liftShearedGraph, Complex.mul_re]

private theorem liftShearedGraph_im (k : ℝ) (f : ℝ → ℝ) (v : ℝ × ℝ) :
    (liftShearedGraph k f v).im = v.2-k*(f v.2+v.1) := by
  simp [liftShearedGraph, Complex.mul_im]

private theorem liftShearedGraph_height (k : ℝ) (f : ℝ → ℝ) (v : ℝ × ℝ) :
    barnesShearHeight k (liftShearedGraph k f v) = v.2 := by
  rw [barnesShearHeight, liftShearedGraph_re, liftShearedGraph_im, sub_add_cancel]

private theorem liftShearedGraph_image (k : ℝ) (f : ℝ → ℝ) (s : Set ℝ) :
    liftShearedGraph k f '' (s ×ˢ univ) = {z | z.re-f (barnesShearHeight k z) ∈ s} := by
  ext z
  constructor
  · rintro ⟨v,hv,rfl⟩
    rw [mem_ofPred_eq, liftShearedGraph_re, liftShearedGraph_height, add_sub_cancel_left]
    exact hv.1
  · intro hz
    let v := (z.re-f (barnesShearHeight k z), barnesShearHeight k z)
    refine ⟨v, ⟨hz, mem_univ _⟩, ?_⟩
    apply Complex.ext
    · rw [liftShearedGraph_re]
      dsimp [v]
      ring
    · rw [liftShearedGraph_im]
      dsimp [v, barnesShearHeight]
      ring

theorem barnesShearedLeft_preconnected (k : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    IsPreconnected (barnesShearedLeft k f) := by
  have h := (convex_Iio (0 : ℝ)).isPreconnected.prod (isPreconnected_univ : IsPreconnected (univ : Set ℝ))
  have hc : Continuous (liftShearedGraph k f) := by unfold liftShearedGraph; fun_prop
  have H := h.image _ hc.continuousOn
  rw [liftShearedGraph_image] at H
  convert H using 1
  ext z
  exact (sub_neg).symm

theorem barnesShearedRight_preconnected (k : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    IsPreconnected (barnesShearedRight k f) := by
  have h := (convex_Ioi (0 : ℝ)).isPreconnected.prod (isPreconnected_univ : IsPreconnected (univ : Set ℝ))
  have hc : Continuous (liftShearedGraph k f) := by unfold liftShearedGraph; fun_prop
  have H := h.image _ hc.continuousOn
  rw [liftShearedGraph_image] at H
  convert H using 1
  ext z
  exact sub_pos.symm

private theorem barnes_oblique_components {k : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    barnesShearedLeft k f ∪ barnesShearedRight k f = (range (barnesShearedGraph k f))ᶜ ∧
      Disjoint (barnesShearedLeft k f) (barnesShearedRight k f) ∧
      (∃ z ∈ barnesShearedLeft k f,
        barnesShearedLeft k f = connectedComponentIn (range (barnesShearedGraph k f))ᶜ z) ∧
      ∃ z ∈ barnesShearedRight k f,
        barnesShearedRight k f = connectedComponentIn (range (barnesShearedGraph k f))ᶜ z := by
  let l := barnesShearedLeft k f
  let r := barnesShearedRight k f
  let U := (range (barnesShearedGraph k f))ᶜ
  have hcf : Continuous (fun z => f (barnesShearHeight k z)) := hf.comp (by unfold barnesShearHeight; fun_prop)
  have hL : IsOpen l := isOpen_lt Complex.continuous_re hcf
  have hR : IsOpen r := isOpen_lt hcf Complex.continuous_re
  have hD : Disjoint l r := Set.disjoint_left.2 fun z hl hr =>
    lt_asymm (show z.re < f (barnesShearHeight k z) from hl)
      (show f (barnesShearHeight k z) < z.re from hr)
  have hU : l ∪ r = U := by
    unfold U
    rw [range_barnesShearedGraph]
    ext z
    change z.re < f (barnesShearHeight k z) ∨ f (barnesShearHeight k z) < z.re ↔
      z.re ≠ f (barnesShearHeight k z)
    exact ne_iff_lt_or_gt.symm
  let zₗ := liftShearedGraph k f (-1,0)
  let zᵣ := liftShearedGraph k f (1,0)
  have hml : zₗ ∈ l := by
    change zₗ.re < f (barnesShearHeight k zₗ)
    dsimp [zₗ]
    rw [liftShearedGraph_re, liftShearedGraph_height]
    linarith
  have hmr : zᵣ ∈ r := by
    change f (barnesShearHeight k zᵣ) < zᵣ.re
    dsimp [zᵣ]
    rw [liftShearedGraph_re, liftShearedGraph_height]
    linarith
  have hls : l ⊆ U := hU ▸ subset_union_left
  have hrs : r ⊆ U := hU ▸ subset_union_right
  refine ⟨hU,hD,⟨zₗ,hml,?_⟩,⟨zᵣ,hmr,?_⟩⟩
  · refine ((barnesShearedLeft_preconnected k hf).subset_connectedComponentIn hml hls).antisymm ?_
    have H := (isPreconnected_connectedComponentIn (x := zₗ) (F := U)).subset_or_subset hL hR hD
      (hU ▸ connectedComponentIn_subset U zₗ)
    exact H.resolve_right fun h => (Set.disjoint_left.1 hD hml) (h (mem_connectedComponentIn (hls hml)))
  · refine ((barnesShearedRight_preconnected k hf).subset_connectedComponentIn hmr hrs).antisymm ?_
    have H := (isPreconnected_connectedComponentIn (x := zᵣ) (F := U)).subset_or_subset hL hR hD
      (hU ▸ connectedComponentIn_subset U zᵣ)
    exact H.resolve_left fun h => (Set.disjoint_left.1 hD
      (h (mem_connectedComponentIn (hrs hmr)))) hmr

theorem barnesShearedGraph_separator (k : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hb : ∃ B, ∀ t, |f t| ≤ B)
    (ht : ∃ T > 0, ∀ t, T ≤ |t| → f t = 0) :
    IsBromwichSeparator (barnesShearedGraph k f) (barnesShearedLeft k f) (barnesShearedRight k f) := by
  have hc : ContDiff ℝ 1 (barnesShearedGraph k f) := by
    unfold barnesShearedGraph
    have h₁ := Complex.ofRealCLM.contDiff.comp hf
    have h₂ : ContDiff ℝ 1 (fun t : ℝ => t - k*f t) := contDiff_id.sub (contDiff_const.mul hf)
    exact h₁.add (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h₂))
  refine ⟨hc.continuous, ?_, ?_, ?_, barnes_oblique_components hf.continuous, ?_⟩
  · intro s t h
    simpa only [shearHeight_shearedGraph] using congrArg (barnesShearHeight k) h
  · intro a b _
    exact ⟨∅, fun _ _ _ _ _ _ _ _ => hc.contDiffOn⟩
  · obtain ⟨T,hT,h⟩ := ht
    refine ⟨T,hT,0,0,fun t h' => ?_,fun t h' => ?_⟩
    · have hh : T ≤ |t| := by
        rw [abs_of_nonpos (by linarith)]
        linarith
      simp [barnesShearedGraph, h t hh]
    · simp [barnesShearedGraph, h t (h'.trans (le_abs_self _))]
  · obtain ⟨B,hB⟩ := hb
    refine ⟨⟨-B, fun y hy => ?_⟩, ⟨B, fun y hy => ?_⟩⟩
    · change y < f (barnesShearHeight k (y : ℂ))
      exact hy.trans_le (abs_le.mp (hB _)).1
    · change f (barnesShearHeight k (y : ℂ)) < y
      exact (abs_le.mp (hB _)).2.trans_lt hy

private theorem barnes_bad_shears_subsingleton (M : ℕ) {z w : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hzw : δ ≤ dist z w) {j k : ℕ} (hj : j ≤ M)
    (hj' : |barnesShearHeight j z-barnesShearHeight j w| < δ/(4*((M : ℝ)+1)))
    (hk' : |barnesShearHeight k z-barnesShearHeight k w| < δ/(4*((M : ℝ)+1))) :
    j = k := by
  let x := z.re-w.re
  let y := z.im-w.im
  let e := δ/(4*((M : ℝ)+1))
  have he : 0 < e := by dsimp [e]; positivity
  have he' : e*(4*((M : ℝ)+1)) = δ := div_mul_cancel₀ _ (by positivity)
  have hJ : |y+(j : ℝ)*x| < e := by
    convert hj' using 2
    dsimp [barnesShearHeight,x,y]
    ring
  have hK : |y+(k : ℝ)*x| < e := by
    convert hk' using 2
    dsimp [barnesShearHeight,x,y]
    ring
  by_contra hne
  have hDiff : (1 : ℝ) ≤ |(j : ℝ)-(k : ℝ)| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hh : (j : ℝ)+1 ≤ (k : ℝ) := by exact_mod_cast (show j+1 ≤ k by omega)
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hh : (k : ℝ)+1 ≤ (j : ℝ) := by exact_mod_cast (show k+1 ≤ j by omega)
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hx : |x| < 2*e := by
    have H := abs_sub (y+(j : ℝ)*x) (y+(k : ℝ)*x)
    rw [show y+(j : ℝ)*x-(y+(k : ℝ)*x) = ((j : ℝ)-k)*x by ring, abs_mul] at H
    have hI := mul_le_mul_of_nonneg_right hDiff (abs_nonneg x)
    linarith
  have hy : |y| ≤ |y+(j : ℝ)*x|+(j : ℝ)*|x| := by
    have H := abs_sub (y+(j : ℝ)*x) ((j : ℝ)*x)
    rw [add_sub_cancel_right, abs_mul] at H
    simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)] using H
  have hSum : dist z w ≤ |x|+|y| := by
    simpa only [dist_eq_norm, x, y, Complex.sub_re, Complex.sub_im] using
      Complex.norm_le_abs_re_add_abs_im (z-w)
  have hNum : (j : ℝ)*|x| ≤ (M : ℝ)*(2*e) :=
    mul_le_mul (by exact_mod_cast hj) hx.le (abs_nonneg _) (Nat.cast_nonneg _)
  have hMe : 0 ≤ (M : ℝ)*e := by positivity
  nlinarith only [hzw,hSum,hx,hy,hJ,hNum,he',hMe,he]

/-- Separated sets of labelled poles have a bounded integer shear with quantitative
separation of heights for each pair with different labels. -/
theorem exists_barnesShearHeight_margin (left right : Finset ℂ) (M : ℕ)
    (hM : left.card*right.card ≤ M) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ z ∈ left, ∀ w ∈ right, δ ≤ dist z w) :
    ∃ k : ℕ, k ≤ M ∧ ∀ z ∈ left, ∀ w ∈ right,
      δ/(4*((M : ℝ)+1)) ≤ |barnesShearHeight k z-barnesShearHeight k w| := by
  classical
  let K := Finset.range (M+1)
  let e := δ/(4*((M : ℝ)+1))
  let bad := fun v : ℂ × ℂ => K.filter
    (fun k : ℕ => |barnesShearHeight k v.1-barnesShearHeight k v.2| < e)
  let S := left ×ˢ right
  have hbad : ∀ v ∈ S, (bad v).card ≤ 1 := by
    intro v hv
    have hV := Finset.mem_product.mp hv
    rw [Finset.card_le_one]
    intro j hj k hk
    have hJ := Finset.mem_filter.mp hj
    have hK := Finset.mem_filter.mp hk
    exact barnes_bad_shears_subsingleton M hδ (hsep _ hV.1 _ hV.2)
      (by simpa [K] using hJ.1) hJ.2 hK.2
  have hB : (S.biUnion bad).card ≤ M := by
    refine (Finset.card_biUnion_le_card_mul S bad 1 hbad).trans ?_
    simpa [S] using hM
  have hNot : ¬ K ⊆ S.biUnion bad := by
    intro h
    have hCard := (Finset.card_le_card h).trans hB
    simp [K] at hCard
  obtain ⟨k,hk,hk'⟩ := Finset.not_subset.mp hNot
  refine ⟨k, by simpa [K] using hk, fun z hz w hw => le_of_not_gt ?_⟩
  intro h
  exact hk' (Finset.mem_biUnion.mpr ⟨(z,w), Finset.mem_product.mpr ⟨hz,hw⟩,
    Finset.mem_filter.mpr ⟨hk,h⟩⟩)

private noncomputable def barnesBump (ρ x : ℝ) : ℝ :=
  Real.smoothTransition (1-(x/ρ)^2)

private theorem barnesBump_range (ρ x : ℝ) : 0 ≤ barnesBump ρ x ∧ barnesBump ρ x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem barnesBump_zero {ρ x : ℝ} (hρ : 0 < ρ) (hx : ρ ≤ |x|) :
    barnesBump ρ x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have h : 1 ≤ |x/ρ| := by
    rwa [abs_div, abs_of_pos hρ, le_div_iff₀ hρ, one_mul]
  have hsq := pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) h 2
  rw [one_pow, sq_abs] at hsq
  linarith

private theorem barnesBump_contDiff (ρ : ℝ) : ContDiff ℝ 1 (barnesBump ρ) := by
  exact Real.smoothTransition.contDiff.comp
    (show ContDiff ℝ 1 (fun x : ℝ => 1-(x/ρ)^2) by fun_prop)

private theorem barnesBump_deriv_bdd {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖deriv (barnesBump ρ) x‖ ≤ C := by
  have hd := (barnesBump_contDiff ρ).continuous_deriv (by decide)
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hd.continuousOn : ContinuousOn (deriv (barnesBump ρ)) (Icc (-ρ) ρ))
  refine ⟨max 0 D,le_max_left _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc (-ρ) ρ
  · exact (hD x hx).trans (le_max_right _ _)
  · have hX : ρ < |x| := by
      by_contra! hh
      exact hx (abs_le.mp hh)
    have hX' : ∀ᶠ y : ℝ in 𝓝 x, ρ < |y| :=
      continuous_abs.continuousAt.eventually (lt_mem_nhds hX)
    have heq : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 x] barnesBump ρ :=
      hX'.mono fun y hy => (barnesBump_zero hρ hy.le).symm
    rw [← heq.deriv_eq, deriv_const, norm_zero]
    exact le_max_left _ _

private noncomputable def barnesBumpProduct (s : Finset ℂ) (k ρ t : ℝ) :=
  ∏ z ∈ s, (1-barnesBump ρ (t-barnesShearHeight k z))

private theorem barnesBumpProduct_range (s : Finset ℂ) (k ρ t : ℝ) :
    0 ≤ barnesBumpProduct s k ρ t ∧ barnesBumpProduct s k ρ t ≤ 1 := by
  exact ⟨Finset.prod_nonneg (fun z _ => sub_nonneg.mpr (barnesBump_range _ _).2),
    Finset.prod_le_one₀ (fun z _ => sub_nonneg.mpr (barnesBump_range _ _).2)
      (fun z _ => sub_le_self _ (barnesBump_range _ _).1)⟩

private theorem barnesBumpProduct_contDiff (s : Finset ℂ) (k ρ : ℝ) :
    ContDiff ℝ 1 (barnesBumpProduct s k ρ) := by
  unfold barnesBumpProduct
  exact contDiff_prod fun z _ => contDiff_const.sub ((barnesBump_contDiff ρ).comp
    (contDiff_id.sub contDiff_const))

private theorem barnesBumpProduct_deriv_bdd (s : Finset ℂ) (k ρ C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ x, ‖deriv (barnesBump ρ) x‖ ≤ C) (t : ℝ) :
    ‖deriv (barnesBumpProduct s k ρ) t‖ ≤ s.card*C := by
  classical
  have hD (z : ℂ) : HasDerivAt (fun r => 1-barnesBump ρ (r-barnesShearHeight k z))
      (-deriv (barnesBump ρ) (t-barnesShearHeight k z)) t := by
    have hd := (barnesBump_contDiff ρ).differentiable (by decide)
      (t-barnesShearHeight k z)
    change HasDerivAt ((fun _ : ℝ => (1 : ℝ)) -
      barnesBump ρ ∘ fun r => r-barnesShearHeight k z) _ t
    simpa only [id_eq, mul_one, zero_sub] using
      (hasDerivAt_const t (1 : ℝ)).sub
      (hd.hasDerivAt.comp t ((hasDerivAt_id t).sub_const (barnesShearHeight k z)))
  rw [show deriv (barnesBumpProduct s k ρ) t = _ from
    (HasDerivAt.fun_finsetProd (u := s) (fun z _ => hD z)).deriv]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => C) fun z _ => ?_).trans_eq (by simp))
  rw [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_neg]
  have hP := barnesBumpProduct_range (s.erase z) k ρ t
  change |barnesBumpProduct (s.erase z) k ρ t| *
    |deriv (barnesBump ρ) (t-barnesShearHeight k z)| ≤ C
  rw [abs_of_nonneg hP.1]
  exact (mul_le_mul hP.2 (by simpa only [Real.norm_eq_abs] using hb _) (abs_nonneg _) zero_le_one).trans_eq
    (one_mul _)

/-- A smooth graph can push finitely many left and right poles to opposite sides
with bounds depending on the number of poles and the cross-label separation. -/
theorem exists_barnesShearedGraph_of_separated_labels {B δ : ℝ}
    (hB : 0 ≤ B) (hδ : 0 < δ) (M : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ left right : Finset ℂ,
      left.card+right.card ≤ M → left.card*right.card ≤ M →
      (∀ z ∈ left, ∀ w ∈ right, δ ≤ dist z w) →
      ∃ k : ℕ, ∃ f : ℝ → ℝ, k ≤ M ∧ (∀ t, |f t| ≤ B) ∧ ContDiff ℝ 1 f ∧
        (∀ t, ‖deriv f t‖ ≤ D) ∧ (∃ T > 0, ∀ t, T ≤ |t| → f t = 0) ∧
        (∀ z ∈ left, f (barnesShearHeight k z) = B) ∧
        (∀ w ∈ right, f (barnesShearHeight k w) = -B) := by
  classical
  let ρ := δ/(4*((M : ℝ)+1))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨C,hC,hb⟩ := barnesBump_deriv_bdd hρ
  refine ⟨B*(M : ℝ)*C,by positivity, fun left right hs hp hsep => ?_⟩
  obtain ⟨k,hk,hcross⟩ := exists_barnesShearHeight_margin left right M hp hδ hsep
  let f := fun t => B*(barnesBumpProduct right k ρ t-barnesBumpProduct left k ρ t)
  have hl := barnesBumpProduct_contDiff left k ρ
  have hr := barnesBumpProduct_contDiff right k ρ
  refine ⟨k,f,hk,?_,contDiff_const.mul (hr.sub hl),?_,?_,?_,?_⟩
  · intro t
    have h := barnesBumpProduct_range left k ρ t
    have h' := barnesBumpProduct_range right k ρ t
    rw [show f t = _ from rfl, abs_mul, abs_of_nonneg hB]
    have he : |barnesBumpProduct right k ρ t-barnesBumpProduct left k ρ t| ≤ 1 :=
      abs_le.mpr ⟨by linarith [h.2,h'.1], by linarith [h.1,h'.2]⟩
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he hB
  · intro t
    have hL := (hl.differentiable (by decide) t).hasDerivAt
    have hR := (hr.differentiable (by decide) t).hasDerivAt
    rw [show deriv f t = _ from ((hR.sub hL).const_mul B).deriv, norm_mul,
      Real.norm_of_nonneg hB, mul_assoc B]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hB).trans
      (mul_le_mul_of_nonneg_left ?_ hB)
    have hsum := add_le_add (barnesBumpProduct_deriv_bdd right k ρ C hC hb t)
      (barnesBumpProduct_deriv_bdd left k ρ C hC hb t)
    have hc : ((right.card : ℝ)+(left.card : ℝ)) ≤ (M : ℝ) := by
      exact_mod_cast (add_comm left.card right.card ▸ hs)
    exact hsum.trans (by rw [← add_mul]; gcongr)
  · let T := ρ+1+∑ z ∈ left ∪ right, |barnesShearHeight k z|
    refine ⟨T,by dsimp [T]; positivity,fun t ht => ?_⟩
    have hzero z (hz : z ∈ left ∪ right) : barnesBump ρ (t-barnesShearHeight k z) = 0 := by
      have hsum := Finset.single_le_sum (f := fun z => |barnesShearHeight k z|)
        (fun z _ => abs_nonneg _) hz
      have hh := abs_add_le (t-barnesShearHeight k z) (barnesShearHeight k z)
      rw [sub_add_cancel] at hh
      apply barnesBump_zero hρ
      dsimp only [T] at ht
      linarith
    have hI (s : Finset ℂ) (hs' : s ⊆ left ∪ right) : barnesBumpProduct s k ρ t = 1 :=
      Finset.prod_eq_one (fun z hz => by rw [hzero z (hs' hz), sub_zero])
    simp [f, hI left Finset.subset_union_left, hI right Finset.subset_union_right]
  · intro z hz
    have h0 : barnesBumpProduct left k ρ (barnesShearHeight k z) = 0 := by
      apply Finset.prod_eq_zero hz
      simp [barnesBump]
    have h1 : barnesBumpProduct right k ρ (barnesShearHeight k z) = 1 :=
      Finset.prod_eq_one fun w hw => by rw [barnesBump_zero hρ (hcross z hz w hw), sub_zero]
    simp [f,h0,h1]
  · intro w hw
    have h0 : barnesBumpProduct right k ρ (barnesShearHeight k w) = 0 := by
      apply Finset.prod_eq_zero hw
      simp [barnesBump]
    have h1 : barnesBumpProduct left k ρ (barnesShearHeight k w) = 1 :=
      Finset.prod_eq_one fun z hz => by
        rw [barnesBump_zero hρ (by simpa only [abs_sub_comm] using hcross z hz w hw), sub_zero]
    simp [f,h0,h1]

private theorem re_difference_le_dist (z w : ℂ) : |z.re-w.re| ≤ dist z w := by
  simpa only [dist_eq_norm,Complex.sub_re] using Complex.abs_re_le_norm (z-w)

theorem barnesShearedGraph_contDiff (k : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (barnesShearedGraph k f) := by
  unfold barnesShearedGraph
  have h₁ := Complex.ofRealCLM.contDiff.comp hf
  have h₂ : ContDiff ℝ 1 (fun t : ℝ => t-k*f t) :=
    contDiff_id.sub (contDiff_const.mul hf)
  exact h₁.add (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h₂))

theorem barnesShearedGraph_bounds {k B D : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hB : ∀ t, |f t| ≤ B) (hD : ∀ t, ‖deriv f t‖ ≤ D) (t : ℝ) :
    |(barnesShearedGraph k f t).re| ≤ B ∧ |(barnesShearedGraph k f t).im-t| ≤ |k| * B ∧
      ‖deriv (barnesShearedGraph k f) t‖ ≤ 1+(1+|k|)*D := by
  refine ⟨by simpa only [shearedGraph_re] using hB t, ?_, ?_⟩
  · rw [shearedGraph_im, show t-k*f t-t = -(k*f t) by ring, abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
  · have hd := (hf.differentiable (by decide) t).hasDerivAt
    have h₂ : HasDerivAt (fun s : ℝ => s-k*f s) (1-k*deriv f t) t := by
      change HasDerivAt ((id : ℝ → ℝ) - fun y => k*f y) _ t
      exact (hasDerivAt_id t).sub (hd.const_mul k)
    rw [show deriv (barnesShearedGraph k f) t = _ from
      (hd.ofReal_comp.add (h₂.ofReal_comp.const_mul Complex.I)).deriv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real]
    have hp : ‖1-k*deriv f t‖ ≤ 1+|k| * ‖deriv f t‖ := by
      simpa only [norm_mul,norm_one,Real.norm_eq_abs] using norm_sub_le (1 : ℝ) (k*deriv f t)
    linarith [hD t, mul_le_mul_of_nonneg_left (hD t) (abs_nonneg k)]

theorem barnesShearedGraph_clearance {k D δ : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hD : ∀ t, ‖deriv f t‖ ≤ D) (hD₀ : 0 ≤ D)
    {z : ℂ} (hz : δ ≤ |z.re-f (barnesShearHeight k z)|) (t : ℝ) :
    δ/(1+D*(1+|k|)) ≤ dist z (barnesShearedGraph k f t) := by
  let w := barnesShearedGraph k f t
  have hre := re_difference_le_dist z w
  have him : |z.im-w.im| ≤ dist z w := by
    simpa only [dist_eq_norm,Complex.sub_im] using Complex.abs_im_le_norm (z-w)
  have hheight : |barnesShearHeight k z-t| ≤ (1+|k|)*dist z w := by
    rw [← shearHeight_shearedGraph k f t]
    change |barnesShearHeight k z-barnesShearHeight k w| ≤ _
    rw [show barnesShearHeight k z-barnesShearHeight k w =
      (z.im-w.im)+k*(z.re-w.re) by unfold barnesShearHeight; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,add_mul,one_mul]
    exact add_le_add him (mul_le_mul_of_nonneg_left hre (abs_nonneg _))
  have hLip := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := f) (fun x _ => hf.differentiable (by decide) x) (fun x _ => hD x)
    (mem_univ (barnesShearHeight k z)) (mem_univ t)
  have hlep : δ ≤ dist z w+D*((1+|k|)*dist z w) := by
    refine hz.trans ?_
    rw [show z.re-f (barnesShearHeight k z) = (z.re-w.re)+(f t-f (barnesShearHeight k z)) by
      dsimp only [w]; rw [shearedGraph_re]; ring]
    refine (abs_add_le _ _).trans (add_le_add hre ?_)
    rw [abs_sub_comm (barnesShearHeight k z) t] at hheight
    exact (by simpa only [Real.norm_eq_abs] using hLip :
      |f t-f (barnesShearHeight k z)| ≤ D*|t-barnesShearHeight k z|).trans
      (mul_le_mul_of_nonneg_left hheight hD₀)
  refine (div_le_iff₀ (show 0 < 1+D*(1+|k|) by positivity)).mpr ?_
  linear_combination hlep

/-- An unlabelled family of avoidance points can be assigned sides while preserving
uniform separation and a margin at the lateral edges of the strip. -/
theorem exists_barnes_labels_covering {B δ : ℝ} (hδ : 0 < δ) (hB : δ ≤ B)
    (left right extra : Finset ℂ)
    (hL : ∀ z ∈ left, z.re ≤ B-δ) (hR : ∀ w ∈ right, -B+δ ≤ w.re)
    (hcross : ∀ z ∈ left, ∀ w ∈ right, δ ≤ dist z w) :
    ∃ l r : Finset ℂ, left ⊆ l ∧ right ⊆ r ∧ extra ⊆ l ∪ r ∧
      l.card+r.card ≤ left.card+right.card+extra.card ∧
      (∀ z ∈ l, z.re ≤ B-δ/2^extra.card) ∧ (∀ w ∈ r, -B+δ/2^extra.card ≤ w.re) ∧
      (∀ z ∈ l, ∀ w ∈ r, δ/2^extra.card ≤ dist z w) := by
  classical
  induction extra using Finset.induction_on with
  | empty =>
    refine ⟨left,right,Finset.Subset.refl _,Finset.Subset.refl _,Finset.empty_subset _,?_,?_,?_,?_⟩
    · simp
    · simpa using hL
    · simpa using hR
    · simpa using hcross
  | insert v extra hv ih =>
    obtain ⟨l,r,hl,hr,he,hcard,hL',hR',hx⟩ := ih
    let a := δ/2^extra.card
    have ha : 0 < a := by dsimp [a]; positivity
    have haB : a ≤ B := by
      apply (le_of_eq (show a = δ/2^extra.card from rfl)).trans
      exact (div_le_self hδ.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans hB
    have hrw : δ/2^(insert v extra).card = a/2 := by
      rw [Finset.card_insert_of_notMem hv, pow_succ]
      dsimp [a]
      ring
    have hfL : ∀ z ∈ l, z.re ≤ B-a/2 := fun z hz => by linarith [hL' z hz]
    have hfR : ∀ w ∈ r, -B+a/2 ≤ w.re := fun w hw => by linarith [hR' w hw]
    have hfX : ∀ z ∈ l, ∀ w ∈ r, a/2 ≤ dist z w := fun z hz w hw => by linarith [hx z hz w hw]
    have chooseLeft (hvL : v.re ≤ B-a/2) (hvX : ∀ w ∈ r, a/2 ≤ dist v w) :
        ∃ l' r' : Finset ℂ, left ⊆ l' ∧ right ⊆ r' ∧ insert v extra ⊆ l' ∪ r' ∧
          l'.card+r'.card ≤ left.card+right.card+(insert v extra).card ∧
          (∀ z ∈ l', z.re ≤ B-δ/2^(insert v extra).card) ∧
          (∀ w ∈ r', -B+δ/2^(insert v extra).card ≤ w.re) ∧
          (∀ z ∈ l', ∀ w ∈ r', δ/2^(insert v extra).card ≤ dist z w) := by
      rw [hrw, Finset.card_insert_of_notMem hv]
      refine ⟨insert v l,r,hl.trans (Finset.subset_insert _ _),hr,?_,?_,?_,hfR,?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_insert_self _ _))
        · rcases Finset.mem_union.mp (he hz) with hz | hz
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_insert_of_mem hz))
          · exact Finset.mem_union.mpr (Or.inr hz)
      · have hc := Finset.card_insert_le v l
        omega
      · intro z hz
        exact (Finset.mem_insert.mp hz).elim (fun h => h ▸ hvL) (hfL z)
      · intro z hz w hw
        exact (Finset.mem_insert.mp hz).elim (fun h => h ▸ hvX w hw) (fun h => hfX z h w hw)
    have chooseRight (hvR : -B+a/2 ≤ v.re) (hvX : ∀ z ∈ l, a/2 ≤ dist z v) :
        ∃ l' r' : Finset ℂ, left ⊆ l' ∧ right ⊆ r' ∧ insert v extra ⊆ l' ∪ r' ∧
          l'.card+r'.card ≤ left.card+right.card+(insert v extra).card ∧
          (∀ z ∈ l', z.re ≤ B-δ/2^(insert v extra).card) ∧
          (∀ w ∈ r', -B+δ/2^(insert v extra).card ≤ w.re) ∧
          (∀ z ∈ l', ∀ w ∈ r', δ/2^(insert v extra).card ≤ dist z w) := by
      rw [hrw, Finset.card_insert_of_notMem hv]
      refine ⟨l,insert v r,hl,hr.trans (Finset.subset_insert _ _),?_,?_,hfL,?_,?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_self _ _))
        · rcases Finset.mem_union.mp (he hz) with hz | hz
          · exact Finset.mem_union.mpr (Or.inl hz)
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_of_mem hz))
      · have hc := Finset.card_insert_le v r
        omega
      · intro w hw
        exact (Finset.mem_insert.mp hw).elim (fun h => h ▸ hvR) (hfR w)
      · intro z hz w hw
        exact (Finset.mem_insert.mp hw).elim (fun h => h ▸ hvX z hz) (fun h => hfX z hz w h)
    by_cases hlv : v.re ≤ B-a/2
    · by_cases hrv : -B+a/2 ≤ v.re
      · by_cases hNear : ∃ z ∈ l, dist z v < a/2
        · obtain ⟨z,hz,hzv⟩ := hNear
          exact chooseLeft hlv fun w hw => by linarith [dist_triangle z v w,hx z hz w hw]
        · exact chooseRight hrv fun z hz => le_of_not_gt (fun h => hNear ⟨z,hz,h⟩)
      · exact chooseLeft hlv fun w hw => by
          linarith [hR' w hw, re_difference_le_dist w v, le_abs_self (w.re-v.re),dist_comm w v]
    · refine chooseRight (by linarith) fun z hz => ?_
      linarith [hL' z hz, re_difference_le_dist v z, le_abs_self (v.re-z.re),dist_comm z v]

private theorem exists_shearHeight_injective (s : Finset ℂ) :
    ∃ k : ℝ, Set.InjOn (barnesShearHeight k) s := by
  classical
  let g := fun a : ℂ × ℂ => (a.2.im-a.1.im)/(a.1.re-a.2.re)
  let t := (s ×ˢ s).image g
  obtain ⟨k, _, hk⟩ := (Set.infinite_univ : (univ : Set ℝ).Infinite).exists_notMem_finset t
  refine ⟨k, fun z hz w hw h => ?_⟩
  by_cases hr : z.re = w.re
  · apply Complex.ext hr
    simp only [barnesShearHeight, hr, add_right_cancel_iff] at h
    exact h
  · exfalso
    apply hk
    apply Finset.mem_image.mpr
    refine ⟨(z,w), Finset.mem_product.mpr ⟨hz,hw⟩, ?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr hr)).mpr
    dsimp [g, barnesShearHeight] at *
    nlinarith

private theorem finite_shearHeight_separated {s : Finset ℂ} {k : ℝ}
    (hk : Set.InjOn (barnesShearHeight k) s) :
    ∃ δ > 0, ∀ z ∈ s, ∀ w ∈ s, z ≠ w →
      2*δ ≤ |barnesShearHeight k z-barnesShearHeight k w| := by
  classical
  let t := (s ×ˢ s).filter (fun v => v.1 ≠ v.2)
  let d := fun v : ℂ × ℂ => |barnesShearHeight k v.1-barnesShearHeight k v.2|
  by_cases h : t.Nonempty
  · obtain ⟨v,hv,hvmin⟩ := t.exists_min_image d h
    have hv' := Finset.mem_filter.mp hv
    have hvs := Finset.mem_product.mp hv'.1
    have hp : 0 < d v := abs_pos.mpr (sub_ne_zero.mpr (fun h => hv'.2 (hk hvs.1 hvs.2 h)))
    refine ⟨d v/2, by positivity, fun z hz w hw hzw => ?_⟩
    have hm := hvmin (z,w) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz,hw⟩, hzw⟩)
    dsimp [d] at hm ⊢
    linarith
  · refine ⟨1, zero_lt_one, fun z hz w hw hzw => ?_⟩
    exact False.elim (h ⟨(z,w), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz,hw⟩, hzw⟩⟩)

/-- A finite set of prescribed contour positions can be interpolated at distinct
oblique heights, while keeping the separator inside a specified vertical strip. -/
theorem exists_barnesShearedGraph_interpolation (s : Finset ℂ) (c : ℂ → ℝ) (A : ℝ)
    (hA : 0 ≤ A) (hc : ∀ z ∈ s, |c z| ≤ A) :
    ∃ k : ℝ, ∃ f : ℝ → ℝ, (∀ t, |f t| ≤ A) ∧
      ContDiff ℝ 1 f ∧ (∃ T > 0, ∀ t, T ≤ |t| → f t = 0) ∧
      ∀ z ∈ s, f (barnesShearHeight k z) = c z := by
  classical
  obtain ⟨k,hk⟩ := exists_shearHeight_injective s
  obtain ⟨δ,hδ,hδ'⟩ := finite_shearHeight_separated hk
  let b := fun z t => Real.smoothTransition (1-((t-barnesShearHeight k z)/δ)^2)
  let f := fun t => ∑ z ∈ s, c z * b z t
  have hb (z : ℂ) (t : ℝ) : 0 ≤ b z t ∧ b z t ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hzero (z : ℂ) (t : ℝ) (h : δ ≤ |t-barnesShearHeight k z|) :
      b z t = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    have H : 1 ≤ |(t-barnesShearHeight k z)/δ| := by
      rw [abs_div, abs_of_pos hδ, le_div_iff₀ hδ, one_mul]
      exact h
    have H' := pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) H 2
    rw [one_pow, sq_abs] at H'
    linarith
  have hone (z : ℂ) : b z (barnesShearHeight k z) = 1 := by
    simp [b]
  have hc₁ (z : ℂ) : ContDiff ℝ 1 (b z) := by
    have hh : ContDiff ℝ 1 (fun t : ℝ => 1-((t-barnesShearHeight k z)/δ)^2) := by fun_prop
    exact Real.smoothTransition.contDiff.comp hh
  refine ⟨k,f,?_,?_,?_,?_⟩
  · intro t
    by_cases h : ∃ z ∈ s, |t-barnesShearHeight k z| < δ
    · obtain ⟨z,hz,hz'⟩ := h
      have hz₀ (w : ℂ) (hw : w ∈ s) (hne : w ≠ z) : b w t = 0 := by
        have h := abs_sub_le (barnesShearHeight k w) t (barnesShearHeight k z)
        rw [abs_sub_comm (barnesShearHeight k w) t] at h
        exact hzero w t (by linarith [hδ' w hw z hz hne])
      dsimp only [f]
      rw [Finset.sum_eq_single_of_mem z hz (fun w hw hne => by simp [hz₀ w hw hne]),
        abs_mul, abs_of_nonneg (hb z t).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hb z t).2).trans (hc z hz)
    · have hf : f t = 0 := Finset.sum_eq_zero (fun z hz => by
        rw [hzero z t (le_of_not_gt (fun h' => h ⟨z,hz,h'⟩)), mul_zero])
      simpa [hf] using hA
  · exact ContDiff.sum (fun z _ => contDiff_const.mul (hc₁ z))
  · let T := δ + 1 + ∑ z ∈ s, |barnesShearHeight k z|
    refine ⟨T, by dsimp [T]; positivity, fun t ht => ?_⟩
    apply Finset.sum_eq_zero
    intro z hz
    have hh := abs_sub_le t (barnesShearHeight k z) 0
    rw [sub_zero, sub_zero] at hh
    have hsum := Finset.single_le_sum (f := fun z => |barnesShearHeight k z|)
      (fun z _ => abs_nonneg _) hz
    rw [hzero z t (by dsimp [T] at ht; linarith), mul_zero]
  · intro z hz
    dsimp only [f]
    rw [Finset.sum_eq_single_of_mem z hz (fun w hw hne => ?_), hone, mul_one]
    rw [hzero w _ (by linarith [hδ' z hz w hw hne.symm]), mul_zero]

/-- Fixed pole configurations only require interpolation inside the strip containing
the two tails. Opposite labels and the avoidance set are kept off the curve. -/
theorem exists_barnesShearedGraph_of_finite_strip
    (L R H : Set ℂ) (B : ℝ) (hB : 0 < B)
    (hL : ∀ z ∈ L, z.re < B) (hR : ∀ z ∈ R, -B < z.re)
    (hD : Disjoint L R) (hfinite : ((L ∪ R ∪ H) ∩ {z | |z.re| ≤ B}).Finite) :
    ∃ k : ℝ, ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧
      IsBromwichSeparator (barnesShearedGraph k f) (barnesShearedLeft k f) (barnesShearedRight k f) ∧
      L ⊆ barnesShearedLeft k f ∧ R ⊆ barnesShearedRight k f ∧ Disjoint (range (barnesShearedGraph k f)) H := by
  classical
  let s := hfinite.toFinset
  let c := fun z : ℂ => if z ∈ L then B else if z ∈ R then -B else if z.re = 0 then B else 0
  have hc (z : ℂ) (_ : z ∈ s) : |c z| ≤ B := by
    dsimp only [c]
    split_ifs <;> simp [abs_of_pos hB, hB.le]
  obtain ⟨k,f,hf,hf',ht,hinterp⟩ := exists_barnesShearedGraph_interpolation s c B hB.le hc
  have hs (z : ℂ) (h₁ : z ∈ L ∪ R ∪ H) (h₂ : |z.re| ≤ B) : z ∈ s := hfinite.mem_toFinset.mpr ⟨h₁,h₂⟩
  have hLs : L ⊆ barnesShearedLeft k f := by
    intro z hz
    change z.re < f (barnesShearHeight k z)
    by_cases h : |z.re| ≤ B
    · rw [hinterp z (hs z (Or.inl (Or.inl hz)) h)]
      simpa [c, hz] using hL z hz
    · have hh : z.re < -B := by
        have H := hL z hz
        by_contra! h'
        exact h (abs_le.mpr ⟨h',H.le⟩)
      exact hh.trans_le (abs_le.mp (hf _)).1
  have hRs : R ⊆ barnesShearedRight k f := by
    intro z hz
    change f (barnesShearHeight k z) < z.re
    by_cases h : |z.re| ≤ B
    · have hn : z ∉ L := fun hl => (Set.disjoint_left.mp hD hl hz)
      rw [hinterp z (hs z (Or.inl (Or.inr hz)) h)]
      simpa [c, hn, hz] using hR z hz
    · have hh : B < z.re := by
        have H := hR z hz
        by_contra! h'
        exact h (abs_le.mpr ⟨H.le,h'⟩)
      exact (abs_le.mp (hf _)).2.trans_lt hh
  refine ⟨k,f,hf',barnesShearedGraph_separator k hf' ⟨B,hf⟩ ht,hLs,hRs,?_⟩
  apply Set.disjoint_left.mpr
  intro z hz hH
  rw [range_barnesShearedGraph, mem_ofPred_eq] at hz
  have hh := hf (barnesShearHeight k z)
  rw [← hz] at hh
  rw [hinterp z (hs z (Or.inr hH) hh)] at hz
  dsimp only [c] at hz
  split_ifs at hz with h₁ h₂ h₃
  · exact (hL z h₁).ne hz
  · exact (hR z h₂).ne hz.symm
  · exact hB.ne' (hz.symm.trans h₃)
  · exact h₃ hz

end KPZJT
