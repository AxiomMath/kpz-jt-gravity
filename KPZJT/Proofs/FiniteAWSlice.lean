import KPZJT.Proofs.FiniteAWBumps
import KPZJT.Proofs.FiniteAWSeparator
import TauCeti.Analysis.Contour.Winding.Number.Scale
import Mathlib.Topology.Algebra.Module.Cardinality

open Set
open scoped Topology

namespace KPZJT

private theorem exists_aw_injective_real_projection {S : Set ℂ} (hS : S.Countable) :
    ∃ c : ℂ, c ≠ 0 ∧ InjOn (fun z : ℂ => (c * z).re) S := by
  let slopes := (fun p : ℂ × ℂ => (p.2.re - p.1.re) / (p.1.im - p.2.im)) '' (S ×ˢ S)
  have hslopes : slopes.Countable := (hS.prod hS).image _
  obtain ⟨slope, hslope⟩ : ∃ slope : ℝ, slope ∉ slopes := by
    by_contra! h
    exact not_countable_univ (hslopes.mono (fun x _ => h x))
  let c : ℂ := 1 - (slope : ℂ) * Complex.I
  have hc : ∀ z : ℂ, (c * z).re = z.re + slope * z.im := by
    intro z
    simp [c, Complex.mul_re, Complex.mul_im]
  refine ⟨c, ?_, ?_⟩
  · intro h
    have he := hc 1
    simp [h] at he
  · intro z hz w hw h
    change (c * z).re = (c * w).re at h
    rw [hc, hc] at h
    by_cases he : z.im = w.im
    · exact Complex.ext (by linarith [congrArg (slope * ·) he]) he
    · exfalso
      refine hslope ⟨(z,w), ⟨hz,hw⟩, ?_⟩
      apply (div_eq_iff (sub_ne_zero.mpr he)).2
      linarith

private theorem awInv_re (L H : ℝ) (f : ℝ → ℝ) (z : ℂ) :
    (awEllipseShearInv L H f z).re = z.re / L := by simp [awEllipseShearInv]

private theorem awInv_im (L H : ℝ) (f : ℝ → ℝ) (z : ℂ) :
    (awEllipseShearInv L H f z).im = (z.im - f z.re) / H := by
  simp [awEllipseShearInv]

private theorem awInv_norm_of_zero {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ} {z : ℂ}
    (hf : f z.re = 0) : ‖awEllipseShearInv R R f z‖ = ‖z‖ / R := by
  rw [show awEllipseShearInv R R f z = z / (R : ℂ) by
    apply Complex.ext
    · rw [awInv_re, Complex.div_ofReal_re]
    · rw [awInv_im, hf, sub_zero, Complex.div_ofReal_im]]
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]

private theorem awInv_norm_of_center {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ} {z : ℂ}
    (hf : f z.re = z.im) : ‖awEllipseShearInv R R f z‖ = |z.re| / R := by
  rw [show awEllipseShearInv R R f z = ((z.re / R : ℝ) : ℂ) by
    apply Complex.ext
    · rw [awInv_re, Complex.ofReal_re]
    · rw [awInv_im, hf, sub_self, zero_div, Complex.ofReal_im]]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hR]

private theorem exists_aw_shear_separator (I E V : Set ℂ)
    (h₀ : 0 ∈ I) (hIE : Disjoint I E)
    (hproj : InjOn Complex.re (I ∪ E ∪ V))
    (hI : ∃ A : ℝ, ∀ z ∈ I, ‖z‖ ≤ A)
    (hE : ∃ ε > 0, ∀ z ∈ E, ε ≤ ‖z‖)
    (hfin : ∀ r M : ℝ, 0 < r → {z ∈ I ∪ E ∪ V | r ≤ ‖z‖ ∧ ‖z‖ ≤ M}.Finite) :
    ∃ (R : ℝ) (f : ℝ → ℝ), 0 < R ∧ ContDiff ℝ 1 f ∧
      (∀ z ∈ I, ‖awEllipseShearInv R R f z‖ < 1) ∧
      (∀ z ∈ E, 1 < ‖awEllipseShearInv R R f z‖) ∧
      (∀ z ∈ V, ‖awEllipseShearInv R R f z‖ ≠ 1) ∧
      (∀ z, 2*(2*R+1) < ‖z‖ → 1 < ‖awEllipseShearInv R R f z‖) := by
  classical
  obtain ⟨A,hA⟩ := hI
  obtain ⟨ε,hε,hE⟩ := hE
  let R := max A 1 + 1
  have hRpos : 0 < R := by dsimp [R]; linarith [le_max_right A (1 : ℝ)]
  have hAR : A < R := by dsimp [R]; linarith [le_max_left A (1 : ℝ)]
  let K := 2*R+1
  let ε' := min ε R
  have hε' : 0 < ε' := lt_min hε hRpos
  let F := {z ∈ I ∪ E ∪ V | ε' ≤ ‖z‖ ∧ ‖z‖ ≤ 2*K}
  have hFfin : F.Finite := hfin ε' (2*K) hε'
  let F' := insert (1 : ℝ) (hFfin.toFinset.image (fun z => |z.re|))
  have hF' : F'.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let r := F'.min' hF' / 2
  have hr : 0 < r := by
    apply div_pos _ (by norm_num)
    have hm : F'.min' hF' ∈ F' := Finset.min'_mem _ _
    rcases Finset.mem_insert.mp hm with he | he
    · rw [he]; norm_num
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp he
    obtain ⟨hz,hzε,_⟩ := hFfin.mem_toFinset.mp hz
    rw [← he]
    apply abs_pos.mpr
    intro h
    have hzero : z = 0 := hproj hz (Or.inl (Or.inl h₀)) (by simpa using h)
    simp only [hzero,norm_zero] at hzε
    exact hε'.not_ge hzε
  have hrF {z : ℂ} (hz : z ∈ F) : r < |z.re| := by
    have hm : F'.min' hF' ≤ |z.re| :=
      Finset.min'_le _ _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨z,hFfin.mem_toFinset.mpr hz,rfl⟩))
    dsimp only [r] at hr ⊢
    linarith
  let F'' := {z ∈ I ∪ E ∪ V | r < |z.re| ∧ ‖z‖ ≤ 2*K}
  have hF'' : F''.Finite := (hfin r (2*K) hr).subset fun z hz =>
    ⟨hz.1,hz.2.1.le.trans (Complex.abs_re_le_norm z),hz.2.2⟩
  let s := hF''.toFinset.image Complex.re
  have hsp (x : ℝ) (hx : x ∈ s) : ∃ z ∈ F'', z.re = x := by
    simpa only [s, Finset.mem_image, hF''.mem_toFinset] using hx
  let v' (z : ℂ) : ℝ :=
    if z ∈ I ∨ ‖z‖ < ε' then z.im else if 0 ≤ z.im then -(R+1) else R+1
  let v (x : ℝ) : ℝ := if hx : x ∈ s then v' (hsp x hx).choose else 0
  have hv (x : ℝ) (hx : x ∈ s) : |v x| ≤ R+1 := by
    dsimp only [v]
    rw [dite_eq_left hx]
    let z := (hsp x hx).choose
    change |v' z| ≤ R+1
    unfold v'
    split_ifs with hh hsign
    · exact (Complex.abs_im_le_norm z).trans (hh.elim
        (fun hi => (hA z hi).trans (by linarith))
        (fun hsmall => hsmall.le.trans ((min_le_right _ _).trans (by linarith))))
    · rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ R+1)]
    · rw [abs_of_nonneg (by positivity : 0 ≤ R+1)]
  obtain ⟨f,hf,hfv,hf₀,hfB⟩ := exists_smooth_bounded_interpolant s v (by positivity) (fun x hx => by
    obtain ⟨z,hz,rfl⟩ := hsp x hx
    exact hz.2.1) hv
  have hzv (z : ℂ) (hz : z ∈ F'') : f z.re = v' z := by
    have hx : z.re ∈ s := Finset.mem_image.mpr ⟨z,hF''.mem_toFinset.mpr hz,rfl⟩
    rw [hfv _ hx]
    dsimp only [v]
    rw [dite_eq_left hx]
    congr 1
    exact hproj (hsp z.re hx).choose_spec.1.1 hz.1 (hsp z.re hx).choose_spec.2
  have houtR (z : ℂ) (hz : R < |z.re|) : 1 < ‖awEllipseShearInv R R f z‖ := by
    refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
    rw [awInv_re, abs_div, abs_of_pos hRpos, lt_div_iff₀ hRpos, one_mul]
    exact hz
  have houtK (z : ℂ) (hz : 2*K < ‖z‖) : 1 < ‖awEllipseShearInv R R f z‖ := by
    by_cases hzR : R < |z.re|
    · exact houtR z hzR
    have hy := Complex.norm_le_abs_re_add_abs_im z
    have hyK : K < |z.im| := by dsimp only [K] at hz ⊢; linarith [not_lt.mp hzR]
    refine lt_of_lt_of_le ?_ (Complex.abs_im_le_norm _)
    rw [awInv_im, abs_div, abs_of_pos hRpos, lt_div_iff₀ hRpos, one_mul]
    have htr := abs_sub_abs_le_abs_sub z.im (f z.re)
    dsimp only [K] at hyK
    linarith [hfB z.re]
  have hsmall (z : ℂ) (hz : z ∈ I ∪ E ∪ V) (hsmall : ‖z‖ < ε') :
      ‖awEllipseShearInv R R f z‖ < 1 := by
    by_cases hzr : r < |z.re|
    · have hzv' := hzv z ⟨hz,hzr,by dsimp only [ε',K] at hsmall ⊢; linarith [min_le_right ε R]⟩
      rw [show v' z = z.im from ite_eq_left (Or.inr hsmall)] at hzv'
      rw [awInv_norm_of_center hRpos hzv', div_lt_one hRpos]
      exact (Complex.abs_re_le_norm z).trans_lt (hsmall.trans_le (min_le_right _ _))
    · rw [awInv_norm_of_zero hRpos (hf₀ _ (not_lt.mp hzr)), div_lt_one hRpos]
      exact hsmall.trans_le (min_le_right _ _)
  have hsmallOut (z : ℂ) (hz : z ∈ I ∪ E ∪ V) (hzI : z ∉ I)
      (hzε : ε' ≤ ‖z‖) : 1 < ‖awEllipseShearInv R R f z‖ := by
    by_cases hzK : 2*K < ‖z‖
    · exact houtK z hzK
    have hrz := hrF ⟨hz,hzε,not_lt.mp hzK⟩
    have hval : f z.re = if 0 ≤ z.im then -(R+1) else R+1 :=
      (hzv z ⟨hz,hrz,not_lt.mp hzK⟩).trans (ite_eq_right (not_or.mpr ⟨hzI,not_lt.mpr hzε⟩))
    refine lt_of_lt_of_le ?_ (Complex.abs_im_le_norm _)
    rw [awInv_im, hval, abs_div, abs_of_pos hRpos, lt_div_iff₀ hRpos, one_mul]
    split_ifs with hy
    · rw [abs_of_nonneg (by linarith : 0 ≤ z.im - -(R+1))]
      linarith
    · rw [abs_of_nonpos (by linarith [not_le.mp hy] : z.im - (R+1) ≤ 0)]
      linarith [not_le.mp hy]
  have hin (z : ℂ) (hz : z ∈ I) : ‖awEllipseShearInv R R f z‖ < 1 := by
    have hzU : z ∈ I ∪ E ∪ V := Or.inl (Or.inl hz)
    by_cases hzε : ‖z‖ < ε'
    · exact hsmall z hzU hzε
    have hzK : ‖z‖ ≤ 2*K := (hA z hz).trans (by dsimp only [K]; linarith)
    have hvz := hzv z ⟨hzU,hrF ⟨hzU,not_lt.mp hzε,hzK⟩,hzK⟩
    rw [show v' z = z.im from ite_eq_left (Or.inl hz)] at hvz
    rw [awInv_norm_of_center hRpos hvz, div_lt_one hRpos]
    exact (Complex.abs_re_le_norm z).trans_lt ((hA z hz).trans_lt hAR)
  refine ⟨R,f,hRpos,hf,hin,?_,?_,houtK⟩
  · intro z hz
    exact hsmallOut z (Or.inl (Or.inr hz)) (fun h => Set.disjoint_left.mp hIE h hz)
      ((min_le_left _ _).trans (hE z hz))
  · intro z hz
    have hzU : z ∈ I ∪ E ∪ V := Or.inr hz
    by_cases hzI : z ∈ I
    · exact (hin z hzI).ne
    · by_cases hzε : ‖z‖ < ε'
      · exact (hsmall z hzU hzε).ne
      · exact (hsmallOut z hzU hzI (not_lt.mp hzε)).ne'

structure AWSmoothLoop where
  param : ℝ → ℂ
  smooth : ContDiff ℝ 1 param
  closed : param 0 = param 1
  simple : InjOn param (Ico (0 : ℝ) 1)
  coordinate : ℂ → ℝ
  continuous_coordinate : Continuous coordinate
  mem_trace_iff : ∀ z, z ∈ param '' Icc 0 1 ↔ coordinate z = 1
  winding : ∀ z, coordinate z ≠ 1 →
    TauCeti.Contour.windingNumber param 0 1 z = if coordinate z < 1 then 1 else 0
  outside_of_large : ∃ M > 0, ∀ z, M < ‖z‖ → 1 < coordinate z

def AWSmoothLoop.trace (L : AWSmoothLoop) : Set ℂ := L.param '' Icc 0 1

theorem AWSmoothLoop.positive (L : AWSmoothLoop) (z : ℂ) (hz : z ∉ L.trace) :
    TauCeti.Contour.windingNumber L.param 0 1 z = 0 ∨
      TauCeti.Contour.windingNumber L.param 0 1 z = 1 := by
  rw [L.winding z (fun h => hz ((L.mem_trace_iff z).2 h))]
  split_ifs <;> simp

theorem AWSmoothLoop.isCompact_trace (L : AWSmoothLoop) : IsCompact L.trace :=
  isCompact_Icc.image L.smooth.continuous

def AWSmoothLoop.separates (L : AWSmoothLoop) (I E V : Set ℂ) : Prop :=
  Disjoint L.trace (I ∪ E ∪ V) ∧
  (∀ z ∈ I, TauCeti.Contour.windingNumber L.param 0 1 z = 1) ∧
  (∀ z ∈ E, TauCeti.Contour.windingNumber L.param 0 1 z = 0)

set_option maxHeartbeats 1000000 in
theorem exists_aw_smooth_loop (I E V : Set ℂ)
    (h₀ : 0 ∈ I) (hIE : Disjoint I E)
    (hS : (I ∪ E ∪ V).Countable)
    (hI : ∃ A : ℝ, ∀ z ∈ I, ‖z‖ ≤ A)
    (hE : ∃ ε > 0, ∀ z ∈ E, ε ≤ ‖z‖)
    (hfin : ∀ r M : ℝ, 0 < r → {z ∈ I ∪ E ∪ V | r ≤ ‖z‖ ∧ ‖z‖ ≤ M}.Finite) :
    ∃ L : AWSmoothLoop, L.separates I E V := by
  obtain ⟨c,hc,hproj⟩ := exists_aw_injective_real_projection hS
  let F : ℂ → ℂ := (c * ·)
  have hF : Function.Injective F := fun _ _ h => mul_left_cancel₀ hc h
  have hU : F '' I ∪ F '' E ∪ F '' V = F '' (I ∪ E ∪ V) := by simp only [image_union]
  have hreg : InjOn Complex.re (F '' I ∪ F '' E ∪ F '' V) := by
    rw [hU]
    exact hproj.image_of_comp
  have hnorm : ∀ z : ℂ, ‖F z‖ = ‖c‖ * ‖z‖ := fun z => norm_mul c z
  have hnormc : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have h₀' : 0 ∈ F '' I := ⟨0,h₀,mul_zero _⟩
  have hIE' : Disjoint (F '' I) (F '' E) := hIE.image (hF.injOn : InjOn F univ)
    (subset_univ _) (subset_univ _)
  have hI' : ∃ A : ℝ, ∀ z ∈ F '' I, ‖z‖ ≤ A := by
    obtain ⟨A,hA⟩ := hI
    refine ⟨‖c‖*A, ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left (hA z hz) hnormc.le
  have hE' : ∃ ε > 0, ∀ z ∈ F '' E, ε ≤ ‖z‖ := by
    obtain ⟨ε,hε,hεE⟩ := hE
    refine ⟨‖c‖*ε, mul_pos hnormc hε, ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left (hεE z hz) hnormc.le
  have hfin' (r M : ℝ) (hr : 0 < r) :
      {z ∈ F '' I ∪ F '' E ∪ F '' V | r ≤ ‖z‖ ∧ ‖z‖ ≤ M}.Finite := by
    refine ((hfin (r/‖c‖) (M/‖c‖) (div_pos hr hnormc)).image F).subset ?_
    rw [hU]
    rintro w ⟨⟨z,hz,rfl⟩,hrw,hwM⟩
    rw [hnorm] at hrw hwM
    exact ⟨z, ⟨hz, (div_le_iff₀ hnormc).mpr (by rwa [mul_comm]),
      (le_div_iff₀ hnormc).mpr (by rwa [mul_comm])⟩,rfl⟩
  obtain ⟨R,f,hR,hf,hin,hout,havoid,hfar⟩ :=
    exists_aw_shear_separator (F '' I) (F '' E) (F '' V) h₀' hIE' hreg hI' hE' hfin'
  let Φ := awEllipseShear R R f
  let γ (θ : ℝ) := c⁻¹ * Φ (awUnitParam θ)
  let ρ (z : ℂ) := awEllipseShearInv R R f (c*z)
  have hΦ : Function.Injective Φ := awEllipseShear_injective hR.ne' hR.ne' _
  have hΦρ (z : ℂ) : Φ (ρ z) = c*z := awEllipseShear_apply_inv hR.ne' hR.ne' _ _
  have hγ : ContDiff ℝ 1 γ :=
    contDiff_const.mul ((awEllipseShear_contDiff R R hf).comp awUnitParam_contDiff)
  have hclosed : γ 0 = γ 1 := by dsimp [γ]; rw [awUnitParam_closed]
  have hinj : InjOn γ (Ico (0 : ℝ) 1) := by
    intro x hx y hy h
    exact awUnitParam_injOn hx hy (hΦ (mul_left_cancel₀ (inv_ne_zero hc) h))
  have hboundary (z : ℂ) : z ∈ γ '' Icc 0 1 ↔ ‖ρ z‖ = 1 := by
    constructor
    · rintro ⟨θ,_,hθ⟩
      have he : awUnitParam θ = ρ z := hΦ (by
        rw [hΦρ]
        calc
          Φ (awUnitParam θ) = c * (c⁻¹ * Φ (awUnitParam θ)) := by rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
          _ = c*z := congrArg (c * ·) hθ)
      rw [← he, awUnitParam_norm]
    · intro hz
      let p : Fin 0 → ℝ := fun j => Fin.elim0 j
      have hmem : ρ z ∈ awTrace (awUnitCircleFamily 1) 0 p := by
        simpa only [awTrace_unitCircleFamily, Metric.mem_sphere, dist_zero_right] using hz
      obtain ⟨θ,hθ,hθz⟩ := hmem
      refine ⟨θ,hθ,?_⟩
      change awUnitParam θ = ρ z at hθz
      dsimp only [γ]
      rw [hθz,hΦρ,← mul_assoc,inv_mul_cancel₀ hc,one_mul]
  have hw (z : ℂ) (hz : ‖ρ z‖ ≠ 1) :
      TauCeti.Contour.windingNumber γ 0 1 z = if ‖ρ z‖ < 1 then 1 else 0 := by
    have hz' : c⁻¹ * Φ (ρ z) = z := by
      rw [hΦρ, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    have hscale : TauCeti.Contour.windingNumber γ 0 1 (c⁻¹ * Φ (ρ z)) =
        TauCeti.Contour.windingNumber (Φ ∘ awUnitParam) 0 1 (Φ (ρ z)) :=
      TauCeti.Contour.windingNumber_const_mul
        (γ := Φ ∘ awUnitParam) (z₀ := Φ (ρ z)) (inv_ne_zero hc)
    exact (congrArg (TauCeti.Contour.windingNumber γ 0 1) hz'.symm).trans
      (hscale.trans (awEllipseShear_winding hR hR hf (z := ρ z) hz))
  have hcρ : Continuous (fun z : ℂ => ‖ρ z‖) := by
    have hfc : Continuous f := hf.continuous
    unfold ρ awEllipseShearInv
    fun_prop
  let L : AWSmoothLoop := ⟨γ,hγ,hclosed,hinj,(fun z => ‖ρ z‖),hcρ,hboundary,hw,
    ⟨(2*(2*R+1)) / ‖c‖, by positivity, fun z hz => hfar (c*z) (by
      rw [norm_mul]
      simpa only [mul_comm] using (div_lt_iff₀ hnormc).mp hz)⟩⟩
  have hIn (z : ℂ) (hz : z ∈ I) : ‖ρ z‖ < 1 := hin (c*z) ⟨z,hz,rfl⟩
  have hOut (z : ℂ) (hz : z ∈ E) : 1 < ‖ρ z‖ := hout (c*z) ⟨z,hz,rfl⟩
  refine ⟨L,Set.disjoint_left.mpr ?_,?_,?_⟩
  · intro z hz hz'
    have hEq : ‖ρ z‖ = 1 := (hboundary z).mp hz
    rcases hz' with (hz' | hz') | hz'
    · exact (hIn z hz').ne hEq
    · exact (hOut z hz').ne' hEq
    · exact havoid (c*z) ⟨z,hz',rfl⟩ hEq
  · intro z hz
    exact (hw z (hIn z hz).ne).trans (ite_eq_left (hIn z hz))
  · intro z hz
    exact (hw z (hOut z hz).ne').trans (ite_eq_right (not_lt.mpr (hOut z hz).le))

end KPZJT
