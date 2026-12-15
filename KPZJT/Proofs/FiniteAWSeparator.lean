import KPZJT.Proofs.FiniteAWPoleSets
import TauCeti.Analysis.Contour.Winding.Number.Homotopy
import TauCeti.Analysis.Contour.Winding.Number.Translate

open Set Filter
open scoped Topology Interval unitInterval

namespace KPZJT

noncomputable def awEllipseShear (L H : ℝ) (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  ((L*z.re : ℝ) : ℂ) + ((H*z.im + f (L*z.re) : ℝ) : ℂ) * Complex.I

theorem awEllipseShear_re (L H : ℝ) (f : ℝ → ℝ) (z : ℂ) :
    (awEllipseShear L H f z).re = L*z.re := by simp [awEllipseShear]

theorem awEllipseShear_im (L H : ℝ) (f : ℝ → ℝ) (z : ℂ) :
    (awEllipseShear L H f z).im = H*z.im + f (L*z.re) := by simp [awEllipseShear]

theorem awEllipseShear_injective {L H : ℝ} (hL : L ≠ 0) (hH : H ≠ 0) (f : ℝ → ℝ) :
    Function.Injective (awEllipseShear L H f) := by
  intro x y h
  have hre : x.re = y.re := mul_left_cancel₀ hL (by
    simpa only [awEllipseShear_re] using congrArg Complex.re h)
  have him : x.im = y.im := by
    apply mul_left_cancel₀ hH
    have he := congrArg Complex.im h
    rw [awEllipseShear_im, awEllipseShear_im, hre] at he
    exact add_right_cancel he
  exact Complex.ext hre him

noncomputable def awEllipseShearInv (L H : ℝ) (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  ((z.re/L : ℝ) : ℂ) + (((z.im - f z.re)/H : ℝ) : ℂ) * Complex.I

theorem awEllipseShear_apply_inv {L H : ℝ} (hL : L ≠ 0) (hH : H ≠ 0) (f : ℝ → ℝ) (z : ℂ) :
    awEllipseShear L H f (awEllipseShearInv L H f z) = z := by
  apply Complex.ext
  · rw [awEllipseShear_re]
    simpa only [awEllipseShearInv, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero] using mul_div_cancel₀ z.re hL
  · rw [awEllipseShear_im]
    simp only [awEllipseShearInv, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero, zero_add, Complex.add_im, Complex.mul_I_im,
      mul_div_cancel₀ _ hL, mul_div_cancel₀ _ hH, sub_add_cancel]

theorem awEllipseShear_contDiff {n : WithTop ℕ∞} (L H : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) : ContDiff ℝ n (awEllipseShear L H f) := by
  unfold awEllipseShear
  have hofReal : ContDiff ℝ n (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  have hre : ContDiff ℝ n Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ n Complex.im := Complex.imCLM.contDiff
  fun_prop

private theorem windingNumber_ofLine {γ : ℝ → ℂ}
    (hγ : TauCeti.IsPiecewiseC1On γ 0 1) (h₁ : γ 1 = γ 0) (z : ℂ) :
    TauCeti.Contour.windingNumber
        (Path.ofLine (by simpa only [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hγ.continuousOn) rfl h₁).extend
        0 1 z =
      TauCeti.Contour.windingNumber γ 0 1 z := by
  apply TauCeti.Contour.windingNumber_congr_curve
  intro θ hθ
  have hT := uIoo_subset_uIcc_self hθ
  rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hT
  rw [Path.extend_apply _ hT]
  rfl

private theorem windingNumber_affine_deformation {γ δ : ℝ → ℂ}
    (hγ : TauCeti.IsPiecewiseC1On γ 0 1) (hγ₁ : γ 1 = γ 0)
    (hδ : TauCeti.IsPiecewiseC1On δ 0 1) (hδ₁ : δ 1 = δ 0)
    (H : C(unitInterval × unitInterval, ℂ))
    (h₀ : ∀ θ : unitInterval, H (0,θ) = γ θ)
    (h₁ : ∀ θ : unitInterval, H (1,θ) = δ θ)
    (hclosed : ∀ s, H (s,0) = H (s,1))
    (havoid : ∀ s, H s ≠ 0) :
    TauCeti.Contour.windingNumber γ 0 1 0 = TauCeti.Contour.windingNumber δ 0 1 0 := by
  let p : Path (γ 0) (γ 0) := Path.ofLine
    (by simpa only [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hγ.continuousOn) rfl hγ₁
  let q : Path (δ 0) (δ 0) := Path.ofLine
    (by simpa only [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hδ.continuousOn) rfl hδ₁
  have heγ : EqOn p.extend γ (uIcc (0 : ℝ) 1) := by
    intro θ hθ
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hθ
    rw [Path.extend_apply _ hθ]
    rfl
  have heδ : EqOn q.extend δ (uIcc (0 : ℝ) 1) := by
    intro θ hθ
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hθ
    rw [Path.extend_apply _ hθ]
    rfl
  have Hγ := TauCeti.Contour.windingNumber_eq_of_homotopy (p := p) (q := q) H
    h₀ h₁ hclosed havoid (hγ.congr heγ) (hδ.congr heδ)
  exact (windingNumber_ofLine hγ hγ₁ 0).symm.trans
    (Hγ.trans (windingNumber_ofLine hδ hδ₁ 0))

theorem awEllipseShear_winding {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {z : ℂ} (hz : ‖z‖ ≠ 1) :
    TauCeti.Contour.windingNumber (awEllipseShear L H f ∘ awUnitParam) 0 1
      (awEllipseShear L H f z) = if ‖z‖ < 1 then 1 else 0 := by
  let Ls (s : ℝ) := (1-s) + s*L
  let Hs (s : ℝ) := (1-s) + s*H
  let Fs (s x : ℝ) := s * f x
  let φ (s : ℝ) (x : ℂ) := awEllipseShear (Ls s) (Hs s) (Fs s) x
  have hLpos (s : unitInterval) : 0 < Ls s := by
    rcases eq_or_ne (s : ℝ) 0 with h | h
    · dsimp [Ls]; simp [h]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr s.property.2)
        (mul_pos (s.property.1.lt_of_ne h.symm) hL)
  have hHpos (s : unitInterval) : 0 < Hs s := by
    rcases eq_or_ne (s : ℝ) 0 with h | h
    · dsimp [Hs]; simp [h]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr s.property.2)
        (mul_pos (s.property.1.lt_of_ne h.symm) hH)
  have hφ₀ (x : ℂ) : φ 0 x = x := by
    dsimp [φ, Ls, Hs, Fs, awEllipseShear]
    apply Complex.ext <;> simp
  have hφ₁ (x : ℂ) : φ 1 x = awEllipseShear L H f x := by
    simp [φ, Ls, Hs, Fs]
  let γ : ℝ → ℂ := fun t => awUnitParam t - z
  let δ : ℝ → ℂ := fun t => awEllipseShear L H f (awUnitParam t) - awEllipseShear L H f z
  have hγ : TauCeti.IsPiecewiseC1On γ 0 1 :=
    .of_contDiffOn ((awUnitParam_contDiff (n := 1)).sub contDiff_const).contDiffOn
  have hδ : TauCeti.IsPiecewiseC1On δ 0 1 :=
    .of_contDiffOn (((awEllipseShear_contDiff L H hf).comp awUnitParam_contDiff).sub contDiff_const).contDiffOn
  have hγ₁ : γ 1 = γ 0 := by dsimp [γ]; rw [awUnitParam_closed]
  have hδ₁ : δ 1 = δ 0 := by dsimp [δ]; rw [awUnitParam_closed]
  let F : C(unitInterval × unitInterval, ℂ) :=
    ⟨fun s => φ s.1 (awUnitParam s.2) - φ s.1 z, by
      have hc : Continuous f := hf.continuous
      have hu : Continuous awUnitParam := (awUnitParam_contDiff (n := 1)).continuous
      unfold φ Ls Hs Fs awEllipseShear
      fun_prop⟩
  have hWind := windingNumber_affine_deformation hγ hγ₁ hδ hδ₁ F
    (fun θ => by change φ 0 (awUnitParam θ) - φ 0 z = _; rw [hφ₀, hφ₀])
    (fun θ => by change φ 1 (awUnitParam θ) - φ 1 z = _; rw [hφ₁, hφ₁])
    (fun s => by change φ s (awUnitParam 0) - φ s z = φ s (awUnitParam 1) - φ s z; rw [awUnitParam_closed])
    (fun ⟨s,t⟩ H => by
      change φ s (awUnitParam t) - φ s z = 0 at H
      have he : awUnitParam t = z :=
        awEllipseShear_injective (hLpos s).ne' (hHpos s).ne' (Fs s) (sub_eq_zero.mp H)
      exact hz (he ▸ awUnitParam_norm t))
  have hLeft : TauCeti.Contour.windingNumber γ 0 1 0 =
      TauCeti.Contour.windingNumber awUnitParam 0 1 z := by
    simpa only [γ, sub_eq_add_neg, add_neg_cancel] using
      TauCeti.Contour.windingNumber_translate (γ := awUnitParam) (a := 0) (b := 1)
        (z₀ := z) (-z)
  have hRight : TauCeti.Contour.windingNumber δ 0 1 0 =
      TauCeti.Contour.windingNumber (awEllipseShear L H f ∘ awUnitParam) 0 1
        (awEllipseShear L H f z) := by
    simpa only [δ, sub_eq_add_neg, add_neg_cancel, Function.comp_def] using
      TauCeti.Contour.windingNumber_translate (γ := awEllipseShear L H f ∘ awUnitParam) (a := 0) (b := 1)
        (z₀ := awEllipseShear L H f z) (-awEllipseShear L H f z)
  rw [← hRight, ← hWind, hLeft]
  let p : Fin 0 → ℝ := fun j => Fin.elim0 j
  have hoff : z ∉ awTrace (awUnitCircleFamily 1) 0 p := by
    simpa only [awTrace_unitCircleFamily, Metric.mem_sphere, dist_zero_right] using hz
  have hpc : TauCeti.IsPiecewiseC1On awUnitParam 0 1 :=
    .of_contDiffOn awUnitParam_contDiff.contDiffOn
  exact (awWinding_eq_tauCeti_of_piecewise (awUnitCircleFamily 1) 0 p hpc hoff).symm.trans
    (awUnit_trace_winding 0 p hz)

theorem aw_winding_near_zero {γ : ℝ → ℂ} (hγ : TauCeti.IsPiecewiseC1On γ 0 1)
    (hclose : γ 0 = γ 1) (z : ℂ)
    (hz : ∀ θ ∈ Icc (0 : ℝ) 1, ‖z‖ < ‖γ θ‖) :
    TauCeti.Contour.windingNumber γ 0 1 z = TauCeti.Contour.windingNumber γ 0 1 0 := by
  let δ := fun θ => γ θ - z
  have hδ : TauCeti.IsPiecewiseC1On δ 0 1 := hγ.sub (.of_contDiffOn contDiffOn_const)
  have hδ₁ : δ 1 = δ 0 := congrArg (· - z) hclose.symm
  have hcont : Continuous (fun θ : unitInterval => γ θ) :=
    continuousOn_iff_continuous_domRestrict.mp (by simpa only [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      using hγ.continuousOn)
  let H : C(unitInterval × unitInterval, ℂ) := ⟨fun v => γ v.2 - ((v.1 : ℝ) : ℂ)*z,
    (hcont.comp continuous_snd).sub
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul continuous_const)⟩
  have hH := windingNumber_affine_deformation hγ hclose.symm hδ hδ₁ H
    (fun θ => by dsimp [H]; simp)
    (fun θ => by dsimp [H,δ]; simp)
    (fun s => by dsimp [H]; rw [hclose])
    (fun ⟨s,θ⟩ he => by
      change γ θ - ((s : ℝ) : ℂ)*z = 0 at he
      have hn := congrArg norm (sub_eq_zero.mp he)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg s.property.1] at hn
      exact (hz θ θ.property).not_ge (hn ▸
        mul_le_of_le_one_left (norm_nonneg _) s.property.2))
  have ht : TauCeti.Contour.windingNumber δ 0 1 0 = TauCeti.Contour.windingNumber γ 0 1 z := by
    simpa only [δ, sub_eq_add_neg, add_neg_cancel] using
      TauCeti.Contour.windingNumber_translate (γ := γ) (a := 0) (b := 1) (z₀ := z) (-z)
  exact ht.symm.trans hH.symm

theorem aw_winding_far_from_trace {γ : ℝ → ℂ} (hγ : TauCeti.IsPiecewiseC1On γ 0 1)
    (hclose : γ 0 = γ 1) (z : ℂ)
    (hz : ∀ θ ∈ Icc (0 : ℝ) 1, ‖γ θ‖ < ‖z‖) :
    TauCeti.Contour.windingNumber γ 0 1 z = 0 := by
  let δ := fun θ => γ θ - z
  have hδ : TauCeti.IsPiecewiseC1On δ 0 1 := hγ.sub (.of_contDiffOn contDiffOn_const)
  have hδ₁ : δ 1 = δ 0 := congrArg (· - z) hclose.symm
  have hcont : Continuous (fun θ : unitInterval => γ θ) :=
    continuousOn_iff_continuous_domRestrict.mp (by simpa only [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      using hγ.continuousOn)
  let H : C(unitInterval × unitInterval, ℂ) := ⟨fun v => (1-((v.1 : ℝ) : ℂ))*γ v.2 - z,
    ((continuous_const.sub (Complex.continuous_ofReal.comp
      (continuous_subtype_val.comp continuous_fst))).mul (hcont.comp continuous_snd)).sub continuous_const⟩
  have hConst : TauCeti.IsPiecewiseC1On (fun _ : ℝ => -z) 0 1 := .of_contDiffOn contDiffOn_const
  have hH := windingNumber_affine_deformation hδ hδ₁ hConst rfl H
    (fun θ => by dsimp [H,δ]; simp)
    (fun θ => by dsimp [H]; simp)
    (fun s => by dsimp [H]; rw [hclose])
    (fun ⟨s,θ⟩ he => by
      change (1-((s : ℝ) : ℂ))*γ θ - z = 0 at he
      have hn := congrArg norm (sub_eq_zero.mp he)
      rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr s.property.2)] at hn
      have hle := mul_le_of_le_one_left (norm_nonneg (γ θ))
        (sub_le_self (1 : ℝ) s.property.1)
      exact (hz θ θ.property).not_ge (hn ▸ hle))
  have ht : TauCeti.Contour.windingNumber δ 0 1 0 = TauCeti.Contour.windingNumber γ 0 1 z := by
    simpa only [δ, sub_eq_add_neg, add_neg_cancel] using
      TauCeti.Contour.windingNumber_translate (γ := γ) (a := 0) (b := 1) (z₀ := z) (-z)
  exact (ht.symm.trans hH).trans (TauCeti.Contour.windingNumber_const (-z) 0 1 0)

end KPZJT
