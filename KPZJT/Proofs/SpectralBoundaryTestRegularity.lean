module

public import KPZJT.Proofs.SpectralBoundaryNorms
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

public section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace KPZJT

private noncomputable def coordDeriv (v : ℝ × ℝ) (g : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  fderiv ℝ g z v

private theorem contDiff_coordDeriv {g : ℝ × ℝ → ℂ} (h : ContDiff ℝ ∞ g) (v : ℝ × ℝ) :
    ContDiff ℝ ∞ (coordDeriv v g) := by
  unfold coordDeriv
  exact (contDiff_infty_iff_fderiv.mp h).2.clm_apply contDiff_const

private theorem coordDeriv_comm {g : ℝ × ℝ → ℂ} (h : ContDiff ℝ ∞ g) (u v : ℝ × ℝ) :
    coordDeriv u (coordDeriv v g) = coordDeriv v (coordDeriv u g) := by
  have hd := (contDiff_infty_iff_fderiv.mp h).1
  have hd' := (contDiff_infty_iff_fderiv.mp (contDiff_infty_iff_fderiv.mp h).2).1
  funext z
  have hf (x : ℝ × ℝ) := (hd x).hasFDerivAt
  have H (a b : ℝ × ℝ) :
      coordDeriv a (coordDeriv b g) z = (fderiv ℝ (fderiv ℝ g) z) a b := by
    unfold coordDeriv
    rw [fderiv_clm_apply (hd' z) (differentiableAt_const b)]
    simp
  rw [H u v, H v u]
  exact second_derivative_symmetric hf (hd' z).hasFDerivAt u v

theorem contDiff_mixedDerivative {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (a b : ℕ) :
    ContDiff ℝ ∞ (mixedDerivative a b f) := by
  have hY : ContDiff ℝ ∞ ((coordDeriv (0, 1))^[b] f) := by
    induction b with
    | zero => exact hf
    | succ b ih =>
      rw [Function.iterate_succ_apply']
      exact contDiff_coordDeriv ih _
  change ContDiff ℝ ∞ ((coordDeriv (1, 0))^[a] ((coordDeriv (0, 1))^[b] f))
  induction a with
  | zero => exact hY
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    exact contDiff_coordDeriv ih _

theorem mixedDerivative_succ_fst (f : ℝ × ℝ → ℂ) (a b : ℕ) (z : ℝ × ℝ) :
    mixedDerivative (a+1) b f z = fderiv ℝ (mixedDerivative a b f) z (1,0) := by
  unfold mixedDerivative
  rw [Function.iterate_succ_apply']

theorem mixedDerivative_succ_snd {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (a b : ℕ) (z : ℝ × ℝ) :
    mixedDerivative a (b+1) f z = fderiv ℝ (mixedDerivative a b f) z (0,1) := by
  induction a generalizing z with
  | zero =>
    simp only [mixedDerivative, Function.iterate_zero, id_eq, Function.iterate_succ_apply']
  | succ a ih =>
    have H : mixedDerivative a (b+1) f = coordDeriv (0,1) (mixedDerivative a b f) :=
      funext ih
    rw [mixedDerivative_succ_fst, H]
    change coordDeriv (1,0) (coordDeriv (0,1) (mixedDerivative a b f)) z =
      coordDeriv (0,1) (mixedDerivative (a+1) b f) z
    rw [coordDeriv_comm (contDiff_mixedDerivative hf a b)]
    congr 2
    funext w
    exact (mixedDerivative_succ_fst f a b w).symm

theorem mixedDerivative_hasDerivAt_fst {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (a b : ℕ) (x y : ℝ) :
    HasDerivAt (fun t => mixedDerivative a b f (t,y)) (mixedDerivative (a+1) b f (x,y)) x := by
  rw [mixedDerivative_succ_fst]
  have hd := ((contDiff_infty_iff_fderiv.mp (contDiff_mixedDerivative hf a b)).1 (x,y)).hasFDerivAt
  have hcoord : HasDerivAt (fun t : ℝ => (t,y)) (1,0) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
  exact hd.comp_hasDerivAt x hcoord

theorem mixedDerivative_hasDerivAt_snd {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (a b : ℕ) (x y : ℝ) :
    HasDerivAt (fun t => mixedDerivative a b f (x,t)) (mixedDerivative a (b+1) f (x,y)) y := by
  rw [mixedDerivative_succ_snd hf]
  have hd := ((contDiff_infty_iff_fderiv.mp (contDiff_mixedDerivative hf a b)).1 (x,y)).hasFDerivAt
  have hcoord : HasDerivAt (fun t : ℝ => (x,t)) (0,1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
  exact hd.comp_hasDerivAt y hcoord

private theorem norm_value_le_unit_integral {g g' : ℝ → ℂ} (h : ∀ t, HasDerivAt g (g' t) t)
    (hc : Continuous g') (x : ℝ) :
    ‖g x‖ ≤ ∫ t in Icc x (x+1), (‖g t‖ + ‖g' t‖) := by
  let s := Icc x (x+1)
  have hs : IsCompact s := isCompact_Icc
  have hc₁ : Continuous g := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  have hi := hc₁.norm.continuousOn.integrableOn_compact (μ := volume) hs
  have hd := hc.norm.continuousOn.integrableOn_compact (μ := volume) hs
  have ht (t : ℝ) (ht : t ∈ s) : ‖g x‖ ≤ ‖g t‖ + ∫ u in s, ‖g' u‖ := by
    have ht₁ : x ≤ t := ht.1
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x) (b := t)
      (fun u _ => h u) (hc.intervalIntegrable _ _)
    have hbd := intervalIntegral.norm_integral_le_integral_norm (f := g') (μ := volume) ht₁
    rw [hft, intervalIntegral.integral_of_le ht₁] at hbd
    have hbd' : (∫ u in Ioc x t, ‖g' u‖) ≤ ∫ u in s, ‖g' u‖ := setIntegral_mono_set hd (ae_of_all _ fun _ => norm_nonneg _)
      (Eventually.of_forall (fun u (hu : u ∈ Ioc x t) => ⟨hu.1.le, hu.2.trans ht.2⟩))
    have haux := norm_add_le (g x - g t) (g t)
    rw [sub_add_cancel, norm_sub_rev] at haux
    exact haux.trans (by linarith)
  have hv : volume s = 1 := by simp [s, Real.volume_Icc]
  have hv' : volume.real s = 1 := by simp [measureReal_def, hv]
  have hcst (c : ℝ) : IntegrableOn (fun _ : ℝ => c) s :=
    integrableOn_const (by simp [hv])
  have hh := setIntegral_mono_on (hcst ‖g x‖) (hi.add (hcst (∫ u in s, ‖g' u‖)))
    measurableSet_Icc ht
  change ‖g x‖ ≤ ∫ t in s, ‖g t‖ + ‖g' t‖
  rw [integral_add hi hd]
  have hAdd := integral_add hi (hcst (∫ u in s, ‖g' u‖))
  change (∫ _t in s, ‖g x‖) ≤ ∫ t in s, ‖g t‖ + ∫ u in s, ‖g' u‖ at hh
  rw [hAdd, setIntegral_const, hv', one_smul, setIntegral_const, hv', one_smul] at hh
  exact hh

private noncomputable def mixedDerivativeSum (a b : ℕ) (f : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℝ :=
  (‖mixedDerivative a b f z‖ + ‖mixedDerivative (a+1) b f z‖) +
    (‖mixedDerivative a (b+1) f z‖ + ‖mixedDerivative (a+1) (b+1) f z‖)

private theorem norm_mixedDerivative_le_unit_square {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (a b : ℕ) (z : ℝ × ℝ) :
    ‖mixedDerivative a b f z‖ ≤ ∫ w in (Icc z.1 (z.1+1) ×ˢ Icc z.2 (z.2+1)), mixedDerivativeSum a b f w := by
  let s := Icc z.1 (z.1+1)
  let t := Icc z.2 (z.2+1)
  have H := norm_value_le_unit_integral (fun y => mixedDerivative_hasDerivAt_snd hf a b z.1 y)
    ((contDiff_mixedDerivative hf a (b+1)).continuous.comp (by fun_prop)) z.2
  let g := fun y => ‖mixedDerivative a b f (z.1,y)‖ + ‖mixedDerivative a (b+1) f (z.1,y)‖
  have hg : Continuous g := by
    unfold g
    refine Continuous.add ?_ ?_
    · exact ((contDiff_mixedDerivative hf a b).continuous.comp (by fun_prop)).norm
    · exact ((contDiff_mixedDerivative hf a (b+1)).continuous.comp (by fun_prop)).norm
  have hM : Continuous (mixedDerivativeSum a b f) :=
    ((contDiff_mixedDerivative hf a b).continuous.norm.add
      (contDiff_mixedDerivative hf (a+1) b).continuous.norm).add
      ((contDiff_mixedDerivative hf a (b+1)).continuous.norm.add
        (contDiff_mixedDerivative hf (a+1) (b+1)).continuous.norm)
  have hm : IntegrableOn (mixedDerivativeSum a b f) (s ×ˢ t) volume :=
    hM.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hm' : Integrable (mixedDerivativeSum a b f) ((volume.restrict s).prod (volume.restrict t)) := by
    rwa [Measure.prod_restrict]
  have hpoint (w : ℝ) :
      g w ≤ ∫ u in s, mixedDerivativeSum a b f (u,w) := by
    have H₁ := norm_value_le_unit_integral (fun x => mixedDerivative_hasDerivAt_fst hf a b x w)
      ((contDiff_mixedDerivative hf (a+1) b).continuous.comp (by fun_prop)) z.1
    have H₂ := norm_value_le_unit_integral (fun x => mixedDerivative_hasDerivAt_fst hf a (b+1) x w)
      ((contDiff_mixedDerivative hf (a+1) (b+1)).continuous.comp (by fun_prop)) z.1
    have hd (k l : ℕ) :
        IntegrableOn (fun u => ‖mixedDerivative k l f (u,w)‖) s :=
      ((contDiff_mixedDerivative hf k l).continuous.comp (by fun_prop)).norm.continuousOn.integrableOn_compact
        isCompact_Icc
    change ‖mixedDerivative a b f (z.1,w)‖ + ‖mixedDerivative a (b+1) f (z.1,w)‖ ≤
      ∫ u in s, mixedDerivativeSum a b f (u,w)
    have hI := integral_add ((hd a b).add (hd (a+1) b)) ((hd a (b+1)).add (hd (a+1) (b+1)))
    rw [show (∫ u in s, mixedDerivativeSum a b f (u,w)) = _ from hI]
    exact add_le_add H₁ H₂
  refine H.trans (show (∫ w in t, g w) ≤ _ from ?_)
  change (∫ w in t, g w) ≤ ∫ w in s ×ˢ t, mixedDerivativeSum a b f w ∂(volume.prod volume)
  rw [← Measure.prod_restrict, integral_prod_symm _ hm']
  exact integral_mono (hg.continuousOn.integrableOn_compact isCompact_Icc)
    hm'.integral_prod_right (fun w => hpoint w)

theorem norm_mixedDerivative_weighted_pointwise {f : ℝ × ℝ → ℂ} (hf : f ∈ smoothExpSpace)
    (rho : ℝ) (hρ : 0 ≤ rho) (a b : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ × ℝ,
      ‖mixedDerivative a b f z‖ ≤ C * Real.exp (-rho*(|z.1|+|z.2|)) := by
  let g := mixedDerivativeSum a b f
  let G := fun z => Real.exp (rho*(|z.1|+|z.2|)) * g z
  have hW (k l : ℕ) :
      Integrable (fun z => Real.exp (rho*(|z.1|+|z.2|)) * ‖mixedDerivative k l f z‖) volume := by
    have h := (weighted_mixedDerivative_integrable f hf rho k l).norm
    simpa only [norm_mul, exponentialSpatialWeight, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le] using h
  have hGi : Integrable G volume := by
    have H := ((hW a b).add (hW (a+1) b)).add ((hW a (b+1)).add (hW (a+1) (b+1)))
    apply H.congr (ae_of_all _ fun z => ?_)
    dsimp [G, g, mixedDerivativeSum]
    ring
  have hGn (z : ℝ × ℝ) : 0 ≤ G z := by dsimp [G, g, mixedDerivativeSum]; positivity
  refine ⟨Real.exp (2*rho)*(∫ w, G w), by
    exact mul_nonneg (Real.exp_pos _).le (integral_nonneg hGn), ?_⟩
  intro z
  let s := Icc z.1 (z.1+1) ×ˢ Icc z.2 (z.2+1)
  let K := Real.exp (2*rho-rho*(|z.1|+|z.2|))
  have hK : 0 ≤ K := (Real.exp_pos _).le
  have hg : Continuous g :=
    ((contDiff_mixedDerivative hf.1 a b).continuous.norm.add
      (contDiff_mixedDerivative hf.1 (a+1) b).continuous.norm).add
      ((contDiff_mixedDerivative hf.1 a (b+1)).continuous.norm.add
        (contDiff_mixedDerivative hf.1 (a+1) (b+1)).continuous.norm)
  have hp : ‖mixedDerivative a b f z‖ ≤ ∫ w in s, g w :=
    norm_mixedDerivative_le_unit_square hf.1 a b z
  refine hp.trans ?_
  have hc (w : ℝ × ℝ) (hw : w ∈ s) : g w ≤ K*G w := by
    rcases hw with ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩
    have hX := abs_add_le (z.1-w.1) w.1
    have hY := abs_add_le (z.2-w.2) w.2
    have hX' : |z.1-w.1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hY' : |z.2-w.2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [sub_add_cancel] at hX hY
    have hR : |z.1|+|z.2| ≤ |w.1|+|w.2|+2 := by linarith
    dsimp only [K, G]
    rw [← mul_assoc, ← Real.exp_add]
    apply le_mul_of_one_le_left (by dsimp [g, mixedDerivativeSum]; positivity)
    apply Real.one_le_exp
    nlinarith [mul_le_mul_of_nonneg_left hR hρ]
  have hs : MeasurableSet s := measurableSet_Icc.prod measurableSet_Icc
  have h := setIntegral_mono_on
    (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
    ((hGi.const_mul K).integrableOn) hs hc
  calc
    _ ≤ ∫ w in s, K * G w := h
    _ = K*(∫ w in s, G w) := integral_const_mul _ _
    _ ≤ K*(∫ w, G w) := by
      apply mul_le_mul_of_nonneg_left _ hK
      simpa only [Measure.restrict_univ] using
        setIntegral_mono_set hGi.integrableOn (ae_of_all _ hGn) (subset_univ s).eventuallySubset
    _ = _ := by
      dsimp [K]
      rw [sub_eq_add_neg, Real.exp_add, neg_mul]
      ring

end KPZJT
