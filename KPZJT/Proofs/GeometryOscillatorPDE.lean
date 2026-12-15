import KPZJT.Proofs.GeometryOscillatorScaling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

noncomputable section

open Filter Set
open scoped Topology

namespace KPZJT.Geometry

/-- The heat equation satisfied by the Hartman–Watson kernel at positive arguments. -/
def HartmanWatsonHeatEquation : Prop :=
  ∀ r > 0, ∀ t > 0,
    DifferentiableAt ℝ (fun q => hartmanWatson q t) r ∧
    DifferentiableAt ℝ (deriv (fun q => hartmanWatson q t)) r ∧
    HasDerivAt (fun q => hartmanWatson r q)
      ((r^2 * deriv (deriv (fun q => hartmanWatson q t)) r +
        r * deriv (fun q => hartmanWatson q t) r - r^2 * hartmanWatson r t)/2) t

private def oscillatorS (ω a : ℝ) : ℝ := ω / Real.sinh (ω*a)

private def oscillatorH (ω a : ℝ) : ℝ := ω * (Real.cosh (ω*a) / Real.sinh (ω*a))

private def oscillatorRadius (ω a b : ℝ) : ℝ := oscillatorS ω a * Real.exp b

private def oscillatorFactor (ω a b : ℝ) : ℝ := oscillatorS ω a *
  Real.exp (-oscillatorH ω a * (1+Real.exp (2*b))/2)

private theorem standardOscillatorDensity_eq {a : ℝ} (ha : 0 < a) (t ω b : ℝ) :
    standardOscillatorDensity t ω (a,b) =
      oscillatorFactor ω a b * hartmanWatson (oscillatorRadius ω a b) t := by
  simp only [standardOscillatorDensity, ite_eq_left ha, oscillatorFactor, oscillatorRadius,
    oscillatorS, oscillatorH]
  have hE : -ω/2 * (Real.cosh (ω*a) / Real.sinh (ω*a)) * (1+Real.exp (2*b)) =
      -(ω * (Real.cosh (ω*a) / Real.sinh (ω*a))) * (1+Real.exp (2*b))/2 := by ring
  have hR : ω * Real.exp b / Real.sinh (ω*a) = ω / Real.sinh (ω*a) * Real.exp b := by ring
  rw [hE,hR]

private theorem oscillatorS_deriv {ω a : ℝ} (hω : 0 < ω) (ha : 0 < a) :
    HasDerivAt (oscillatorS ω) (-oscillatorH ω a * oscillatorS ω a) a := by
  have hs : 0 < Real.sinh (ω*a) := Real.sinh_pos_iff.mpr (mul_pos hω ha)
  have hS := (Real.hasDerivAt_sinh (ω*a)).comp a ((hasDerivAt_id a).const_mul ω)
  refine ((hasDerivAt_const a ω).div hS hs.ne').congr_deriv ?_
  simp only [oscillatorH,oscillatorS,zero_mul,zero_sub,mul_one,Function.comp_apply]
  ring

private theorem oscillatorH_deriv {ω a : ℝ} (hω : 0 < ω) (ha : 0 < a) :
    HasDerivAt (oscillatorH ω) (-(oscillatorS ω a)^2) a := by
  have hs : 0 < Real.sinh (ω*a) := Real.sinh_pos_iff.mpr (mul_pos hω ha)
  have hw := (hasDerivAt_id a).const_mul ω
  have hS := (Real.hasDerivAt_sinh (ω*a)).comp a hw
  have hC := (Real.hasDerivAt_cosh (ω*a)).comp a hw
  refine ((hC.div hS hs.ne').const_mul ω).congr_deriv ?_
  have hI := Real.cosh_sq_sub_sinh_sq (ω*a)
  simp only [oscillatorS,mul_one,Function.comp_apply]
  field_simp [hs.ne']
  rw [show Real.cosh (ω*a)^2 = Real.sinh (ω*a)^2 + 1 by linarith]
  ring

private theorem oscillatorH_square (ω a : ℝ) (hs : Real.sinh (ω*a) ≠ 0) :
    (oscillatorH ω a)^2 - ω^2 = (oscillatorS ω a)^2 := by
  unfold oscillatorH oscillatorS
  field_simp [hs]
  linear_combination ω^2 * Real.cosh_sq_sub_sinh_sq (ω*a)

private theorem oscillatorRadius_deriv_area {ω a : ℝ} (hω : 0 < ω) (ha : 0 < a) (b : ℝ) :
    HasDerivAt (fun a => oscillatorRadius ω a b) (-oscillatorH ω a * oscillatorRadius ω a b) a := by
  simpa only [oscillatorRadius,mul_assoc] using (oscillatorS_deriv hω ha).mul_const (Real.exp b)

private theorem oscillatorRadius_deriv_endpoint (ω a b : ℝ) :
    HasDerivAt (oscillatorRadius ω a) (oscillatorRadius ω a b) b :=
  (Real.hasDerivAt_exp b).const_mul (oscillatorS ω a)

private theorem oscillatorFactor_deriv_area {ω a : ℝ} (hω : 0 < ω) (ha : 0 < a) (b : ℝ) :
    HasDerivAt (fun a => oscillatorFactor ω a b)
      ((-oscillatorH ω a + (oscillatorS ω a)^2 * (1+Real.exp (2*b))/2)*oscillatorFactor ω a b) a := by
  have h := (oscillatorS_deriv hω ha).mul
    (((oscillatorH_deriv hω ha).neg.mul_const (1+Real.exp (2*b))).div_const 2).exp
  refine h.congr_deriv ?_
  simp only [oscillatorFactor,Pi.neg_apply,neg_neg]
  ring

private theorem oscillatorFactor_deriv_endpoint (ω a b : ℝ) :
    HasDerivAt (oscillatorFactor ω a) (-oscillatorH ω a * Real.exp (2*b)*oscillatorFactor ω a b) b := by
  have hExp := ((Real.hasDerivAt_exp (2*b)).comp b ((hasDerivAt_id b).const_mul 2)).const_add 1
  have h := (((hExp.const_mul (-oscillatorH ω a)).div_const 2).exp).const_mul (oscillatorS ω a)
  refine h.congr_deriv ?_
  simp only [oscillatorFactor, Function.comp_apply, mul_one]
  ring

private def oscillatorDensityDt (ω t a b : ℝ) : ℝ :=
  let R := oscillatorRadius ω a b
  let f := fun q => hartmanWatson q t
  oscillatorFactor ω a b * ((R^2 * deriv (deriv f) R + R * deriv f R - R^2 * f R)/2)

private def oscillatorDensityDa (ω t a b : ℝ) : ℝ :=
  let R := oscillatorRadius ω a b
  let C := oscillatorFactor ω a b
  let H := oscillatorH ω a
  let S := oscillatorS ω a
  let f := fun q => hartmanWatson q t
  (-H + S^2*(1+Real.exp (2*b))/2)*C*f R + C*(deriv f R*(-H*R))

private def oscillatorDensityDb (ω t a b : ℝ) : ℝ :=
  let R := oscillatorRadius ω a b
  let C := oscillatorFactor ω a b
  let A := -oscillatorH ω a * Real.exp (2*b)
  let f := fun q => hartmanWatson q t
  A*C*f R + C*(deriv f R*R)

private def oscillatorDensityDbb (ω t a b : ℝ) : ℝ :=
  let R := oscillatorRadius ω a b
  let A := -oscillatorH ω a * Real.exp (2*b)
  let f := fun q => hartmanWatson q t
  oscillatorFactor ω a b * ((A^2+2*A)*f R + (2*A+1)*R*deriv f R + R^2*deriv (deriv f) R)

set_option maxHeartbeats 1300000 in
private theorem standardOscillatorDensity_derivatives {ω a t : ℝ} (hω : 0 < ω) (ha : 0 < a) (ht : 0 < t)
    (b : ℝ) (hHW : HartmanWatsonHeatEquation) :
    HasDerivAt (fun s => standardOscillatorDensity s ω (a,b)) (oscillatorDensityDt ω t a b) t ∧
    HasDerivAt (fun s => standardOscillatorDensity t ω (s,b)) (oscillatorDensityDa ω t a b) a ∧
    HasDerivAt (fun z => standardOscillatorDensity t ω (a,z)) (oscillatorDensityDb ω t a b) b ∧
    HasDerivAt (deriv (fun z => standardOscillatorDensity t ω (a,z))) (oscillatorDensityDbb ω t a b) b := by
  let H := oscillatorH ω a
  let S := oscillatorS ω a
  let R := oscillatorRadius ω a
  let C := oscillatorFactor ω a
  let I := fun q => hartmanWatson q t
  let A := fun z => -H*Real.exp (2*z)
  let E := Real.exp (2*b)
  have hSinh : 0 < Real.sinh (ω*a) := Real.sinh_pos_iff.mpr (mul_pos hω ha)
  have hR (z : ℝ) : 0 < R z := mul_pos (div_pos hω hSinh) (Real.exp_pos _)
  have hG (z : ℝ) : HasDerivAt (fun x => standardOscillatorDensity t ω (a,x))
      (A z*C z*I (R z)+C z*(deriv I (R z)*R z)) z := by
    have hIC := ((hHW (R z) (hR z) t ht).1.hasDerivAt.comp z
      (oscillatorRadius_deriv_endpoint ω a z))
    have hCC := (oscillatorFactor_deriv_endpoint ω a z).mul hIC
    exact hCC.congr_of_eventuallyEq (Eventually.of_forall fun x => standardOscillatorDensity_eq ha t ω x)
  have heq : deriv (fun z => standardOscillatorDensity t ω (a,z)) =
      fun z => A z*C z*I (R z)+C z*(deriv I (R z)*R z) := funext fun z => (hG z).deriv
  have hTime : HasDerivAt (fun s => standardOscillatorDensity s ω (a,b))
      (C b * ((R b^2 * deriv (deriv I) (R b) + R b * deriv I (R b) - R b^2 * I (R b))/2)) t := by
    have hh := ((hHW (R b) (hR b) t ht).2.2).const_mul (C b)
    exact hh.congr_of_eventuallyEq (Eventually.of_forall fun s => standardOscillatorDensity_eq ha s ω b)
  have hArea : HasDerivAt (fun s => standardOscillatorDensity t ω (s,b))
      ((-H + S^2*(1+E)/2)*C b*I (R b)+C b*(deriv I (R b)*(-H*R b))) a := by
    have hIC := (hHW (R b) (hR b) t ht).1.hasDerivAt.comp a
      (oscillatorRadius_deriv_area hω ha b)
    have hh := (oscillatorFactor_deriv_area hω ha b).mul hIC
    apply hh.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds ha] with s hs
    exact standardOscillatorDensity_eq hs t ω b
  have hA : HasDerivAt A (2*A b) b := by
    have hh := ((Real.hasDerivAt_exp (2*b)).comp b ((hasDerivAt_id b).const_mul 2)).const_mul (-H)
    refine hh.congr_deriv ?_
    dsimp only [A]
    ring
  have hC := (oscillatorFactor_deriv_endpoint ω a b)
  have hCr := ((hHW (R b) (hR b) t ht).1.hasDerivAt.comp b (oscillatorRadius_deriv_endpoint ω a b))
  have hCrr := ((hHW (R b) (hR b) t ht).2.1.hasDerivAt.comp b (oscillatorRadius_deriv_endpoint ω a b))
  have hNext := ((hA.mul hC).mul hCr).add (hC.mul (hCrr.mul (oscillatorRadius_deriv_endpoint ω a b)))
  have hSec : HasDerivAt (deriv (fun z => standardOscillatorDensity t ω (a,z)))
      (C b * ((A b^2+2*A b)*I (R b) + (2*A b+1)*R b*deriv I (R b) +
        R b^2*deriv (deriv I) (R b))) b := by
    rw [heq]
    refine hNext.congr_deriv ?_
    change ((2*A b*C b+A b*(A b*C b))*I (R b)+ A b*C b*(deriv I (R b)*R b)) +
      ((A b*C b)*(deriv I (R b)*R b)+C b*((deriv (deriv I) (R b)*R b)*R b+
      deriv I (R b)*R b)) = _
    ring
  exact ⟨hTime,hArea,hG b,hSec⟩

/-- The standard oscillator density solves the forward equation of the killed Brownian area
and endpoint diffusion whenever the Hartman–Watson kernel satisfies its heat equation. -/
theorem standardOscillatorDensity_forward {ω a t : ℝ} (hω : 0 < ω) (ha : 0 < a) (ht : 0 < t)
    (b : ℝ) (hHW : HartmanWatsonHeatEquation) :
    deriv (fun s => standardOscillatorDensity s ω (a,b)) t =
      (deriv (deriv (fun z => standardOscillatorDensity t ω (a,z))) b)/2 -
        Real.exp (2*b) * deriv (fun s => standardOscillatorDensity t ω (s,b)) a -
        (ω^2/2) * Real.exp (4*b) * standardOscillatorDensity t ω (a,b) := by
  let H := oscillatorH ω a
  let S := oscillatorS ω a
  let R := oscillatorRadius ω a
  let C := oscillatorFactor ω a
  let I := fun q => hartmanWatson q t
  let A := fun z => -H*Real.exp (2*z)
  let E := Real.exp (2*b)
  have hSinh : 0 < Real.sinh (ω*a) := Real.sinh_pos_iff.mpr (mul_pos hω ha)
  obtain ⟨hTime,hArea,_,hSec⟩ := standardOscillatorDensity_derivatives hω ha ht b hHW
  have hE : Real.exp (4*b) = E^2 := by
    dsimp only [E]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hR₂ : R b^2 = S^2*E := by
    dsimp only [R,oscillatorRadius,S,E]
    rw [mul_pow,pow_two (Real.exp b), ← Real.exp_add, two_mul]
  have hH₂ : H^2 - ω^2 = S^2 := oscillatorH_square _ _ hSinh.ne'
  rw [hTime.deriv,hArea.deriv,hSec.deriv,standardOscillatorDensity_eq ha,hE]
  change C b * ((R b^2 * deriv (deriv I) (R b) + R b * deriv I (R b) - R b^2 * I (R b))/2) =
    (C b * ((A b^2+2*A b)*I (R b) + (2*A b+1)*R b*deriv I (R b) +
      R b^2*deriv (deriv I) (R b)))/2 -
      E*((-H + S^2*(1+E)/2)*C b*I (R b)+C b*(deriv I (R b)*(-H*R b))) -
      (ω^2/2)*E^2*(C b*I (R b))
  dsimp only [A]
  rw [hR₂]
  linear_combination -(E^2 * C b * I (R b) / 2)*hH₂

theorem standardOscillatorDensity_differentiableAt {ω t a : ℝ} (hω : 0 < ω) (ht : 0 < t)
    (ha : 0 < a) (b : ℝ) (hHW : HartmanWatsonHeatEquation) :
    DifferentiableAt ℝ (fun s => standardOscillatorDensity s ω (a,b)) t ∧
    DifferentiableAt ℝ (fun s => standardOscillatorDensity t ω (s,b)) a ∧
    DifferentiableAt ℝ (fun z => standardOscillatorDensity t ω (a,z)) b ∧
    DifferentiableAt ℝ (deriv (fun z => standardOscillatorDensity t ω (a,z))) b := by
  obtain ⟨hTime,hArea,hEnd,hEndEnd⟩ := standardOscillatorDensity_derivatives hω ha ht b hHW
  exact ⟨hTime.differentiableAt,hArea.differentiableAt,hEnd.differentiableAt,hEndEnd.differentiableAt⟩

set_option maxHeartbeats 2400000 in
/-- Local joint regularity of the density and its partial derivatives on the positive
time and area domain. -/
theorem continuousAt_standardOscillatorDensity_derivatives {ω t a : ℝ} (hω : 0 < ω)
    (ht : 0 < t) (ha : 0 < a) (b : ℝ) (hHW : HartmanWatsonHeatEquation)
    (hCont : ∀ r > 0, ∀ s > 0,
      ContinuousAt (fun p : ℝ × ℝ => hartmanWatson p.1 p.2) (r,s) ∧
      ContinuousAt (fun p : ℝ × ℝ => deriv (fun q => hartmanWatson q p.2) p.1) (r,s) ∧
      ContinuousAt (fun p : ℝ × ℝ => deriv (deriv (fun q => hartmanWatson q p.2)) p.1) (r,s)) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ => standardOscillatorDensity p.1 ω p.2) (t,a,b) ∧
    ContinuousAt (fun p : ℝ × ℝ × ℝ => deriv (fun s => standardOscillatorDensity s ω p.2) p.1) (t,a,b) ∧
    ContinuousAt (fun p : ℝ × ℝ × ℝ => deriv (fun s => standardOscillatorDensity p.1 ω (s,p.2.2)) p.2.1)
      (t,a,b) ∧
    ContinuousAt (fun p : ℝ × ℝ × ℝ => deriv (fun z => standardOscillatorDensity p.1 ω (p.2.1,z)) p.2.2)
      (t,a,b) ∧
    ContinuousAt (fun p : ℝ × ℝ × ℝ =>
      deriv (deriv (fun z => standardOscillatorDensity p.1 ω (p.2.1,z))) p.2.2) (t,a,b) := by
  let p₀ := (t,a,b)
  have hs : Real.sinh (ω*a) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hω ha)).ne'
  have hA : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.2.1) p₀ := by fun_prop
  have hB : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.2.2) p₀ := by fun_prop
  have hT : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.1) p₀ := by fun_prop
  have hS : ContinuousAt (fun p : ℝ × ℝ × ℝ => oscillatorS ω p.2.1) p₀ := by
    unfold oscillatorS
    fun_prop
  have hH : ContinuousAt (fun p : ℝ × ℝ × ℝ => oscillatorH ω p.2.1) p₀ := by
    unfold oscillatorH
    fun_prop
  have hR : ContinuousAt (fun p : ℝ × ℝ × ℝ => oscillatorRadius ω p.2.1 p.2.2) p₀ := by
    unfold oscillatorRadius
    fun_prop
  have hFactor : ContinuousAt (fun p : ℝ × ℝ × ℝ => oscillatorFactor ω p.2.1 p.2.2) p₀ := by
    unfold oscillatorFactor
    fun_prop
  have hE : ContinuousAt (fun p : ℝ × ℝ × ℝ => Real.exp (2*p.2.2)) p₀ := (hB.const_mul 2).rexp
  have hCoef : ContinuousAt (fun p : ℝ × ℝ × ℝ => -oscillatorH ω p.2.1 * Real.exp (2*p.2.2)) p₀ :=
    hH.neg.mul hE
  have hRpos : 0 < oscillatorRadius ω a b :=
    mul_pos (div_pos hω (Real.sinh_pos_iff.mpr (mul_pos hω ha))) (Real.exp_pos b)
  obtain ⟨hI₀,hI₁,hI₂⟩ := hCont _ hRpos t ht
  have hI₀ := hI₀.comp (x := p₀) (hR.prodMk hT)
  have hI₁ := hI₁.comp (x := p₀) (hR.prodMk hT)
  have hI₂ := hI₂.comp (x := p₀) (hR.prodMk hT)
  change ContinuousAt (fun p : ℝ × ℝ × ℝ => hartmanWatson (oscillatorRadius ω p.2.1 p.2.2) p.1) p₀ at hI₀
  change ContinuousAt (fun p : ℝ × ℝ × ℝ =>
    deriv (fun q => hartmanWatson q p.1) (oscillatorRadius ω p.2.1 p.2.2)) p₀ at hI₁
  change ContinuousAt (fun p : ℝ × ℝ × ℝ =>
    deriv (deriv (fun q => hartmanWatson q p.1)) (oscillatorRadius ω p.2.1 p.2.2)) p₀ at hI₂
  have hU : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 p₀, 0 < p.1 ∧ 0 < p.2.1 := by
    have hTpos : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 p₀, 0 < p.1 := hT (Ioi_mem_nhds ht)
    have hApos : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 p₀, 0 < p.2.1 := hA (Ioi_mem_nhds ha)
    exact hTpos.and hApos
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply (hFactor.mul hI₀).congr
    filter_upwards [hU] with p hp
    exact (standardOscillatorDensity_eq hp.2 p.1 ω p.2.2).symm
  · have h : ContinuousAt (fun p : ℝ × ℝ × ℝ => oscillatorDensityDt ω p.1 p.2.1 p.2.2) p₀ := by
      dsimp only [oscillatorDensityDt]
      exact hFactor.mul ((((hR.pow 2).mul hI₂).add (hR.mul hI₁)).sub
        ((hR.pow 2).mul hI₀) |>.div_const 2)
    apply h.congr
    filter_upwards [hU] with p hp
    exact (standardOscillatorDensity_derivatives hω hp.2 hp.1 _ hHW).1.deriv.symm
  · have h : ContinuousAt (fun p : ℝ × ℝ × ℝ => oscillatorDensityDa ω p.1 p.2.1 p.2.2) p₀ := by
      dsimp only [oscillatorDensityDa]
      exact ((((hH.neg.add (((hS.pow 2).mul (hE.const_add 1)).div_const 2)).mul hFactor).mul hI₀)).add
        (hFactor.mul (hI₁.mul (hH.neg.mul hR)))
    apply h.congr
    filter_upwards [hU] with p hp
    exact (standardOscillatorDensity_derivatives hω hp.2 hp.1 _ hHW).2.1.deriv.symm
  · have h : ContinuousAt (fun p : ℝ × ℝ × ℝ => oscillatorDensityDb ω p.1 p.2.1 p.2.2) p₀ := by
      dsimp only [oscillatorDensityDb]
      exact ((hCoef.mul hFactor).mul hI₀).add (hFactor.mul (hI₁.mul hR))
    apply h.congr
    filter_upwards [hU] with p hp
    exact (standardOscillatorDensity_derivatives hω hp.2 hp.1 _ hHW).2.2.1.deriv.symm
  · have h : ContinuousAt (fun p : ℝ × ℝ × ℝ => oscillatorDensityDbb ω p.1 p.2.1 p.2.2) p₀ := by
      dsimp only [oscillatorDensityDbb]
      exact hFactor.mul (((((hCoef.pow 2).add (hCoef.const_mul 2)).mul hI₀).add
        ((((hCoef.const_mul 2).add_const 1).mul hR).mul hI₁)).add ((hR.pow 2).mul hI₂))
    apply h.congr
    filter_upwards [hU] with p hp
    exact (standardOscillatorDensity_derivatives hω hp.2 hp.1 _ hHW).2.2.2.deriv.symm

end KPZJT.Geometry
