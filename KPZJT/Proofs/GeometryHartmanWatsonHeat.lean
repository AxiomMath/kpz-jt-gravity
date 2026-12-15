import KPZJT.Proofs.GeometryOscillatorPDE
import KPZJT.Proofs.GeometryHartmanWatson
import KPZJT.Proofs.GeometryRealBessel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace KPZJT.Geometry

private def heatGaussian (t z : ℝ) : ℝ := Real.exp ((Real.pi^2-z^2)/(2*t)) / Real.sqrt t

private def heatSin (t z : ℝ) : ℝ := heatGaussian t z * Real.sin (Real.pi*z/t)

private def heatCos (t z : ℝ) : ℝ := heatGaussian t z * Real.cos (Real.pi*z/t)

private def heatSinDz (t z : ℝ) : ℝ := -z/t * heatSin t z + Real.pi/t * heatCos t z

private def heatSinDzz (t z : ℝ) : ℝ :=
  ((z/t)^2 - 1/t - (Real.pi/t)^2)*heatSin t z -
    2*(z/t)*(Real.pi/t)*heatCos t z

private theorem heatGaussian_dz (t z : ℝ) :
    HasDerivAt (heatGaussian t) (-z/t * heatGaussian t z) z := by
  have h := (((((hasDerivAt_id z).pow 2).const_sub (Real.pi^2)).div_const (2*t)).exp).div_const
    (Real.sqrt t)
  refine h.congr_deriv ?_
  simp only [heatGaussian, Pi.pow_apply, id_eq, pow_one, Nat.cast_ofNat, mul_one]
  ring

private theorem heatGaussian_dt {t : ℝ} (ht : 0 < t) (z : ℝ) :
    HasDerivAt (fun q => heatGaussian q z)
      (heatGaussian t z * ((z^2 - Real.pi^2)/(2*t^2) - 1/(2*t))) t := by
  have h := ((((hasDerivAt_const t (Real.pi^2-z^2)).div ((hasDerivAt_id t).const_mul 2)
    (show 2*t ≠ 0 from (mul_pos two_pos ht).ne')).exp).div (Real.hasDerivAt_sqrt ht.ne')
    (Real.sqrt_pos.mpr ht).ne')
  refine h.congr_deriv ?_
  simp only [heatGaussian,Pi.div_apply,id_eq,mul_one,zero_mul,zero_sub]
  have hs := (Real.sqrt_pos.mpr ht).ne'
  field_simp [ht.ne',hs]
  rw [Real.sq_sqrt ht.le]
  ring

private theorem heatSin_dz (t z : ℝ) : HasDerivAt (heatSin t) (heatSinDz t z) z := by
  have h := (heatGaussian_dz t z).mul ((((hasDerivAt_id z).const_mul Real.pi).div_const t).sin)
  refine h.congr_deriv ?_
  simp only [heatSinDz,heatSin,heatCos,id_eq,mul_one]
  ring

private theorem heatCos_dz (t z : ℝ) : HasDerivAt (heatCos t)
    (-z/t * heatCos t z - Real.pi/t * heatSin t z) z := by
  have h := (heatGaussian_dz t z).mul ((((hasDerivAt_id z).const_mul Real.pi).div_const t).cos)
  refine h.congr_deriv ?_
  simp only [heatSin,heatCos,id_eq,mul_one]
  ring

private theorem heatSin_dzz (t z : ℝ) : HasDerivAt (heatSinDz t) (heatSinDzz t z) z := by
  have h := (((hasDerivAt_id z).neg.div_const t).mul (heatSin_dz t z)).add
    ((heatCos_dz t z).const_mul (Real.pi/t))
  refine h.congr_deriv ?_
  simp only [heatSinDz,heatSinDzz,Pi.neg_apply,id_eq]
  ring

private theorem heatSin_dt {t : ℝ} (ht : 0 < t) (z : ℝ) :
    HasDerivAt (fun q => heatSin q z) (heatSinDzz t z/2) t := by
  have h := (heatGaussian_dt ht z).mul
    ((((hasDerivAt_const t (Real.pi*z)).div (hasDerivAt_id t) ht.ne')).sin)
  refine h.congr_deriv ?_
  simp only [heatSinDzz, heatSin, heatCos, Pi.div_apply, id_eq, mul_one, zero_mul, zero_sub]
  ring

private def hwRadiusKernel (r z : ℝ) : ℝ := r * Real.sinh z * Real.exp (-r*Real.cosh z)

private def hwRadiusKernelDr (r z : ℝ) : ℝ :=
  (1-r*Real.cosh z)*Real.sinh z*Real.exp (-r*Real.cosh z)

private def hwRadiusKernelDrr (r z : ℝ) : ℝ :=
  (r*Real.cosh z^2-2*Real.cosh z)*Real.sinh z*Real.exp (-r*Real.cosh z)

private def hwRadiusKernelDz (r z : ℝ) : ℝ :=
  r*(Real.cosh z-r*Real.sinh z^2)*Real.exp (-r*Real.cosh z)

private def hwRadiusKernelDzz (r z : ℝ) : ℝ :=
  r*(Real.sinh z-3*r*Real.sinh z*Real.cosh z+r^2*Real.sinh z^3)*Real.exp (-r*Real.cosh z)

private theorem hwRadiusKernel_dz (r z : ℝ) :
    HasDerivAt (hwRadiusKernel r) (hwRadiusKernelDz r z) z := by
  have h := ((Real.hasDerivAt_sinh z).const_mul r).mul
    (((Real.hasDerivAt_cosh z).const_mul (-r)).exp)
  refine h.congr_deriv ?_
  simp only [hwRadiusKernelDz]
  ring

private theorem hwRadiusKernel_dzz (r z : ℝ) :
    HasDerivAt (hwRadiusKernelDz r) (hwRadiusKernelDzz r z) z := by
  have hA := (Real.hasDerivAt_cosh z).sub (((Real.hasDerivAt_sinh z).pow 2).const_mul r)
  have h := (hA.const_mul r).mul (((Real.hasDerivAt_cosh z).const_mul (-r)).exp)
  refine h.congr_deriv ?_
  simp only [hwRadiusKernelDzz,Pi.sub_apply,Pi.pow_apply,pow_one,Nat.cast_ofNat]
  ring

private theorem hwRadiusKernel_dr (r z : ℝ) :
    HasDerivAt (fun q => hwRadiusKernel q z) (hwRadiusKernelDr r z) r := by
  have h := ((hasDerivAt_id r).mul_const (Real.sinh z)).mul
    ((((hasDerivAt_id r).neg).mul_const (Real.cosh z)).exp)
  refine h.congr_deriv ?_
  simp only [hwRadiusKernelDr,Pi.neg_apply,id_eq,one_mul]
  ring

private theorem hwRadiusKernel_drr (r z : ℝ) :
    HasDerivAt (fun q => hwRadiusKernelDr q z) (hwRadiusKernelDrr r z) r := by
  have h := ((((hasDerivAt_id r).mul_const (Real.cosh z)).const_sub 1).mul_const (Real.sinh z))
    |>.mul ((((hasDerivAt_id r).neg).mul_const (Real.cosh z)).exp)
  refine h.congr_deriv ?_
  simp only [hwRadiusKernelDrr,Pi.neg_apply,id_eq,one_mul]
  ring

private theorem hwRadiusKernel_Dzz_eq (r z : ℝ) :
    hwRadiusKernelDzz r z = r^2*hwRadiusKernelDrr r z + r*hwRadiusKernelDr r z - r^2*hwRadiusKernel r z := by
  simp only [hwRadiusKernelDzz,hwRadiusKernelDrr,hwRadiusKernelDr,hwRadiusKernel]
  have h := Real.cosh_sq_sub_sinh_sq z
  linear_combination -r^3*Real.sinh z*Real.exp (-r*Real.cosh z)*h

private theorem hartmanWatson_eq_heatSin_integral (r t : ℝ) :
    hartmanWatson r t = (Real.sqrt (2*Real.pi^3))⁻¹ * ∫ z in Ioi (0 : ℝ),
      heatSin t z * hwRadiusKernel r z := by
  rw [hartmanWatson, Real.sqrt_mul (show 0 ≤ 2*Real.pi^3 by positivity), ← integral_const_mul,
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z hz
  change r * Real.exp (Real.pi^2/(2*t)) / (Real.sqrt (2*Real.pi^3) * Real.sqrt t) *
    (Real.exp (-z^2/(2*t)-r*Real.cosh z)*Real.sinh z*Real.sin (Real.pi*z/t)) =
    (Real.sqrt (2*Real.pi^3))⁻¹ * (heatSin t z * hwRadiusKernel r z)
  simp only [heatSin,heatGaussian,hwRadiusKernel,sub_eq_add_neg,add_div,Real.exp_add]
  ring

private theorem exp_abs_le_two_cosh_heat (z : ℝ) : Real.exp |z| ≤ 2*Real.cosh z := by
  rw [Real.cosh_eq]
  rcases le_or_gt 0 z with h | h
  · rw [abs_of_nonneg h]
    linarith [Real.exp_pos (-z)]
  · rw [abs_of_neg h]
    linarith [Real.exp_pos z]

private theorem cosh_le_exp_abs_heat (z : ℝ) : Real.cosh z ≤ Real.exp |z| := by
  rw [Real.cosh_eq]
  linarith [Real.exp_le_exp.mpr (le_abs_self z), Real.exp_le_exp.mpr (neg_le_abs z)]

private theorem abs_sinh_le_cosh_heat (z : ℝ) : |Real.sinh z| ≤ Real.cosh z := by
  apply abs_le.mpr
  rw [Real.sinh_eq, Real.cosh_eq]
  constructor <;> linarith [Real.exp_pos z, Real.exp_pos (-z)]

private theorem abs_sub_le_add_heat (x y : ℝ) : |x-y| ≤ |x|+|y| := by
  simpa only [Real.norm_eq_abs] using norm_sub_le x y

private def heatEnvelope (c z : ℝ) : ℝ := Real.cosh z^5 * Real.exp (-c*Real.cosh z)

private theorem heatEnvelope_integrable {c : ℝ} (hc : 0 < c) : Integrable (heatEnvelope c) := by
  have hI := (integrable_realBesselK_integrand (5 : ℝ) hc).const_mul 2
  refine hI.mono' (by unfold heatEnvelope; fun_prop) (ae_of_all _ fun z => ?_)
  unfold heatEnvelope
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hC : Real.cosh z^5 ≤ 2*Real.cosh (5*z) := by
    calc
      _ ≤ Real.exp |z|^5 := pow_le_pow_left₀ (Real.cosh_pos _).le (cosh_le_exp_abs_heat z) _
      _ = Real.exp |5*z| := by rw [← Real.exp_nat_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
      _ ≤ _ := exp_abs_le_two_cosh_heat _
  calc
    _ ≤ (2*Real.cosh (5*z)) * Real.exp (-c*Real.cosh z) := mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
    _ = _ := by ring

private theorem heatEnvelope_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (heatEnvelope c) atTop (𝓝 0) := by
  have hC : Tendsto Real.cosh atTop atTop := by
    apply tendsto_atTop_mono' _ _ ((Real.tendsto_exp_atTop).atTop_mul_const
      (show 0 < (2 : ℝ)⁻¹ by norm_num))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    have hh := exp_abs_le_two_cosh_heat z
    rw [abs_of_nonneg hz] at hh
    linarith
  have hT := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 5).comp (hC.const_mul_atTop hc)
  have hh := hT.const_mul ((c^5)⁻¹)
  have hEq (z : ℝ) : (c^5)⁻¹ * ((c*Real.cosh z)^5*Real.exp (-(c*Real.cosh z))) =
      heatEnvelope c z := by
    unfold heatEnvelope
    rw [neg_mul]
    field_simp [hc.ne']
  simpa only [mul_zero] using hh.congr hEq

private def waveBound (m : ℝ) : ℝ := Real.exp (Real.pi^2/(2*m)) / Real.sqrt m

private theorem heatGaussian_bound {m t z : ℝ} (hm : 0 < m) (hmt : m ≤ t) :
    0 ≤ heatGaussian t z ∧ heatGaussian t z ≤ waveBound m := by
  have ht : 0 < t := hm.trans_le hmt
  unfold heatGaussian waveBound
  constructor
  · positivity
  · have hE : (Real.pi^2-z^2)/(2*t) ≤ Real.pi^2/(2*m) := calc
      _ ≤ Real.pi^2/(2*t) := div_le_div_of_nonneg_right (by nlinarith [sq_nonneg z]) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    calc
      _ ≤ Real.exp (Real.pi^2/(2*m)) / Real.sqrt t :=
        div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hE) (Real.sqrt_nonneg _)
      _ ≤ _ := div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.sqrt_pos.mpr hm)
        (Real.sqrt_le_sqrt hmt)

private theorem heatWave_bounds {m t z : ℝ} (hm : 0 < m) (hmt : m ≤ t) (hz : 0 ≤ z) :
    let A := waveBound m * (1+(2+Real.pi)/m + 1/m + ((2+Real.pi)/m)^2)
    |heatSin t z| ≤ A*Real.cosh z^2 ∧
    |heatSinDz t z| ≤ A*Real.cosh z^2 ∧
    |heatSinDzz t z| ≤ A*Real.cosh z^2 := by
  let c := Real.cosh z
  let X := (2+Real.pi)/m
  let B := waveBound m
  have hB : 0 < B := by unfold B waveBound; positivity
  have hX : 0 ≤ X := by unfold X; positivity
  have hc : 1 ≤ c := Real.one_le_cosh _
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hc₂ : c ≤ c^2 := by nlinarith
  have hOne : 1 ≤ c^2 := hc.trans hc₂
  have hT : 0 < t := hm.trans_le hmt
  have hG := heatGaussian_bound (z := z) hm hmt
  have hS : |heatSin t z| ≤ B := by
    rw [heatSin, abs_mul, abs_of_nonneg hG.1]
    exact (mul_le_of_le_one_right hG.1 (Real.abs_sin_le_one _)).trans hG.2
  have hC : |heatCos t z| ≤ B := by
    rw [heatCos, abs_mul, abs_of_nonneg hG.1]
    exact (mul_le_of_le_one_right hG.1 (Real.abs_cos_le_one _)).trans hG.2
  have hz' : z ≤ 2*c := by
    have hzexp := Real.add_one_le_exp z
    have he := exp_abs_le_two_cosh_heat z
    rw [abs_of_nonneg hz] at he
    linarith
  have hsum : z/t + Real.pi/t ≤ X*c := by
    rw [← add_div]
    calc
      _ ≤ (z+Real.pi)/m := div_le_div_of_nonneg_left (by positivity) hm hmt
      _ ≤ ((2+Real.pi)*c)/m := div_le_div_of_nonneg_right
        (by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hc)]) hm.le
      _ = _ := by dsimp only [X]; ring
  have hInv : 1/t ≤ 1/m := one_div_le_one_div_of_le hm hmt
  have hDt : |heatSinDz t z| ≤ B*(X*c) := by
    unfold heatSinDz
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_div, abs_div, abs_neg, abs_of_nonneg hz,
      abs_of_pos Real.pi_pos, abs_of_pos hT]
    calc
      _ ≤ (z/t)*B + (Real.pi/t)*B := by gcongr
      _ = B*(z/t+Real.pi/t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum hB.le
  have hDtt : |heatSinDzz t z| ≤ B*(1/m+(X*c)^2) := by
    let k := (z/t)^2-1/t-(Real.pi/t)^2
    have hk : |k| ≤ (z/t)^2+1/t+(Real.pi/t)^2 := by
      have hb := abs_sub_le_add_heat ((z/t)^2-1/t) ((Real.pi/t)^2)
      have ha := abs_sub_le_add_heat ((z/t)^2) (1/t)
      rw [abs_of_nonneg (sq_nonneg (z/t)), abs_of_nonneg (one_div_nonneg.mpr hT.le)] at ha
      rw [abs_of_nonneg (show 0 ≤ (Real.pi/t)^2 from sq_nonneg _)] at hb
      exact hb.trans (add_le_add ha le_rfl)
    have hmul : 0 ≤ 2*(z/t)*(Real.pi/t) := by positivity
    unfold heatSinDzz
    refine (abs_sub_le_add_heat _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hmul]
    calc
      _ ≤ ((z/t)^2+1/t+(Real.pi/t)^2)*B + 2*(z/t)*(Real.pi/t)*B := by
        exact add_le_add (mul_le_mul hk hS (abs_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left hC hmul)
      _ = B*(1/t+(z/t+Real.pi/t)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add hInv (pow_le_pow_left₀ (by positivity) hsum 2)) hB.le
  change |heatSin t z| ≤ B*(1+X+1/m+X^2)*c^2 ∧
    |heatSinDz t z| ≤ B*(1+X+1/m+X^2)*c^2 ∧
    |heatSinDzz t z| ≤ B*(1+X+1/m+X^2)*c^2
  have h1 : 0 ≤ 1/m := by positivity
  refine ⟨hS.trans ?_, hDt.trans ?_, hDtt.trans ?_⟩ <;>
    rw [mul_assoc]
  · nth_rw 1 [← mul_one B]
    apply mul_le_mul_of_nonneg_left _ hB.le
    calc
      1 ≤ c^2 := hOne
      _ ≤ _ := le_mul_of_one_le_left (sq_nonneg c) (by linarith [sq_nonneg X])
  · calc
      _ ≤ B*(X*c^2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc₂ hX) hB.le
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg X]) (sq_nonneg c)) hB.le
  · have hL := mul_le_mul_of_nonneg_left hOne h1
    apply mul_le_mul_of_nonneg_left _ hB.le
    rw [mul_one] at hL
    rw [mul_pow]
    calc
      _ ≤ (1/m)*c^2 + X^2*c^2 := add_le_add hL le_rfl
      _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg c)

private theorem radiusKernel_bounds {l h r z : ℝ} (hl : 0 < l) (hlr : l ≤ r) (hrh : r ≤ h) :
    let B := h+(1+h)+(h+2)+h*(1+h)+h*(1+3*h+h^2)
    let P := B*Real.cosh z^3*Real.exp (-l*Real.cosh z)
    |hwRadiusKernel r z| ≤ P ∧ |hwRadiusKernelDr r z| ≤ P ∧ |hwRadiusKernelDrr r z| ≤ P ∧
      |hwRadiusKernelDz r z| ≤ P ∧ |hwRadiusKernelDzz r z| ≤ P := by
  let c := Real.cosh z
  let s := Real.sinh z
  let B := h+(1+h)+(h+2)+h*(1+h)+h*(1+3*h+h^2)
  let P := B*c^3*Real.exp (-l*c)
  have hr : 0 < r := hl.trans_le hlr
  have hh : 0 < h := hr.trans_le hrh
  have hc : 1 ≤ c := Real.one_le_cosh _
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hc₂ : c ≤ c^2 := by nlinarith
  have hc₃ : c^2 ≤ c^3 := by nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hc)]
  have hS : |s| ≤ c := abs_sinh_le_cosh_heat _
  have hExp : Real.exp (-r*c) ≤ Real.exp (-l*c) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hlr) hc0)
  have hK (k : ℝ) (hk : k ≤ B) (hf : ℝ) (hF : |hf| ≤ k*c^3) :
      |hf * Real.exp (-r*c)| ≤ P := by
    rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul ((hF.trans (mul_le_mul_of_nonneg_right hk (pow_nonneg hc0 _))))
      hExp (Real.exp_pos _).le (by unfold B; positivity)
  change |r*s*Real.exp (-r*c)| ≤ P ∧ |(1-r*c)*s*Real.exp (-r*c)| ≤ P ∧
    |(r*c^2-2*c)*s*Real.exp (-r*c)| ≤ P ∧ |r*(c-r*s^2)*Real.exp (-r*c)| ≤ P ∧
    |r*(s-3*r*s*c+r^2*s^3)*Real.exp (-r*c)| ≤ P
  have hB₁ : 0 ≤ h*(1+h) := by positivity
  have hB₂ : 0 ≤ h*(1+3*h+h^2) := by positivity
  refine ⟨hK h (by dsimp [B]; linarith) _ ?_,
    hK (1+h) (by dsimp [B]; linarith) _ ?_, hK (h+2) (by dsimp [B]; linarith) _ ?_,
    hK (h*(1+h)) (by dsimp [B]; linarith) _ ?_, hK (h*(1+3*h+h^2)) (by dsimp [B]; linarith) _ ?_⟩
  · rw [abs_mul,abs_of_pos hr]
    exact mul_le_mul hrh (hS.trans (hc₂.trans hc₃)) (abs_nonneg _) hh.le
  · rw [abs_mul]
    have hL : |1-r*c| ≤ (1+h)*c := calc
      _ ≤ |(1:ℝ)| + |r*c| := abs_sub_le_add_heat _ _
      _ = 1+r*c := by rw [abs_one, abs_of_nonneg (mul_nonneg hr.le hc0)]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hrh hc0]
    exact (mul_le_mul hL hS (abs_nonneg _) (by positivity)).trans
      (by rw [mul_assoc, ← pow_two]; exact mul_le_mul_of_nonneg_left hc₃ (by positivity))
  · rw [abs_mul]
    have hL : |r*c^2-2*c| ≤ (h+2)*c^2 := calc
      _ ≤ |r*c^2| + |2*c| := abs_sub_le_add_heat _ _
      _ = r*c^2 + 2*c := by rw [abs_of_nonneg (by positivity : 0 ≤ r*c^2), abs_of_nonneg (by positivity : 0 ≤ 2*c)]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hrh (sq_nonneg c)]
    exact (mul_le_mul hL hS (abs_nonneg _) (by positivity)).trans_eq (by ring)
  · rw [abs_mul, abs_of_pos hr]
    have hL : |c-r*s^2| ≤ (1+h)*c^2 := calc
      _ ≤ |c| + |r*s^2| := abs_sub_le_add_heat _ _
      _ = c + r*s^2 := by rw [abs_of_nonneg hc0, abs_of_nonneg (by positivity : 0 ≤ r*s^2)]
      _ ≤ c + h*c^2 := by
        apply add_le_add le_rfl
        apply mul_le_mul hrh _ (sq_nonneg _) hh.le
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hS 2
      _ ≤ _ := by linarith
    calc
      _ ≤ h*((1+h)*c^2) := mul_le_mul hrh hL (abs_nonneg _) hh.le
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hc₃ (by positivity)
  · rw [abs_mul, abs_of_pos hr]
    have hL : |s-3*r*s*c+r^2*s^3| ≤ (1+3*h+h^2)*c^3 := by
      calc
        _ ≤ |s-3*r*s*c| + |r^2*s^3| := abs_add_le _ _
        _ ≤ (|s|+|3*r*s*c|) + |r^2*s^3| := add_le_add (abs_sub_le_add_heat _ _) le_rfl
        _ = |s| + 3*r * |s| * c + r^2 * |s|^3 := by
          simp only [abs_mul, abs_pow, abs_of_pos hr, abs_of_nonneg hc0, abs_of_nonneg (by norm_num : 0 ≤ (3 : ℝ))]
        _ ≤ c + 3*h*c*c + h^2*c^3 := by gcongr
        _ ≤ _ := by
          have hC := mul_le_mul_of_nonneg_left hc₃ (show 0 ≤ 3*h by positivity)
          rw [pow_two] at hC
          linarith [hc₂.trans hc₃]
    exact (mul_le_mul hrh hL (abs_nonneg _) hh.le).trans_eq (by ring)

private def waveDerivatives (t : ℝ) : List (ℝ → ℝ) := [heatSin t,heatSinDz t,heatSinDzz t]

private def kernelDerivatives (r : ℝ) : List (ℝ → ℝ) :=
  [hwRadiusKernel r,hwRadiusKernelDr r,hwRadiusKernelDrr r,hwRadiusKernelDz r,hwRadiusKernelDzz r]

private def jointEnvelopeFactor (m h : ℝ) : ℝ :=
  (waveBound m * (1+(2+Real.pi)/m + 1/m + ((2+Real.pi)/m)^2)) *
    (h+(1+h)+(h+2)+h*(1+h)+h*(1+3*h+h^2))

private theorem waveKernel_bound {m t l r h : ℝ} (hm : 0 < m) (hmt : m ≤ t)
    (hl : 0 < l) (hlr : l ≤ r) (hrh : r ≤ h) {g k : ℝ → ℝ}
    (hg : g ∈ waveDerivatives t) (hk : k ∈ kernelDerivatives r) {z : ℝ} (hz : 0 ≤ z) :
    ‖g z*k z‖ ≤ jointEnvelopeFactor m h * heatEnvelope l z := by
  let A := waveBound m * (1+(2+Real.pi)/m + 1/m + ((2+Real.pi)/m)^2)
  let B := h+(1+h)+(h+2)+h*(1+h)+h*(1+3*h+h^2)
  let c := Real.cosh z
  have hA : 0 ≤ A := by unfold A waveBound; positivity
  have h₁ : |g z| ≤ A*c^2 := by
    simp only [waveDerivatives, List.mem_cons, List.not_mem_nil, or_false] at hg
    have hW := heatWave_bounds hm hmt hz
    rcases hg with rfl | rfl | rfl
    · exact hW.1
    · exact hW.2.1
    · exact hW.2.2
  have h₂ : |k z| ≤ B*c^3*Real.exp (-l*c) := by
    simp only [kernelDerivatives, List.mem_cons, List.not_mem_nil, or_false] at hk
    have hW := radiusKernel_bounds (z := z) hl hlr hrh
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact hW.1
    · exact hW.2.1
    · exact hW.2.2.1
    · exact hW.2.2.2.1
    · exact hW.2.2.2.2
  rw [Real.norm_eq_abs,abs_mul]
  calc
    _ ≤ (A*c^2)*(B*c^3*Real.exp (-l*c)) := mul_le_mul h₁ h₂ (abs_nonneg _) (mul_nonneg hA (sq_nonneg _))
    _ = _ := by change _ = (A*B)*(c^5*Real.exp (-l*c)); ring

private theorem waveDerivatives_continuous {t : ℝ} {g : ℝ → ℝ}
    (hg : g ∈ waveDerivatives t) : Continuous g := by
  simp only [waveDerivatives, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> change Continuous (fun z => _)
  all_goals simp only [heatSinDzz,heatSinDz,heatSin,heatCos,heatGaussian]; fun_prop

private theorem kernelDerivatives_continuous {r : ℝ} {k : ℝ → ℝ}
    (hk : k ∈ kernelDerivatives r) : Continuous k := by
  simp only [kernelDerivatives, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> change Continuous (fun z => _)
  all_goals simp only [hwRadiusKernel,hwRadiusKernelDr,hwRadiusKernelDrr,hwRadiusKernelDz,
    hwRadiusKernelDzz]; fun_prop

private theorem waveKernel_integrable {t r : ℝ} (ht : 0 < t) (hr : 0 < r) {g k : ℝ → ℝ}
    (hg : g ∈ waveDerivatives t) (hk : k ∈ kernelDerivatives r) :
    IntegrableOn (fun z => g z*k z) (Ioi 0) := by
  have hh := (heatEnvelope_integrable hr).const_mul (jointEnvelopeFactor t r)
  refine hh.integrableOn.mono' ((waveDerivatives_continuous hg).mul
    (kernelDerivatives_continuous hk)).aestronglyMeasurable ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun _ hz =>
    waveKernel_bound ht le_rfl hr le_rfl le_rfl hg hk hz.le

private theorem waveKernel_tendsto {t r : ℝ} (ht : 0 < t) (hr : 0 < r) {g k : ℝ → ℝ}
    (hg : g ∈ waveDerivatives t) (hk : k ∈ kernelDerivatives r) :
    Tendsto (fun z => g z*k z) atTop (𝓝 0) := by
  have hh := (heatEnvelope_tendsto hr).const_mul (jointEnvelopeFactor t r)
  rw [mul_zero] at hh
  exact squeeze_zero_norm' ((eventually_ge_atTop (0 : ℝ)).mono
    fun z hz => waveKernel_bound ht le_rfl hr le_rfl le_rfl hg hk hz) hh

set_option maxHeartbeats 450000 in
private theorem heatSinDzz_kernel_integral {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    (∫ z in Ioi (0 : ℝ), heatSinDzz t z * hwRadiusKernel r z) =
      ∫ z in Ioi (0 : ℝ), heatSin t z*hwRadiusKernelDzz r z := by
  have hW : heatSin t ∈ waveDerivatives t := by simp [waveDerivatives]
  have hW₁ : heatSinDz t ∈ waveDerivatives t := by simp [waveDerivatives]
  have hW₂ : heatSinDzz t ∈ waveDerivatives t := by simp [waveDerivatives]
  have hK : hwRadiusKernel r ∈ kernelDerivatives r := by simp [kernelDerivatives]
  have hK₁ : hwRadiusKernelDz r ∈ kernelDerivatives r := by simp [kernelDerivatives]
  have hK₂ : hwRadiusKernelDzz r ∈ kernelDerivatives r := by simp [kernelDerivatives]
  have hAtZero {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) :
      Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have hT : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hf.continuousAt.continuousWithinAt
    simpa only [h0] using hT
  have h1R : Tendsto (fun z => hwRadiusKernel r z * heatSinDz t z) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hAtZero ((kernelDerivatives_continuous hK).mul (waveDerivatives_continuous hW₁))
      (by simp [hwRadiusKernel])
  have h2R : Tendsto (fun z => heatSin t z * hwRadiusKernelDz r z) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hAtZero ((waveDerivatives_continuous hW).mul (kernelDerivatives_continuous hK₁))
      (by simp [heatSin])
  have h1 := integral_Ioi_mul_deriv_eq_deriv_mul (u := hwRadiusKernel r) (v := heatSinDz t)
    (u' := hwRadiusKernelDz r) (v' := heatSinDzz t)
    (fun z _ => hwRadiusKernel_dz r z) (fun z _ => heatSin_dzz t z)
    ((waveKernel_integrable ht hr hW₂ hK).congr (ae_of_all _ fun z => mul_comm _ _))
    ((waveKernel_integrable ht hr hW₁ hK₁).congr (ae_of_all _ fun z => mul_comm _ _))
    h1R ((waveKernel_tendsto ht hr hW₁ hK).congr (fun _ => mul_comm _ _))
  have h2 := integral_Ioi_mul_deriv_eq_deriv_mul (u := heatSin t) (v := hwRadiusKernelDz r)
    (u' := heatSinDz t) (v' := hwRadiusKernelDzz r)
    (fun z _ => heatSin_dz t z) (fun z _ => hwRadiusKernel_dzz r z)
    (waveKernel_integrable ht hr hW hK₂) (waveKernel_integrable ht hr hW₁ hK₁)
    h2R (waveKernel_tendsto ht hr hW hK₁)
  have hh (u v : ℝ → ℝ) : (∫ z in Ioi (0 : ℝ), u z * v z) = ∫ z in Ioi (0 : ℝ), v z * u z := by
    simp_rw [mul_comm]
  rw [hh (hwRadiusKernel r) (heatSinDzz t), hh (hwRadiusKernelDz r) (heatSinDz t), sub_self,
    zero_sub] at h1
  rw [sub_self, zero_sub] at h2
  exact h1.trans h2.symm

private theorem heatSin_kernel_time_deriv {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    HasDerivAt (fun t => ∫ z in Ioi (0 : ℝ), heatSin t z*hwRadiusKernel r z)
      (∫ z in Ioi (0 : ℝ), heatSinDzz t z/2*hwRadiusKernel r z) t := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let B := fun z => jointEnvelopeFactor (t/2) r * heatEnvelope r z
  let f : ℝ → ℝ → ℝ := fun q z => heatSin q z*hwRadiusKernel r z
  let f' : ℝ → ℝ → ℝ := fun q z => heatSinDzz q z/2*hwRadiusKernel r z
  have hM : ∀ q, AEStronglyMeasurable (f q) μ := by
    intro q
    exact (waveDerivatives_continuous (by simp [waveDerivatives] : heatSin q ∈ waveDerivatives q)).mul
      (kernelDerivatives_continuous (by simp [kernelDerivatives] : hwRadiusKernel r ∈ kernelDerivatives r))
      |>.aestronglyMeasurable
  have hM' : AEStronglyMeasurable (f' t) μ := by
    exact ((waveDerivatives_continuous (by simp [waveDerivatives] : heatSinDzz t ∈ waveDerivatives t)).div_const 2).mul
      (kernelDerivatives_continuous (by simp [kernelDerivatives] : hwRadiusKernel r ∈ kernelDerivatives r))
      |>.aestronglyMeasurable
  have hS : Ioi (t/2) ∈ 𝓝 t := Ioi_mem_nhds (by linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := f') (bound := B) hS
    (Eventually.of_forall hM) (waveKernel_integrable ht hr (by simp [waveDerivatives])
      (by simp [kernelDerivatives])) hM' ?_ ((heatEnvelope_integrable hr).const_mul _).integrableOn ?_).2
  · apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro z hz q hq
    have hW : heatSinDzz q ∈ waveDerivatives q := by simp [waveDerivatives]
    have hK : hwRadiusKernel r ∈ kernelDerivatives r := by simp [kernelDerivatives]
    have hB := waveKernel_bound (by positivity : 0 < t/2) (mem_Ioi.mp hq).le hr le_rfl le_rfl hW hK hz.le
    change ‖heatSinDzz q z/2*hwRadiusKernel r z‖ ≤ _
    rw [show heatSinDzz q z/2*hwRadiusKernel r z = (heatSinDzz q z*hwRadiusKernel r z)/2 by ring,
      norm_div, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    exact (div_le_self (norm_nonneg _) (by norm_num)).trans hB
  · exact ae_of_all _ fun z q hq => (heatSin_dt (lt_trans (by positivity) (mem_Ioi.mp hq)) z).mul_const _

private theorem heatSin_kernel_radius_deriv {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    {k k' : ℝ → ℝ → ℝ} (hk : ∀ q, k q ∈ kernelDerivatives q)
    (hk' : ∀ q, k' q ∈ kernelDerivatives q)
    (hd : ∀ q z, HasDerivAt (fun p => k p z) (k' q z) q) :
    HasDerivAt (fun r => ∫ z in Ioi (0 : ℝ), heatSin t z*k r z)
      (∫ z in Ioi (0 : ℝ), heatSin t z*k' r z) r := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let B := fun z => jointEnvelopeFactor t (r+1) * heatEnvelope (r/2) z
  let f : ℝ → ℝ → ℝ := fun q z => heatSin t z*k q z
  let f' : ℝ → ℝ → ℝ := fun q z => heatSin t z*k' q z
  have hW : heatSin t ∈ waveDerivatives t := by simp [waveDerivatives]
  have hM : ∀ q, AEStronglyMeasurable (f q) μ := fun q =>
    ((waveDerivatives_continuous hW).mul (kernelDerivatives_continuous (hk q))).aestronglyMeasurable
  have hM' : AEStronglyMeasurable (f' r) μ :=
    ((waveDerivatives_continuous hW).mul (kernelDerivatives_continuous (hk' r))).aestronglyMeasurable
  have hS : Ioo (r/2) (r+1) ∈ 𝓝 r := Ioo_mem_nhds (by linarith) (by linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := f') (bound := B) hS
    (Eventually.of_forall hM) (waveKernel_integrable ht hr hW (hk r)) hM' ?_
    ((heatEnvelope_integrable (show 0 < r/2 by positivity)).const_mul _).integrableOn ?_).2
  · apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro z hz q hq
    exact waveKernel_bound ht le_rfl (by positivity : 0 < r/2) hq.1.le hq.2.le hW (hk' q) hz.le
  · exact ae_of_all _ fun z q _ => (hd q z).const_mul _

/-- The oscillatory Hartman–Watson kernel satisfies the Liouville heat equation. -/
theorem hartmanWatson_heatEquation : HartmanWatsonHeatEquation := by
  intro r hr t ht
  let C := (Real.sqrt (2*Real.pi^3))⁻¹
  let A (q : ℝ) := C * ∫ z in Ioi (0 : ℝ), heatSin t z*hwRadiusKernelDr q z
  let B (q : ℝ) := C * ∫ z in Ioi (0 : ℝ), heatSin t z*hwRadiusKernelDrr q z
  have hDerivR (q : ℝ) (hq : 0 < q) : HasDerivAt (fun r => hartmanWatson r t) (A q) q := by
    simp_rw [hartmanWatson_eq_heatSin_integral]
    exact (heatSin_kernel_radius_deriv ht hq (by simp [kernelDerivatives])
      (by simp [kernelDerivatives]) hwRadiusKernel_dr).const_mul C
  have hDerivRR : HasDerivAt (deriv (fun r => hartmanWatson r t)) (B r) r := by
    have h := (heatSin_kernel_radius_deriv ht hr (by simp [kernelDerivatives])
      (by simp [kernelDerivatives]) hwRadiusKernel_drr).const_mul C
    apply h.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hr] with q hq
    exact (hDerivR q hq).deriv
  refine ⟨(hDerivR r hr).differentiableAt, hDerivRR.differentiableAt, ?_⟩
  rw [(hDerivR r hr).deriv, hDerivRR.deriv]
  simp_rw [hartmanWatson_eq_heatSin_integral]
  apply ((heatSin_kernel_time_deriv ht hr).const_mul C).congr_deriv
  have h₀ (z : ℝ) : heatSinDzz t z/2*hwRadiusKernel r z =
      (heatSinDzz t z*hwRadiusKernel r z)/2 := by ring
  simp_rw [h₀]
  rw [integral_div,heatSinDzz_kernel_integral hr ht]
  have hK (z : ℝ) : heatSin t z*hwRadiusKernelDzz r z =
      r^2*(heatSin t z*hwRadiusKernelDrr r z)+r*(heatSin t z*hwRadiusKernelDr r z)-
        r^2*(heatSin t z*hwRadiusKernel r z) := by rw [hwRadiusKernel_Dzz_eq]; ring
  simp_rw [hK]
  have hW : heatSin t ∈ waveDerivatives t := by simp [waveDerivatives]
  have hI : IntegrableOn (fun z => heatSin t z*hwRadiusKernel r z) (Ioi 0) :=
    waveKernel_integrable ht hr hW (by simp [kernelDerivatives])
  have hI₁ : IntegrableOn (fun z => heatSin t z*hwRadiusKernelDr r z) (Ioi 0) :=
    waveKernel_integrable ht hr hW (by simp [kernelDerivatives])
  have hI₂ : IntegrableOn (fun z => heatSin t z*hwRadiusKernelDrr r z) (Ioi 0) :=
    waveKernel_integrable ht hr hW (by simp [kernelDerivatives])
  have hSum : IntegrableOn (fun z => r^2*(heatSin t z*hwRadiusKernelDrr r z) +
      r*(heatSin t z*hwRadiusKernelDr r z)) (Ioi 0) :=
    (hI₂.const_mul (r^2)).add (hI₁.const_mul r)
  rw [integral_sub hSum (hI.const_mul (r^2)),
    integral_add (hI₂.const_mul (r^2)) (hI₁.const_mul r), integral_const_mul, integral_const_mul,
    integral_const_mul]
  dsimp only [A,B]
  ring

private theorem continuousAt_waveKernel_integral {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    {g k : ℝ → ℝ → ℝ} (hg : ∀ q, g q ∈ waveDerivatives q)
    (hk : ∀ q, k q ∈ kernelDerivatives q)
    (hgC : ∀ z, ContinuousAt (fun q => g q z) t)
    (hkC : ∀ z, ContinuousAt (fun q => k q z) r) :
    ContinuousAt (fun p : ℝ × ℝ => ∫ z in Ioi (0 : ℝ), g p.2 z*k p.1 z) (r,t) := by
  let U := Ioo (r/2) (r+1) ×ˢ Ioi (t/2)
  have hU : U ∈ 𝓝 (r,t) := (isOpen_Ioo.prod isOpen_Ioi).mem_nhds
    ⟨⟨show r/2 < r by linarith, show r < r+1 by linarith⟩, show t/2 < t by linarith⟩
  apply continuousAt_of_dominated (bound := fun z => jointEnvelopeFactor (t/2) (r+1)*heatEnvelope (r/2) z)
  · exact Eventually.of_forall fun p =>
      ((waveDerivatives_continuous (hg p.2)).mul (kernelDerivatives_continuous (hk p.1))).aestronglyMeasurable
  · filter_upwards [hU] with p hp
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro z hz
    have hp' : p.1 ∈ Ioo (r/2) (r+1) ∧ p.2 ∈ Ioi (t/2) := hp
    exact waveKernel_bound (by positivity : 0 < t/2) hp'.2.le (by positivity : 0 < r/2)
      hp'.1.1.le hp'.1.2.le (hg p.2) (hk p.1) hz.le
  · exact ((heatEnvelope_integrable (show 0 < r/2 by positivity)).const_mul _).integrableOn
  · exact ae_of_all _ fun z => ((hgC z).comp (x := (r,t)) continuous_snd.continuousAt).mul
      ((hkC z).comp (x := (r,t)) continuous_fst.continuousAt)

private theorem continuousAt_heatSin_time {t : ℝ} (ht : 0 < t) (z : ℝ) :
    ContinuousAt (fun q => heatSin q z) t := (heatSin_dt ht z).continuousAt

/-- The first two radius derivatives of the Hartman–Watson kernel are jointly
continuous at positive radius and time. -/
theorem continuousAt_hartmanWatson_radiusDerivatives {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ContinuousAt (fun p : ℝ × ℝ => deriv (fun q => hartmanWatson q p.2) p.1) (r,t) ∧
      ContinuousAt (fun p : ℝ × ℝ => deriv (deriv (fun q => hartmanWatson q p.2)) p.1) (r,t) := by
  let c := (Real.sqrt (2*Real.pi^3))⁻¹
  let d₁ := fun p : ℝ × ℝ => c * ∫ z in Ioi (0 : ℝ), heatSin p.2 z * hwRadiusKernelDr p.1 z
  let d₂ := fun p : ℝ × ℝ => c * ∫ z in Ioi (0 : ℝ), heatSin p.2 z * hwRadiusKernelDrr p.1 z
  have hg : ∀ q, heatSin q ∈ waveDerivatives q := by intro q; simp [waveDerivatives]
  have hk : ∀ q, hwRadiusKernel q ∈ kernelDerivatives q := by intro q; simp [kernelDerivatives]
  have hk₁ : ∀ q, hwRadiusKernelDr q ∈ kernelDerivatives q := by intro q; simp [kernelDerivatives]
  have hk₂ : ∀ q, hwRadiusKernelDrr q ∈ kernelDerivatives q := by intro q; simp [kernelDerivatives]
  have hd₁ {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
      HasDerivAt (fun q => hartmanWatson q t) (d₁ (r,t)) r := by
    simp_rw [hartmanWatson_eq_heatSin_integral]
    exact (heatSin_kernel_radius_deriv ht hr hk hk₁ hwRadiusKernel_dr).const_mul c
  have hd₂ {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
      HasDerivAt (deriv (fun q => hartmanWatson q t)) (d₂ (r,t)) r := by
    apply ((heatSin_kernel_radius_deriv ht hr hk₁ hk₂ hwRadiusKernel_drr).const_mul c).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hr] with q hq
    exact (hd₁ hq ht).deriv
  have hU : Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ∈ 𝓝 (r,t) :=
    (isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hr,ht⟩
  constructor
  · have h := (continuousAt_waveKernel_integral hr ht hg hk₁ (continuousAt_heatSin_time ht)
      (fun z => (hwRadiusKernel_drr r z).continuousAt)).const_mul c
    apply h.congr
    filter_upwards [hU] with p hp
    exact (hd₁ hp.1 hp.2).deriv.symm
  · have hkC : ∀ z, ContinuousAt (fun q => hwRadiusKernelDrr q z) r := by
      intro z
      unfold hwRadiusKernelDrr
      fun_prop
    have h := (continuousAt_waveKernel_integral hr ht hg hk₂ (continuousAt_heatSin_time ht) hkC).const_mul c
    apply h.congr
    filter_upwards [hU] with p hp
    exact (hd₂ hp.1 hp.2).deriv.symm

/-- The radius envelope can be chosen uniformly over a compact interval of positive times. -/
theorem hartmanWatson_radius_bound_uniform {m N : ℝ} (hm : 0 < m) (hN : m ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc m N, ∀ r ≥ 0, |hartmanWatson r t| ≤ C*r*Real.exp (-r) := by
  let G : ℝ → ℝ := fun z => Real.exp (N - (4*N)⁻¹*z^2)
  let A := ∫ z in Ioi (0 : ℝ), G z
  let c := (Real.sqrt (2*Real.pi^3))⁻¹
  let C := c * waveBound m * A
  have hA : 0 ≤ A := integral_nonneg fun z => (Real.exp_pos _).le
  have hc : 0 ≤ c := by unfold c; positivity
  have hW : 0 ≤ waveBound m := by unfold waveBound; positivity
  refine ⟨C, by dsimp only [C]; positivity, fun t ht r hr => ?_⟩
  have ht₀ := hm.trans_le ht.1
  have hN₀ := hm.trans_le hN
  rcases hr.eq_or_lt with rfl | hr'
  · simp [hartmanWatson_eq_heatSin_integral, hwRadiusKernel]
  have hG : Integrable G := by
    simpa only [G, sub_eq_add_neg, Real.exp_add, neg_mul] using
      (integrable_exp_neg_mul_sq (b := (4*N)⁻¹) (by positivity)).const_mul (Real.exp N)
  have hEnvelope : IntegrableOn (fun z => waveBound m * r * Real.exp (-r) * G z) (Ioi 0) :=
    (hG.const_mul _).integrableOn
  have hK : IntegrableOn (fun z => heatSin t z * hwRadiusKernel r z) (Ioi 0) :=
    waveKernel_integrable ht₀ hr' (by simp [waveDerivatives]) (by simp [kernelDerivatives])
  have hBound : ∀ᵐ z ∂volume.restrict (Ioi (0 : ℝ)),
      ‖heatSin t z * hwRadiusKernel r z‖ ≤ waveBound m * r * Real.exp (-r) * G z := by
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro z hz
    have hWave : |heatSin t z| ≤ waveBound m * Real.exp (-z^2/(2*N)) := by
      have hPos : 0 ≤ heatGaussian t z := (heatGaussian_bound hm ht.1).1
      rw [heatSin, abs_mul, abs_of_nonneg hPos]
      refine (mul_le_of_le_one_right hPos (Real.abs_sin_le_one _)).trans ?_
      unfold heatGaussian waveBound
      rw [div_mul_eq_mul_div, ← Real.exp_add]
      have hExp : (Real.pi^2-z^2)/(2*t) ≤ Real.pi^2/(2*m) + -z^2/(2*N) := by
        rw [sub_div, neg_div]
        exact add_le_add (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [ht.1]))
          (neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [ht.2])))
      exact (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.sqrt_pos.mpr hm)
        (Real.sqrt_le_sqrt ht.1)).trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hExp) (by positivity))
    have hSinh : |Real.sinh z| ≤ Real.exp z := by
      rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr hz.le), Real.sinh_eq]
      linarith [Real.exp_pos z, Real.exp_pos (-z)]
    have hExp : Real.exp (-r*Real.cosh z) ≤ Real.exp (-r) :=
      Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left (Real.one_le_cosh z) hr'.le])
    have hGauss : Real.exp (-z^2/(2*N)) * Real.exp z ≤ G z := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [neg_div, ← sub_nonneg]
      field_simp [hN₀.ne']
      nlinarith [sq_nonneg (z - 2*N)]
    rw [Real.norm_eq_abs, abs_mul, hwRadiusKernel, abs_mul, abs_mul, abs_of_nonneg hr'.le,
      abs_of_nonneg (Real.exp_pos _).le]
    calc
      _ ≤ (waveBound m * Real.exp (-z^2/(2*N))) * (r * Real.exp z * Real.exp (-r)) := by
        exact mul_le_mul hWave (mul_le_mul (mul_le_mul_of_nonneg_left hSinh hr'.le) hExp
          (Real.exp_pos _).le (by positivity)) (by positivity) (by positivity)
      _ = waveBound m * r * Real.exp (-r) * (Real.exp (-z^2/(2*N)) * Real.exp z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hGauss (by positivity)
  rw [hartmanWatson_eq_heatSin_integral, abs_mul, abs_of_nonneg hc]
  calc
    _ ≤ c * ∫ z in Ioi (0 : ℝ), ‖heatSin t z * hwRadiusKernel r z‖ :=
      mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := volume.restrict (Ioi (0 : ℝ)))
          (fun z => heatSin t z * hwRadiusKernel r z))) hc
    _ ≤ c * ∫ z in Ioi (0 : ℝ), waveBound m * r * Real.exp (-r) * G z :=
      mul_le_mul_of_nonneg_left (integral_mono_ae hK.norm hEnvelope hBound) hc
    _ = _ := by rw [integral_const_mul]; dsimp only [C,A]; ring

end KPZJT.Geometry
