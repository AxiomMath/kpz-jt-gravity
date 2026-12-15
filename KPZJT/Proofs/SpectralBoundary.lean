module

public import KPZJT.Proofs.SpectralQGamma
import Mathlib.Analysis.Convex.Deriv

public section

open Filter Set
open scoped Topology

namespace KPZJT

private theorem negative_real_qPochhammer_ne_zero {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (x : ℝ) :
    qPochhammer q (-((q^x : ℝ) : ℂ)) ≠ 0 := by
  intro h
  have hm := (qPochhammer_product_and_zeros hq hq₁ _).2.mp h
  simp only [qCollision, hq.ne', ite_false, mem_range] at hm
  obtain ⟨n, hn⟩ := hm
  rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_neg, Complex.ofReal_inj] at hn
  exact (not_lt_of_ge (inv_nonneg.mpr (pow_nonneg hq.le _)))
    (hn.trans_lt (neg_lt_zero.mpr (Real.rpow_pos_of_pos hq _)))

private theorem cpow_exp_neg (eps : ℝ) (z : ℂ) :
    ((Real.exp (-eps) : ℝ) : ℂ)^z = Complex.exp (-(eps : ℂ)*z) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, Complex.ofReal_neg]

theorem spectralBoundaryWave_eq_qGamma {eps : ℝ} (he : 0 < eps) (x y : ℝ) (p : ℂ) :
    let q := Real.exp (-eps)
    spectralBoundaryWave eps x y p =
      (complexQGamma q ((x : ℂ) + Complex.I*p) * complexQGamma q ((x : ℂ)-Complex.I*p)) *
        (negativeQPochhammer q y / negativeQPochhammer q ((y : ℂ)+Complex.I*p)) *
        (negativeQPochhammer q y / negativeQPochhammer q ((y : ℂ)-Complex.I*p)) := by
  let q := Real.exp (-eps)
  let z := Complex.exp ((eps : ℂ) * Complex.I * p)
  have hq : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he)
  have hreal (a : ℝ) : ((q^a : ℝ) : ℂ) = (q : ℂ)^(a : ℂ) := Complex.ofReal_cpow hq.le _
  have hplus (a : ℝ) : ((q^a : ℝ) : ℂ) * z = (q : ℂ)^((a : ℂ)-Complex.I*p) := by
    rw [hreal]
    dsimp only [q, z]
    rw [cpow_exp_neg, cpow_exp_neg, ← Complex.exp_add]
    congr 1
    ring
  have hminus (a : ℝ) : ((q^a : ℝ) : ℂ) / z = (q : ℂ)^((a : ℂ)+Complex.I*p) := by
    rw [hreal]
    dsimp only [q, z]
    rw [cpow_exp_neg, cpow_exp_neg, ← Complex.exp_sub]
    congr 1
    ring
  have hp : ((1-q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hq₁).ne'
  have hpow :
      ((1-q : ℝ) : ℂ)^(1-((x : ℂ)+Complex.I*p)) *
          ((1-q : ℝ) : ℂ)^(1-((x : ℂ)-Complex.I*p)) =
        (((1-q)^(2-2*x) : ℝ) : ℂ) := by
    rw [← Complex.cpow_add _ _ hp, Complex.ofReal_cpow (sub_nonneg.mpr hq₁.le)]
    congr 1
    push_cast
    ring
  have hxy : qPochhammer q (-((q^(x+y) : ℝ) : ℂ)) ≠ 0 :=
    negative_real_qPochhammer_ne_zero hq hq₁ _
  change spectralBoundaryWave eps x y p = _
  unfold spectralBoundaryWave spectralBoundaryNormalizer awPsi negativeQPochhammer
  simp only [qGamma_def, QGammaProducts.qPochhammerInf_real]
  change
    (qPochhammer q q ^ 2 * (((1-q)^(2-2*x) : ℝ) : ℂ) *
      qPochhammer q (-((q^y : ℝ) : ℂ)) ^ 2 / qPochhammer q (-((q^(x+y) : ℝ) : ℂ))) *
      (qPochhammer q (((q^x : ℝ) : ℂ) * (-((q^y : ℝ) : ℂ))) /
        (qPochhammer q (((q^x : ℝ) : ℂ) * z) * qPochhammer q (((q^x : ℝ) : ℂ) / z) *
          qPochhammer q ((-((q^y : ℝ) : ℂ)) * z) * qPochhammer q ((-((q^y : ℝ) : ℂ)) / z))) = _
  rw [mul_neg, neg_mul, neg_div, hplus x, hminus x, hplus y, hminus y, ← Complex.ofReal_mul,
    ← Real.rpow_add hq, hreal y, ← hpow]
  simp only [div_eq_mul_inv, mul_inv, pow_two]
  have h : (qPochhammer q (-((q^(x+y) : ℝ) : ℂ)))⁻¹ *
      qPochhammer q (-((q^(x+y) : ℝ) : ℂ)) = 1 := inv_mul_cancel₀ hxy
  calc
    _ = _ := by
      linear_combination
        (((1-q : ℝ) : ℂ)^(1-((x : ℂ)+Complex.I*p)) *
          ((1-q : ℝ) : ℂ)^(1-((x : ℂ)-Complex.I*p)) *
          qPochhammer q q ^ 2 * qPochhammer q (-(q : ℂ)^(y : ℂ)) ^ 2 *
          (qPochhammer q ((q : ℂ)^((x : ℂ)+Complex.I*p)))⁻¹ *
          (qPochhammer q ((q : ℂ)^((x : ℂ)-Complex.I*p)))⁻¹ *
          (qPochhammer q (-(q : ℂ)^((y : ℂ)+Complex.I*p)))⁻¹ *
          (qPochhammer q (-(q : ℂ)^((y : ℂ)-Complex.I*p)))⁻¹) * h

private theorem tendsto_exp_neg_nhdsGT :
    Tendsto (fun eps : ℝ => Real.exp (-eps)) (𝓝[>] (0 : ℝ)) (𝓝[<] (1 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have h : Continuous (fun eps : ℝ => Real.exp (-eps)) := by fun_prop
    simpa using h.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with eps h
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h)

theorem spectralBoundaryWave_tendstoUniformlyOn (x y : ℝ) (K : Set ℂ) (hK : IsCompact K)
    (hp : ∀ p ∈ K, (x : ℂ) + Complex.I * p ∉ nonpositiveIntegers ∧
      (x : ℂ) - Complex.I * p ∉ nonpositiveIntegers) :
    TendstoUniformlyOn (fun eps => spectralBoundaryWave eps x y)
      (fun p => Complex.Gamma ((x : ℂ) + Complex.I*p) *
        Complex.Gamma ((x : ℂ) - Complex.I*p)) (𝓝[>] 0) K := by
  let a := fun p : ℂ => (x : ℂ) + Complex.I*p
  let b := fun p : ℂ => (x : ℂ) - Complex.I*p
  let c := fun p : ℂ => (y : ℂ) + Complex.I*p
  let d := fun p : ℂ => (y : ℂ) - Complex.I*p
  have ha : Continuous a := by dsimp [a]; fun_prop
  have hb : Continuous b := by dsimp [b]; fun_prop
  have hc : Continuous c := by dsimp [c]; fun_prop
  have hd : Continuous d := by dsimp [d]; fun_prop
  have hpA : ∀ p ∈ K, ∀ m : ℕ, a p ≠ -(m : ℂ) := fun p hpK m hm =>
    (hp p hpK).1 ⟨m, hm.symm⟩
  have hpB : ∀ p ∈ K, ∀ m : ℕ, b p ≠ -(m : ℂ) := fun p hpK m hm =>
    (hp p hpK).2 ⟨m, hm.symm⟩
  have hΓA := tendstoUniformlyOn_qGamma_off_poles (hK.image ha) (by rintro _ ⟨p, hpK, rfl⟩; exact hpA p hpK)
  have hΓB := tendstoUniformlyOn_qGamma_off_poles (hK.image hb) (by rintro _ ⟨p, hpK, rfl⟩; exact hpB p hpK)
  have hNC := tendstoUniformlyOn_negativeQPochhammer_ratio y (hK.image hc)
  have hND := tendstoUniformlyOn_negativeQPochhammer_ratio y (hK.image hd)
  have hΓA' : TendstoUniformlyOn (fun q p => complexQGamma q (a p))
      (fun p => Complex.Gamma (a p)) (𝓝[<] (1 : ℝ)) K :=
    (hΓA.comp a).mono fun p hpK => ⟨p, hpK, rfl⟩
  have hΓB' : TendstoUniformlyOn (fun q p => complexQGamma q (b p))
      (fun p => Complex.Gamma (b p)) (𝓝[<] (1 : ℝ)) K :=
    (hΓB.comp b).mono fun p hpK => ⟨p, hpK, rfl⟩
  have hNC' : TendstoUniformlyOn (fun q p => negativeQPochhammer q y / negativeQPochhammer q (c p))
      (fun p => (2 : ℂ)^(c p-y)) (𝓝[<] (1 : ℝ)) K :=
    (hNC.comp c).mono fun p hpK => ⟨p, hpK, rfl⟩
  have hND' : TendstoUniformlyOn (fun q p => negativeQPochhammer q y / negativeQPochhammer q (d p))
      (fun p => (2 : ℂ)^(d p-y)) (𝓝[<] (1 : ℝ)) K :=
    (hND.comp d).mono fun p hpK => ⟨p, hpK, rfl⟩
  have hca : ContinuousOn (fun p => Complex.Gamma (a p)) K := fun p hpK =>
    ((Complex.continuousAt_Gamma (a p) (hpA p hpK)).comp ha.continuousAt).continuousWithinAt
  have hcb : ContinuousOn (fun p => Complex.Gamma (b p)) K := fun p hpK =>
    ((Complex.continuousAt_Gamma (b p) (hpB p hpK)).comp hb.continuousAt).continuousWithinAt
  have hg := tendstoUniformlyOn_mul_of_bdd hΓA' hΓB'
    (hK.exists_bound_of_continuousOn hca) (hK.exists_bound_of_continuousOn hcb)
  have hn := tendstoUniformlyOn_mul_of_bdd hNC' hND'
    (hK.exists_bound_of_continuousOn (show ContinuousOn (fun p => (2 : ℂ)^(c p-y)) K by
      simp_rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
      fun_prop))
    (hK.exists_bound_of_continuousOn (show ContinuousOn (fun p => (2 : ℂ)^(d p-y)) K by
      simp_rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
      fun_prop))
  have heq (p : ℂ) : (2 : ℂ)^(c p-y) * (2 : ℂ)^(d p-y) = 1 := by
    rw [← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]
    convert Complex.cpow_zero (2 : ℂ) using 2
    dsimp [c, d]
    ring
  simp_rw [heq] at hn
  have hprod := tendstoUniformlyOn_mul_of_bdd hg hn
    (hK.exists_bound_of_continuousOn (hca.mul hcb)) ⟨1, fun _ _ => by simp⟩
  simp only [mul_one] at hprod
  rw [Metric.tendstoUniformlyOn_iff] at hprod ⊢
  intro ε hε
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    tendsto_exp_neg_nhdsGT.eventually (hprod ε hε)] with eps he h p hpK
  rw [spectralBoundaryWave_eq_qGamma he]
  simpa only [a, b, c, d, mul_assoc, Function.comp_apply] using h p hpK

private noncomputable def softplus (x : ℝ) : ℝ := Real.log (1 + Real.exp x)

private theorem hasDerivAt_softplus (x : ℝ) :
    HasDerivAt softplus (Real.exp x / (1 + Real.exp x)) x := by
  unfold softplus
  exact ((Real.hasDerivAt_exp x).const_add 1).log (by positivity)

private theorem convexOn_softplus : ConvexOn ℝ univ softplus := by
  apply MonotoneOn.convexOn_of_deriv convex_univ
  · intro x _
    exact (hasDerivAt_softplus x).continuousAt.continuousWithinAt
  · intro x _
    exact (hasDerivAt_softplus x).differentiableAt.differentiableWithinAt
  · intro x _ y _ hxy
    rw [(hasDerivAt_softplus x).deriv, (hasDerivAt_softplus y).deriv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [Real.exp_le_exp.mpr hxy]

private theorem abs_softplus_sub_log_two (x : ℝ) :
    |softplus x - Real.log 2| ≤ |x| := by
  have hderiv : ∀ t ∈ (univ : Set ℝ), HasDerivWithinAt softplus
      (Real.exp t / (1 + Real.exp t)) univ t :=
    fun x _ => (hasDerivAt_softplus x).hasDerivWithinAt
  have hbound : ∀ t ∈ (univ : Set ℝ), ‖Real.exp t / (1 + Real.exp t)‖ ≤ 1 := by
    intro t _
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity), one_mul]
    linarith
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (mem_univ (0 : ℝ)) (mem_univ x)
  norm_num [softplus, Real.norm_eq_abs, abs_sub_comm] at h ⊢
  exact h

private noncomputable def negativeProductLog (eps x : ℝ) : ℝ :=
  ∑' n : ℕ, softplus (-eps * (x+(n : ℝ)))

private theorem negativeProductLog_summable {eps : ℝ} (he : 0 < eps) (x : ℝ) :
    Summable (fun n : ℕ => softplus (-eps * (x+(n : ℝ)))) := by
  have hq : Real.exp (-eps) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he)
  have h := (summable_geometric_of_lt_one (Real.exp_pos (-eps)).le hq).mul_left (Real.exp (-eps*x))
  refine Summable.of_nonneg_of_le
    (fun n => Real.log_nonneg (le_add_of_nonneg_right (Real.exp_pos _).le))
    (fun n => ?_) h
  have heq : Real.exp (-eps*x) * Real.exp (-eps)^n = Real.exp (-eps*(x+(n : ℝ))) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [heq]
  dsimp [softplus]
  linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+Real.exp (-eps*(x+(n : ℝ))))]

private theorem negativeProductLog_step {eps : ℝ} (he : 0 < eps) (x : ℝ) :
    negativeProductLog eps x = softplus (-eps*x) + negativeProductLog eps (x+1) := by
  unfold negativeProductLog
  rw [(negativeProductLog_summable he x).tsum_eq_zero_add]
  simp only [Nat.cast_zero, add_zero]
  congr 1
  apply tsum_congr
  intro n
  push_cast
  congr 2
  ring

private theorem negativeProductLog_convexOn {eps : ℝ} (he : 0 < eps) :
    ConvexOn ℝ univ (negativeProductLog eps) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  unfold negativeProductLog
  simp only [smul_eq_mul]
  rw [← (negativeProductLog_summable he x).tsum_mul_left a,
    ← (negativeProductLog_summable he y).tsum_mul_left b,
    ← ((negativeProductLog_summable he x).mul_left a).tsum_add
      ((negativeProductLog_summable he y).mul_left b)]
  refine (negativeProductLog_summable he _).tsum_le_tsum (fun n => ?_)
    (((negativeProductLog_summable he x).mul_left a).add
      ((negativeProductLog_summable he y).mul_left b))
  have h := convexOn_softplus.2 (mem_univ (-eps*(x+(n : ℝ))))
    (mem_univ (-eps*(y+(n : ℝ)))) ha hb hab
  simp only [smul_eq_mul] at h
  have hEq : -eps * (a*x+b*y+(n : ℝ)) =
      a*(-eps*(x+(n : ℝ))) + b*(-eps*(y+(n : ℝ))) := by
    linear_combination eps * (n : ℝ) * hab
  rwa [hEq]

private theorem negativeProductLog_diff_bound_ordered {eps : ℝ} (he : 0 < eps) (a b : ℝ)
    (hab : a ≤ b) :
    |negativeProductLog eps a - negativeProductLog eps b + (a-b)*Real.log 2| ≤
      (|a|+|b|+1) * |a-b| * eps := by
  obtain hab | rfl := hab.lt_or_eq
  · let f := negativeProductLog eps
    have hcv := negativeProductLog_convexOn he
    have hlo := hcv.slope_mono_adjacent (mem_univ (a-1)) (mem_univ b) (by linarith : a-1<a) hab
    have hhi := hcv.slope_mono_adjacent (mem_univ a) (mem_univ (b+1)) hab (by linarith : b<b+1)
    have h₁ : f (a-1) = softplus (-eps*(a-1)) + f a := by
      simpa only [sub_add_cancel] using negativeProductLog_step he (a-1)
    have h₂ : f b = softplus (-eps*b) + f (b+1) := negativeProductLog_step he b
    change (f a-f (a-1))/(a-(a-1)) ≤ (f b-f a)/(b-a) at hlo
    change (f b-f a)/(b-a) ≤ (f (b+1)-f b)/(b+1-b) at hhi
    rw [show a-(a-1)=1 by ring, div_one, h₁] at hlo
    rw [show b+1-b=1 by ring, div_one, show f (b+1)-f b = -softplus (-eps*b) by linarith only [h₂]] at hhi
    have hLo := (le_div_iff₀ (sub_pos.mpr hab)).1 hlo
    have hHi := (div_le_iff₀ (sub_pos.mpr hab)).1 hhi
    have hSL := abs_softplus_sub_log_two (-eps*(a-1))
    have hSH := abs_softplus_sub_log_two (-eps*b)
    rw [abs_mul, abs_neg, abs_of_pos he] at hSL hSH
    have h_abs : |a-1| ≤ |a|+1 := by simpa using abs_sub a (1 : ℝ)
    have hLarge : |a-1| ≤ |a|+|b|+1 := by linarith [abs_nonneg b]
    have hSmall : |b| ≤ |a|+|b|+1 := by linarith [abs_nonneg a]
    rw [abs_le] at hSL hSH ⊢
    rw [abs_of_neg (sub_neg.mpr hab)] 
    constructor
    · have hB := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSmall he.le) (sub_nonneg.mpr hab.le)
      nlinarith [mul_le_mul_of_nonneg_right hSH.2 (sub_nonneg.mpr hab.le)]
    · have hB := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLarge he.le) (sub_nonneg.mpr hab.le)
      nlinarith [mul_le_mul_of_nonneg_right hSL.2 (sub_nonneg.mpr hab.le)]
  · simp

private theorem negativeProductLog_diff_bound {eps : ℝ} (he : 0 < eps) (a b : ℝ) :
    |negativeProductLog eps a - negativeProductLog eps b + (a-b)*Real.log 2| ≤
      (|a|+|b|+1) * |a-b| * eps := by
  obtain hab | hba := le_total a b
  · exact negativeProductLog_diff_bound_ordered he a b hab
  · rw [show negativeProductLog eps a - negativeProductLog eps b + (a-b)*Real.log 2 =
      -(negativeProductLog eps b - negativeProductLog eps a + (b-a)*Real.log 2) by ring,
      abs_neg, abs_sub_comm a b, add_comm |a| |b|]
    exact negativeProductLog_diff_bound_ordered he b a hba

private theorem qPochhammer_negative_eq_exp_log {eps : ℝ} (he : 0 < eps) (x : ℝ) :
    qPochhammer (Real.exp (-eps)) (-((Real.exp (-eps)^x : ℝ) : ℂ)) =
      Real.exp (negativeProductLog eps x) := by
  have h := (negativeProductLog_summable he x).hasSum.exp
  simp only [← Real.exp_eq_exp_ℝ] at h
  have hc := h.map Complex.ofRealHom Complex.continuous_ofReal
  have hc' : HasProd (fun n : ℕ => 1 - (-((Real.exp (-eps)^x : ℝ) : ℂ)) *
      ((Real.exp (-eps) : ℝ) : ℂ)^n) ((Real.exp (negativeProductLog eps x) : ℝ) : ℂ) := by
    refine hc.congr_fun fun n => ?_
    change _ = ((Real.exp (softplus (-eps * (x+(n : ℝ)))) : ℝ) : ℂ)
    rw [softplus, Real.exp_log (by positivity), mul_add, Real.exp_add,
      Real.exp_mul, mul_comm (-eps) (n : ℝ), Real.exp_nat_mul, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_pow, neg_mul, sub_neg_eq_add]
  exact hc'.tprod_eq

private theorem abs_softEdge_error {eps : ℝ} (he : 0 < eps) (a : ℝ) :
    |-(eps * (a * (softEdge eps : ℝ))) - (2*a)*Real.log eps| ≤ |a| * eps := by
  let s := 2 * eps⁻¹ * Real.log eps⁻¹
  have hfloor : (softEdge eps : ℝ) ≤ s := Int.floor_le s
  have hfloor' : s < (softEdge eps : ℝ) + 1 := Int.lt_floor_add_one s
  have hs : eps * s = -2 * Real.log eps := by
    dsimp [s]
    rw [Real.log_inv]
    field_simp
  rw [show -(eps * (a * (softEdge eps : ℝ))) - (2*a)*Real.log eps =
    a * (eps * (s - (softEdge eps : ℝ))) by
      linear_combination -a * hs]
  rw [abs_mul, abs_mul, abs_of_pos he, abs_of_nonneg (sub_nonneg.mpr hfloor)]
  calc
    |a| * (eps * (s - (softEdge eps : ℝ))) ≤ |a| * (eps * 1) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith only [hfloor']) he.le)
        (abs_nonneg a)
    _ = _ := by rw [mul_one]

private theorem abs_exp_sub_one_le {z : ℝ} (hz : |z| ≤ 1) :
    |Real.exp z - 1| ≤ Real.exp 1 * |z| := by
  have hderiv : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt Real.exp (Real.exp t) (Icc (-1) 1) t :=
    fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt
  have hbound : ∀ t ∈ Icc (-1 : ℝ) 1, ‖Real.exp t‖ ≤ Real.exp 1 := by
    intro t ht
    rw [Real.norm_of_nonneg (Real.exp_pos t).le]
    exact Real.exp_le_exp.mpr ht.2
  have h := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num) (abs_le.mp hz)
  simpa [Real.norm_eq_abs, abs_sub_comm] using h

theorem boundaryZeta_rate (x y : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ‖boundaryZeta eps x y / (((2 : ℝ) ^ (2 * (x-y)) * eps ^ (2 * (y-x)) : ℝ) : ℂ) - 1‖ ≤
        C * eps := by
  let a := y-x
  let b := x-y
  let D := |a| + (|a|+|b|+1)*|a-b|
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let r := (D + 1)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨Real.exp 1 * D, mul_nonneg (Real.exp_pos 1).le hD, ?_⟩
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    nhdsWithin_le_nhds (Iio_mem_nhds hr)] with eps he he'
  change 0 < eps at he
  change eps < r at he'
  let E := -(eps * (a * (softEdge eps : ℝ))) - (2*a)*Real.log eps +
    (negativeProductLog eps a - negativeProductLog eps b + (a-b)*Real.log 2)
  have hE : |E| ≤ D * eps :=
    (abs_add_le _ _).trans <|
      (add_le_add (abs_softEdge_error he a) (negativeProductLog_diff_bound he a b)).trans_eq
        (by dsimp [D]; ring)
  have hSmall : |E| ≤ 1 := by
    have hx := mul_le_mul_of_nonneg_left he'.le hD
    have hx' : D * r ≤ 1 := by
      dsimp [r]
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < D+1), one_mul]
      linarith
    exact hE.trans (hx.trans hx')
  have hZ : boundaryZeta eps x y /
      (((2 : ℝ) ^ (2 * (x-y)) * eps ^ (2 * (y-x)) : ℝ) : ℂ) =
      ((Real.exp E : ℝ) : ℂ) := by
    unfold boundaryZeta
    change (_ : ℂ) * qPochhammer (Real.exp (-eps))
      (-((Real.exp (-eps)^a : ℝ) : ℂ)) / qPochhammer (Real.exp (-eps))
      (-((Real.exp (-eps)^b : ℝ) : ℂ)) /
      (((2 : ℝ) ^ (2*b) * eps ^ (2*a) : ℝ) : ℂ) = _
    rw [qPochhammer_negative_eq_exp_log he a, qPochhammer_negative_eq_exp_log he b,
      ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_div,
      Complex.ofReal_inj, ← Real.exp_mul, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos he]
    simp only [← Real.exp_add, ← Real.exp_sub]
    congr 1
    dsimp [E, a, b]
    ring
  rw [hZ, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    mul_assoc]
  exact (abs_exp_sub_one_le hSmall).trans (mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le)

theorem boundary_qPochhammer_negative_ne_zero {eps : ℝ} (he : 0 < eps) (d : ℝ) :
    qPochhammer (Real.exp (-eps)) (-((Real.exp (-eps)^d : ℝ) : ℂ)) ≠ 0 :=
  negative_real_qPochhammer_ne_zero (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he)) d

/-- Moving the negative root by a fixed power of q changes the product by a bounded factor. -/
theorem norm_qPochhammer_negative_le_scaled (d : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ eps : ℝ, 0 < eps → eps ≤ 1 →
      ‖qPochhammer (Real.exp (-eps)) (-((Real.exp (-eps)^d : ℝ) : ℂ))‖ ≤
        C * ‖qPochhammer (Real.exp (-eps)) (-1)‖ := by
  let D := (|d|+1)*|d| + |d| * Real.log 2
  refine ⟨Real.exp D, Real.exp_pos _, fun eps he he₁ => ?_⟩
  have h := negativeProductLog_diff_bound he d 0
  simp only [sub_zero, abs_zero, add_zero] at h
  have h₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hb : negativeProductLog eps d - negativeProductLog eps 0 ≤ D := by
    have h₁ := (le_abs_self _).trans h
    have hh : (|d|+1)*|d| * eps ≤ (|d|+1)*|d| :=
      mul_le_of_le_one_right (by positivity) he₁
    have h₃ := mul_le_mul_of_nonneg_right (neg_le_abs d) h₂
    dsimp [D]
    linarith
  have h0 := qPochhammer_negative_eq_exp_log he 0
  simp only [Real.rpow_zero, Complex.ofReal_one] at h0
  rw [qPochhammer_negative_eq_exp_log he d, h0, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

theorem boundaryZeta_real {eps : ℝ} (he : 0 < eps) (x y : ℝ) :
    ∃ z : ℝ, 0 < z ∧ boundaryZeta eps x y = (z : ℂ) := by
  let q := Real.exp (-eps)
  refine ⟨q^((y-x)*(softEdge eps : ℝ)) * Real.exp (negativeProductLog eps (y-x)) /
    Real.exp (negativeProductLog eps (x-y)), by positivity, ?_⟩
  dsimp only [boundaryZeta, q]
  rw [qPochhammer_negative_eq_exp_log he (y-x), qPochhammer_negative_eq_exp_log he (x-y)]
  push_cast
  rfl

theorem eventually_boundaryZeta_norm_bounds (x y : ℝ) :
    ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      (1/2) * ((2 : ℝ)^(2*(x-y)) * eps^(2*(y-x))) ≤ ‖boundaryZeta eps x y‖ ∧
      ‖boundaryZeta eps x y‖ ≤ (3/2) * ((2 : ℝ)^(2*(x-y)) * eps^(2*(y-x))) := by
  obtain ⟨C, hC, h⟩ := boundaryZeta_rate x y
  have hc : Tendsto (fun eps : ℝ => C*eps) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hz : Continuous (fun eps : ℝ => C*eps) := by fun_prop
    simpa using hz.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0), h,
    hc.eventually_le_const (show (0 : ℝ) < 1/2 by norm_num)] with eps he hZ hC'
  let S := (2 : ℝ)^(2*(x-y)) * eps^(2*(y-x))
  have hS : 0 < S := by change 0 < eps at he; dsimp [S]; positivity
  have hB := (abs_norm_sub_norm_le (boundaryZeta eps x y / (S : ℂ)) 1).trans (hZ.trans hC')
  rw [norm_one, norm_div, Complex.norm_real, Real.norm_of_nonneg hS.le, abs_le] at hB
  refine ⟨?_, ?_⟩
  · apply (le_div_iff₀ hS).mp
    linarith [hB.1]
  · apply (div_le_iff₀ hS).mp
    linarith [hB.2]

end KPZJT
