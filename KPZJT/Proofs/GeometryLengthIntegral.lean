import KPZJT.Proofs.GeometryLengthExpansion
import Mathlib.MeasureTheory.Function.JacobianOneDim
import KPZJT.Proofs.GeometryRealBessel

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace KPZJT.Geometry

theorem measurable_lengthF (v t : ℝ) : Measurable (fun z => lengthF v z t) := by
  have hf : Measurable (fun p : ℝ × ℝ => p.2^(2*v-1)*Real.exp (-p.1*p.2^2)) := by fun_prop
  exact (hf.mul ((measurable_hartmanWatson t).comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_areaEndpointDensity (L variance : ℝ) :
    Measurable (Function.uncurry (areaEndpointDensity L variance)) := by
  have hArg : Measurable (fun p : ℝ × ℝ => lengthBStar variance * Real.exp (p.2/2) / p.1) := by
    fun_prop
  have hHW := (measurable_hartmanWatson (lengthTau L variance)).comp hArg
  have hP : Measurable (fun p : ℝ × ℝ => Real.pi / (2*p.1*Real.sinh Real.pi) *
      Real.exp (-lengthVariationalConstant / (variance*p.1) * (1+Real.exp p.2))) := by fun_prop
  change Measurable (fun p : ℝ × ℝ => if 0 < p.1 then
    (Real.pi/(2*p.1*Real.sinh Real.pi) *
      Real.exp (-lengthVariationalConstant/(variance*p.1)*(1+Real.exp p.2))) *
    hartmanWatson (lengthBStar variance*Real.exp (p.2/2)/p.1) (lengthTau L variance) else 0)
  exact (hP.mul hHW).ite (measurableSet_lt measurable_const measurable_fst) measurable_const

theorem lengthF_pos {t : ℝ} (ht : 0 < t) (v : ℝ) {z : ℝ} (hz : 0 ≤ z)
    (hHW : ∀ r > 0, 0 ≤ hartmanWatson r t)
    (hPos : ∃ r > 0, 0 < hartmanWatson r t) : 0 < lengthF v z t := by
  unfold lengthF
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · obtain ⟨r, hr, hh⟩ := hPos
    have hc : ContinuousAt (fun x => hartmanWatson x t) r :=
      (continuousOn_hartmanWatson ht).continuousAt (Ici_mem_nhds hr)
    have hn : Function.support (fun x => x^(2*v-1)*Real.exp (-z*x^2)*hartmanWatson x t) ∩
        Ioi 0 ∈ 𝓝 r := by
      filter_upwards [eventually_gt_nhds hr, hc.tendsto.eventually_const_lt hh] with x hx hp
      exact ⟨(mul_pos (mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _)) hp).ne', hx⟩
    exact volume.measure_pos_of_mem_nhds hn
  · change ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ r^(2*v-1)*Real.exp (-z*r^2)*hartmanWatson r t
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun r hr =>
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_pos _).le) (hHW r hr)
  · exact integrable_lengthF ht v hz

theorem hwMellin_pos {t : ℝ} (ht : 0 < t) (v : ℝ)
    (hHW : ∀ r > 0, 0 ≤ hartmanWatson r t)
    (hPos : ∃ r > 0, 0 < hartmanWatson r t) : 0 < hwMellin v t := by
  simpa [lengthF,hwMellin] using lengthF_pos ht v (z := 0) le_rfl hHW hPos

private theorem linear_image_Ioi {d : ℝ} (hd : 0 < d) :
    (fun x : ℝ => d*x) '' Ioi 0 = Ioi 0 := by
  ext x
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact mul_pos hd hr
  · intro hx
    exact ⟨x/d,div_pos hx hd,mul_div_cancel₀ _ hd.ne'⟩

set_option maxHeartbeats 950000 in
theorem integral_bessel_normalizer {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (ν : ℝ) :
    (∫ a in Ioi (0 : ℝ), a^(ν-1)*Real.exp (-(A/a+B*a))) =
      2*(A/B)^(ν/2)*realBesselK ν (2*Real.sqrt (A*B)) := by
  let s := Real.sqrt (A/B)
  let q := Real.sqrt (A*B)
  have hs : 0 < s := Real.sqrt_pos.2 (div_pos hA hB)
  have hq : 0 < q := Real.sqrt_pos.2 (mul_pos hA hB)
  have hs₂ : s^2 = A/B := Real.sq_sqrt (div_nonneg hA.le hB.le)
  have hq₂ : q^2 = A*B := Real.sq_sqrt (mul_nonneg hA.le hB.le)
  have hBs : B*s = q := by
    have h : (B*s)^2 = q^2 := by rw [mul_pow,hs₂,hq₂]; field_simp <;> ring
    exact le_antisymm
      ((sq_le_sq₀ (mul_nonneg hB.le hs.le) hq.le).mp h.le)
      ((sq_le_sq₀ hq.le (mul_nonneg hB.le hs.le)).mp h.ge)
  have hAs : A/s = q := by
    apply (div_eq_iff hs.ne').mpr
    rw [← hBs,mul_assoc,← pow_two,hs₂,mul_div_cancel₀ _ hB.ne']
  let f := fun a : ℝ => a^(ν-1)*Real.exp (-(A/a+B*a))
  have hD (u : ℝ) : HasDerivAt (fun x : ℝ => s*x) s u := by simpa using (hasDerivAt_id u).const_mul s
  have h_inj : Function.Injective (fun x : ℝ => s*x) := mul_right_injective₀ hs.ne'
  have hCov := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (fun u _ => (hD u).hasDerivWithinAt) h_inj.injOn f
  rw [linear_image_Ioi hs] at hCov
  have hEq : (∫ u in Ioi (0 : ℝ), |s| • f (s*u)) =
      s^ν * (∫ u in Ioi (0 : ℝ), u^(ν-1)*Real.exp (-((2*q)/2)*(u+u⁻¹))) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    change 0 < u at hu
    change |s| * ((s*u)^(ν-1)*Real.exp (-(A/(s*u)+B*(s*u)))) = _
    rw [abs_of_pos hs, Real.mul_rpow hs.le hu.le, show A/(s*u) = q/u by rw [← div_div,hAs],
      ← mul_assoc B, hBs, show (2*q)/2 = q by ring,
      show -(q/u+q*u) = -q*(u+u⁻¹) by rw [div_eq_mul_inv]; ring]
    have h := Real.rpow_add hs 1 (ν-1)
    rw [show (1 : ℝ)+(ν-1) = ν by ring,Real.rpow_one] at h
    rw [h]
    ring
  have hK := realBesselK_eq_basset_integral ν (show 0 < 2*q by positivity)
  have hsν : s^ν = (A/B)^(ν/2) := by
    rw [show s = Real.sqrt (A/B) from rfl, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (div_nonneg hA.le hB.le)]
    congr 1
    ring
  change (∫ a in Ioi (0 : ℝ), f a) = _
  rw [hCov,hEq,hsν]
  change _ = 2*(A/B)^(ν/2)*realBesselK ν (2*q)
  rw [hK]
  ring

theorem length_normalizer_constants {variance r : ℝ} (hvar : 0 < variance) (hr : 0 < r) :
    (lengthVariationalConstant/variance)/(lengthDStar variance*r^2) =
      (lengthBStar variance/r)^2 ∧
    2*Real.sqrt ((lengthVariationalConstant/variance)*(lengthDStar variance*r^2)) =
      Real.cosh Real.pi*r := by
  have hs := Real.sinh_pos_iff.mpr Real.pi_pos
  have hc := Real.cosh_pos Real.pi
  constructor
  · unfold lengthVariationalConstant lengthDStar lengthBStar
    field_simp [hvar.ne',hr.ne',hs.ne',hc.ne',Real.pi_ne_zero]
    ring
  · have h : (lengthVariationalConstant/variance)*(lengthDStar variance*r^2) =
        ((Real.cosh Real.pi*r)/2)^2 := by
      unfold lengthVariationalConstant lengthDStar
      field_simp [hvar.ne',hs.ne',Real.pi_ne_zero]
      ring
    rw [h,Real.sqrt_sq_eq_abs,abs_of_pos (by positivity)]
    ring

theorem lengthBStar_scale {variance : ℝ} (hvar : 0 < variance) :
    (lengthVariationalConstant/variance)/(lengthBStar variance)^2 = lengthDStar variance := by
  unfold lengthVariationalConstant lengthBStar lengthDStar
  field_simp [hvar.ne',Real.pi_ne_zero,(Real.sinh_pos_iff.mpr Real.pi_pos).ne']
  ring

set_option maxHeartbeats 950000 in
theorem areaEndpoint_tilt_integral {L variance a : ℝ} (hL : 0 < L)
    (hvar : 0 < variance) (ha : 0 < a) (v : ℝ) :
    Integrable (fun x => Real.exp (v*x)*areaEndpointDensity L variance a x) ∧
    (∫ x : ℝ, Real.exp (v*x)*areaEndpointDensity L variance a x) =
      (Real.pi/Real.sinh Real.pi)*(lengthBStar variance)^(-2*v)*a^(2*v-1)*
        Real.exp (-lengthVariationalConstant/(variance*a))*
        lengthF v (lengthDStar variance*a) (lengthTau L variance) := by
  let A := lengthVariationalConstant/variance
  let b := lengthBStar variance
  let D := lengthDStar variance
  let t := lengthTau L variance
  let c := (Real.pi/Real.sinh Real.pi)*b^(-2*v)*a^(2*v-1)*Real.exp (-A/a)
  let f := fun x : ℝ => Real.exp (v*x)*areaEndpointDensity L variance a x
  let g := fun r : ℝ => 2*Real.log (a*r/b)
  have hb : 0 < b := lengthBStar_pos hvar
  have ht : 0 < t := div_pos (mul_pos hvar hL) (by norm_num)
  have hD : 0 < D := lengthDStar_pos hvar
  have hScale : A/b^2 = D := lengthBStar_scale hvar
  have hA : A = D*b^2 := (div_eq_iff (pow_ne_zero _ hb.ne')).mp hScale
  have hDeriv (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : HasDerivAt g (2/r) r := by
    change 0 < r at hr
    have hpos := div_pos (mul_pos ha hr) hb
    have hLin : HasDerivAt (fun r : ℝ => a*r/b) (a/b) r := by
      simpa using (((hasDerivAt_id r).const_mul a).div_const b)
    convert (hLin.log hpos.ne').const_mul 2 using 1
    field_simp
  have hInj : InjOn g (Ioi 0) := by
    intro r hr s hs h
    change 0 < r at hr
    change 0 < s at hs
    change 2*Real.log (a*r/b) = 2*Real.log (a*s/b) at h
    have he := Real.strictMonoOn_log.injOn (div_pos (mul_pos ha hr) hb) (div_pos (mul_pos ha hs) hb)
      ((mul_right_inj' (by norm_num : (2:ℝ) ≠ 0)).mp h)
    exact (mul_right_inj' ha.ne').mp ((div_left_inj₀ hb.ne').mp he)
  have hImg : g '' Ioi (0 : ℝ) = univ := by
    refine eq_univ_of_forall (fun x => ?_)
    refine ⟨b * Real.exp (x/2) / a, div_pos (mul_pos hb (Real.exp_pos _)) ha,?_⟩
    dsimp only [g]
    rw [show a*(b * Real.exp (x/2)/a)/b = Real.exp (x/2) by field_simp,
      Real.log_exp]
    ring
  have hPoint (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      |2/r| • f (g r) = c*(r^(2*v-1)*Real.exp (-(D*a)*r^2)*hartmanWatson r t) := by
    change 0 < r at hr
    have hPos := div_pos (mul_pos ha hr) hb
    have hExp : Real.exp (g r/2) = a*r/b := by
      dsimp only [g]
      rw [show 2*Real.log (a*r/b)/2 = Real.log (a*r/b) by ring, Real.exp_log hPos]
    have hPower : Real.exp (v*g r) = a^(2*v)*r^(2*v)*b^(-2*v) := by
      dsimp only [g]
      rw [show v*(2*Real.log (a*r/b)) = Real.log (a*r/b)*(2*v) by ring,
        ← Real.rpow_def_of_pos hPos,Real.div_rpow (mul_nonneg ha.le hr.le) hb.le,
        Real.mul_rpow ha.le hr.le,div_eq_mul_inv,show -2*v = -(2*v) by ring,Real.rpow_neg hb.le]
    have hExp₁ : Real.exp (g r) = (a*r/b)^2 := by
      rw [← hExp,← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hExp₂ : Real.exp (-lengthVariationalConstant/(variance*a)*(1+Real.exp (g r))) =
        Real.exp (-A/a)*Real.exp (-(D*a)*r^2) := by
      rw [hExp₁,← Real.exp_add]
      congr 1
      have hCoeff : -lengthVariationalConstant/(variance*a) = -A/a := by
        dsimp only [A]
        simp only [neg_div,div_div]
      rw [hCoeff,hA]
      field_simp [ha.ne',hb.ne']
      ring
    change |2/r| * (Real.exp (v*g r)*areaEndpointDensity L variance a (g r)) = _
    rw [abs_of_pos (div_pos two_pos hr),areaEndpointDensity,if_pos ha,hPower,hExp₂,hExp]
    have hArg : lengthBStar variance * (a*r/b)/a = r := by change b*(a*r/b)/a = r; field_simp
    rw [hArg,show t = lengthTau L variance from rfl]
    dsimp only [c]
    rw [Real.rpow_sub_one ha.ne',Real.rpow_sub_one hr.ne']
    field_simp
  have hLinCov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun r hr => (hDeriv r hr).hasDerivWithinAt) hInj f
  rw [hImg,setIntegral_univ] at hLinCov
  have hJ := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun r hr => (hDeriv r hr).hasDerivWithinAt) hInj f)
  rw [hImg,integrableOn_univ] at hJ
  have hg : IntegrableOn (fun r : ℝ => c*(r^(2*v-1)*Real.exp (-(D*a)*r^2)*hartmanWatson r t)) (Ioi 0) :=
    (integrable_lengthF ht v (mul_nonneg hD.le ha.le)).const_mul c
  refine ⟨hJ.2 (hg.congr_fun (fun r hr => (hPoint r hr).symm) measurableSet_Ioi),?_⟩
  change (∫ x, f x) = _
  rw [hLinCov,setIntegral_congr_fun measurableSet_Ioi hPoint,integral_const_mul]
  change c * lengthF v (D*a) t = _
  dsimp only [c,A,b,D,t]
  simp only [neg_div,div_div]

end KPZJT.Geometry
