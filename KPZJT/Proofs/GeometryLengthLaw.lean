import KPZJT.Proofs.GeometryLengthIntegral
import KPZJT.Proofs.GeometryMarkov
import KPZJT.Proofs.GeometryHartmanWatsonPositive
import KPZJT.Proofs.GeometryOscillatorLaw

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace KPZJT.Geometry

private def unnormalizedAreaDensity (L variance u v a : ℝ) : ℝ :=
  if 0 < a then
    (Real.pi/Real.sinh Real.pi)*(lengthBStar variance)^(-2*v)*a^(v-u-1)*
      Real.exp (-lengthVariationalConstant/(variance*a))*
      lengthF v (lengthDStar variance*a) (lengthTau L variance)
  else 0

private theorem measurable_unnormalizedAreaDensity (L variance u v : ℝ) :
    Measurable (unnormalizedAreaDensity L variance u v) := by
  have he : Measurable (fun a => Real.exp (-lengthVariationalConstant/(variance*a))) := by fun_prop
  have hF := (measurable_lengthF v (lengthTau L variance)).comp
    (measurable_const.mul measurable_id : Measurable (fun a => lengthDStar variance*a))
  have hP : Measurable (fun a : ℝ => (Real.pi/Real.sinh Real.pi)*(lengthBStar variance)^(-2*v)*a^(v-u-1)) := by
    fun_prop
  exact ((hP.mul he).mul hF).ite measurableSet_Ioi measurable_const

private theorem areaEndpointDensity_nonneg {L variance : ℝ} (hvar : 0 < variance)
    (hHW : ∀ r > 0, 0 ≤ hartmanWatson r (lengthTau L variance)) (a x : ℝ) :
    0 ≤ areaEndpointDensity L variance a x := by
  unfold areaEndpointDensity
  split_ifs with ha
  · have hPos : 0 < lengthBStar variance*Real.exp (x/2)/a :=
      div_pos (mul_pos (lengthBStar_pos hvar) (Real.exp_pos _)) ha
    exact mul_nonneg
      (mul_nonneg (div_nonneg Real.pi_pos.le (by positivity)) (Real.exp_pos _).le)
      (hHW _ hPos)
  · exact le_rfl

private def suppressiveUnnormalized (L variance u v : ℝ) : Measure Profile :=
  (wienerLaw L variance).withDensity (fun η => ENNReal.ofReal (suppressiveGapWeight L variance u v η))

private theorem suppressiveUnnormalized_mass {L variance : ℝ} (hL : 0 < L) (hvar : 0 < variance)
    (u v : ℝ) :
    suppressiveUnnormalized L variance u v univ = ENNReal.ofReal (suppressiveZ L variance u v) := by
  have hh := (suppressiveIntervalTransport hL hvar u v).1
  have hn : 0 ≤ᵐ[wienerLaw L variance] suppressiveGapWeight L variance u v := by
    exact ae_of_all _ fun η => by
      have hArea : 0 ≤ pathArea L η := by
        rw [pathArea_eq_physical_unitArea]
        exact mul_nonneg hL.le (exponentialUnitArea_pos η).le
      unfold suppressiveGapWeight rawGapWeight suppressiveFactor
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hArea _) (Real.exp_pos _).le) (Real.exp_pos _).le
  rw [suppressiveUnnormalized,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hh hn]
  rfl

set_option maxHeartbeats 1100000 in
private theorem suppressiveUnnormalized_area_density {L variance : ℝ} (hL : 0 < L)
    (hvar : 0 < variance) (u v : ℝ) (hJoint : WeightedAreaEndpointLaw L variance)
    (hHW : ∀ r > 0, 0 ≤ hartmanWatson r (lengthTau L variance)) :
    (suppressiveUnnormalized L variance u v).map (pathArea L) =
      volume.withDensity (fun a => ENNReal.ofReal (unnormalizedAreaDensity L variance u v a)) := by
  let m : Measure Profile := (wienerLaw L variance).withDensity
    (fun η => ENNReal.ofReal (suppressiveFactor L variance η))
  let p : Profile → ℝ × ℝ := fun η => (pathArea L η,pathEnd η)
  let k : ℝ × ℝ → ℝ := fun p => areaEndpointDensity L variance p.1 p.2
  let h : ℝ × ℝ → ℝ := fun p => p.1^(-(u+v))*Real.exp (v*p.2)
  have hm : Measurable (fun η : Profile => ENNReal.ofReal (suppressiveFactor L variance η)) := by
    have hA := continuous_pathArea L
    have hB := continuous_quadraticArea L
    unfold suppressiveFactor
    fun_prop
  have hp : Measurable p := (continuous_pathArea L).measurable.prodMk (continuous_eval_const 1).measurable
  have hk : Measurable k := measurable_areaEndpointDensity L variance
  have hh : Measurable h := by dsimp only [h]; fun_prop
  have hD : m.map p = (volume.prod volume).withDensity (fun a => ENNReal.ofReal (k a)) := hJoint
  have hW : suppressiveUnnormalized L variance u v =
      m.withDensity (fun η => ENNReal.ofReal (rawGapWeight L u v η)) := by
    have hr := (continuous_rawGapWeight hL u v).measurable.ennreal_ofReal
    unfold suppressiveUnnormalized
    change _ = ((wienerLaw L variance).withDensity _).withDensity _
    rw [← withDensity_mul _ hm hr]
    congr 1
    funext η
    change ENNReal.ofReal (suppressiveGapWeight L variance u v η) =
      ENNReal.ofReal (suppressiveFactor L variance η)*ENNReal.ofReal (rawGapWeight L u v η)
    rw [← ENNReal.ofReal_mul (show 0 ≤ suppressiveFactor L variance η from (Real.exp_pos _).le),
      suppressiveGapWeight,mul_comm]
  have hMap : ((m.withDensity (fun η => ENNReal.ofReal (rawGapWeight L u v η))).map p) =
      (volume.prod volume).withDensity (fun a => ENNReal.ofReal (k a * h a)) := by
    rw [map_withDensity_of_ae_eq hp hh.ennreal_ofReal
      (ae_of_all _ fun η => (show ENNReal.ofReal (rawGapWeight L u v η) = ENNReal.ofReal (h (p η)) from rfl)),
      hD,← withDensity_mul _ hk.ennreal_ofReal hh.ennreal_ofReal]
    congr 1
    funext a
    change ENNReal.ofReal (k a)*ENNReal.ofReal (h a) = _
    rw [← ENNReal.ofReal_mul (areaEndpointDensity_nonneg hvar hHW _ _)]
  have hK : Measurable (fun a => ENNReal.ofReal (k a * h a)) := (hk.mul hh).ennreal_ofReal
  have hFst : Prod.fst ∘ p = pathArea L := rfl
  rw [hW,← hFst,← Measure.map_map measurable_fst hp,hMap,map_fst_withDensity_prod _ _ hK]
  congr 1
  funext a
  by_cases ha : 0 < a
  · have hEq (x : ℝ) : k (a,x)*h (a,x) =
        a^(-(u+v)) * (Real.exp (v*x)*areaEndpointDensity L variance a x) := by
      dsimp only [k,h]
      ring
    have hInt := areaEndpoint_tilt_integral hL hvar ha v
    have hNonneg : 0 ≤ᵐ[(volume : Measure ℝ)] (fun x =>
        a^(-(u+v))*(Real.exp (v*x)*areaEndpointDensity L variance a x)) :=
      ae_of_all _ fun x => mul_nonneg (Real.rpow_nonneg ha.le _)
        (mul_nonneg (Real.exp_pos _).le (areaEndpointDensity_nonneg hvar hHW _ _))
    simp_rw [hEq]
    rw [← ofReal_integral_eq_lintegral_ofReal (hInt.1.const_mul _) hNonneg,integral_const_mul,hInt.2,
      unnormalizedAreaDensity,if_pos ha]
    congr 1
    rw [show v-u-1 = -(u+v)+(2*v-1) by ring,Real.rpow_add ha]
    ring
  · have hz (x : ℝ) : k (a,x)*h (a,x) = 0 := by
      dsimp only [k]
      rw [areaEndpointDensity,if_neg ha,zero_mul]
    simp only [hz,ENNReal.ofReal_zero,lintegral_zero,unnormalizedAreaDensity,if_neg ha]

private theorem measurable_realBesselK (ν : ℝ) : Measurable (realBesselK ν) := by
  have hm : Measurable (fun p : ℝ × ℝ => Real.exp (-p.1 * Real.cosh p.2) * Real.cosh (ν*p.2)) := by
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

set_option maxHeartbeats 1400000 in
theorem suppressiveZ_exact_of_weighted_joint {L variance : ℝ} (hL : 0 < L) (hvar : 0 < variance)
    (u v : ℝ) (hJoint : WeightedAreaEndpointLaw L variance)
    (hHW : ∀ r > 0, 0 ≤ hartmanWatson r (lengthTau L variance)) :
    suppressiveZ L variance u v = exactSuppressiveNormalization L variance u v ∧
      0 < lengthI u v (lengthTau L variance) := by
  let t := lengthTau L variance
  let b := lengthBStar variance
  let A := lengthVariationalConstant/variance
  let D := lengthDStar variance
  let s := v-u
  let c := (Real.pi/Real.sinh Real.pi)*b^(-2*v)
  let C := (2*Real.pi/Real.sinh Real.pi)*b^(-u-v)
  let U := Ioi (0 : ℝ)
  let ν : Measure ℝ := volume.restrict U
  have hb := lengthBStar_pos hvar
  have hSinh := Real.sinh_pos_iff.mpr Real.pi_pos
  have ht : 0 < t := div_pos (mul_pos hvar hL) (by norm_num)
  have hA : 0 < A := div_pos
    (mul_pos (mul_pos two_pos Real.pi_pos) (div_pos (Real.cosh_pos _) hSinh)) hvar
  have hD : 0 < D := lengthDStar_pos hvar
  have hc : 0 < c := mul_pos (div_pos Real.pi_pos hSinh) (Real.rpow_pos_of_pos hb _)
  have hC : 0 < C := mul_pos (div_pos (mul_pos two_pos Real.pi_pos) hSinh) (Real.rpow_pos_of_pos hb _)
  let g := fun p : ℝ × ℝ => ENNReal.ofReal
    (p.1^(s-1)*p.2^(2*v-1)*hartmanWatson p.2 t * Real.exp (-(A/p.1 + D*p.1*p.2^2)))
  let w := fun r : ℝ => r^(u+v-1)*hartmanWatson r t*realBesselK s (Real.cosh Real.pi*r)
  have hg : Measurable g := by
    have hme : Measurable (fun p : ℝ × ℝ => hartmanWatson p.2 t) :=
      (measurable_hartmanWatson t).comp measurable_snd
    dsimp only [g]
    fun_prop
  have hw : Measurable w := by
    have hme : Measurable (fun r : ℝ => realBesselK s (Real.cosh Real.pi*r)) :=
      (measurable_realBesselK s).comp (by fun_prop)
    have hmf := measurable_hartmanWatson t
    dsimp only [w]
    fun_prop
  have hwNonneg : 0 ≤ᵐ[ν] w := by
    change ∀ᵐ r ∂ν, 0 ≤ w r
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun r hr =>
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _) (hHW r hr))
        (realBesselK_pos s (mul_pos (Real.cosh_pos _) hr)).le
  have hLeft (a : ℝ) (ha : a ∈ U) :
      ENNReal.ofReal (unnormalizedAreaDensity L variance u v a) =
        ENNReal.ofReal c * ∫⁻ r, g (a,r) ∂ν := by
    have ha₀ : 0 < a := ha
    let k := fun r : ℝ => r^(2*v-1)*Real.exp (-(D*a)*r^2)*hartmanWatson r t
    let l := a^(s-1)*Real.exp (-A/a)
    have hl : 0 ≤ l := mul_nonneg (Real.rpow_nonneg ha₀.le _) (Real.exp_pos _).le
    have hK : Integrable k ν := integrable_lengthF ht v (mul_nonneg hD.le ha₀.le)
    have hkNN : 0 ≤ᵐ[ν] k := by
      change ∀ᵐ r ∂ν, 0 ≤ k r
      rw [ae_restrict_iff' measurableSet_Ioi]
      exact ae_of_all _ fun r hr => mul_nonneg
        (mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_pos _).le) (hHW r hr)
    have hg' (r : ℝ) : g (a,r) = ENNReal.ofReal l*ENNReal.ofReal (k r) := by
      rw [← ENNReal.ofReal_mul hl]
      dsimp only [g,k,l]
      rw [neg_add,Real.exp_add]
      congr 1
      ring
    simp_rw [hg']
    have hk : Measurable k := by
      have hm := measurable_hartmanWatson t
      dsimp only [k]
      fun_prop
    rw [lintegral_const_mul _ hk.ennreal_ofReal,← ofReal_integral_eq_lintegral_ofReal hK hkNN,
      ← ENNReal.ofReal_mul hl,← ENNReal.ofReal_mul hc.le,unnormalizedAreaDensity,if_pos ha₀]
    congr 1
    change c*a^(s-1)*Real.exp (-lengthVariationalConstant/(variance*a))*lengthF v (D*a) t =
      c*(l*lengthF v (D*a) t)
    dsimp only [l,A]
    simp only [neg_div,div_div,mul_assoc]
  have hRight (r : ℝ) (hr : r ∈ U) :
      (∫⁻ a, g (a,r) ∂ν) = ENNReal.ofReal (2*b^s)*ENNReal.ofReal (w r) := by
    have hr₀ : 0 < r := hr
    let k := fun a : ℝ => a^(s-1)*Real.exp (-(A/a+(D*r^2)*a))
    let l := r^(2*v-1)*hartmanWatson r t
    have hl : 0 ≤ l := mul_nonneg (Real.rpow_nonneg hr₀.le _) (hHW r hr₀)
    have hDr : 0 < D*r^2 := mul_pos hD (pow_pos hr₀ _)
    have hB : (∫ a, k a ∂ν) =
        2*(A/(D*r^2))^(s/2)*realBesselK s (2*Real.sqrt (A*(D*r^2))) :=
      integral_bessel_normalizer hA hDr s
    have hBpos : 0 < (∫ a, k a ∂ν) := by
      rw [hB]
      exact mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos (div_pos hA hDr) _))
        (realBesselK_pos s (by positivity))
    have hK : Integrable k ν := by
      by_contra he
      exact hBpos.ne' (integral_undef he)
    have hkNN : 0 ≤ᵐ[ν] k := by
      change ∀ᵐ a ∂ν, 0 ≤ k a
      rw [ae_restrict_iff' measurableSet_Ioi]
      exact ae_of_all _ fun a ha => mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ha).le _) (Real.exp_pos _).le
    have hg' (a : ℝ) : g (a,r) = ENNReal.ofReal l*ENNReal.ofReal (k a) := by
      rw [← ENNReal.ofReal_mul hl]
      dsimp only [g,k,l]
      rw [show D*a*r^2 = D*r^2*a by ring]
      congr 1
      ring
    simp_rw [hg']
    have hk : Measurable k := by dsimp only [k]; fun_prop
    rw [lintegral_const_mul _ hk.ennreal_ofReal,← ofReal_integral_eq_lintegral_ofReal hK hkNN,hB,
      ← ENNReal.ofReal_mul hl,← ENNReal.ofReal_mul (mul_nonneg two_pos.le (Real.rpow_nonneg hb.le _))]
    obtain ⟨hScale,hArg⟩ := length_normalizer_constants hvar hr₀
    change A/(D*r^2) = (b/r)^2 at hScale
    change 2*Real.sqrt (A*(D*r^2)) = Real.cosh Real.pi*r at hArg
    rw [hScale,hArg,← Real.rpow_two,← Real.rpow_mul (div_nonneg hb.le hr₀.le),
      show 2*(s/2)=s by ring,Real.div_rpow hb.le hr₀.le]
    congr 1
    dsimp only [l,w]
    have hrPow : r^(2*v-1)/r^s = r^(u+v-1) := by
      rw [← Real.rpow_sub hr₀,show 2*v-1-s = u+v-1 by dsimp only [s]; ring]
    calc
      _ = (2*b^s)*((r^(2*v-1)/r^s)*hartmanWatson r t*realBesselK s (Real.cosh Real.pi*r)) := by
        ring
      _ = _ := by rw [hrPow]
  have hMass := suppressiveUnnormalized_mass hL hvar u v
  have hPdf := suppressiveUnnormalized_area_density hL hvar u v hJoint hHW
  have hLInt : ENNReal.ofReal (suppressiveZ L variance u v) =
      ∫⁻ a, ENNReal.ofReal (unnormalizedAreaDensity L variance u v a) := by
    calc
      _ = suppressiveUnnormalized L variance u v univ := hMass.symm
      _ = ((suppressiveUnnormalized L variance u v).map (pathArea L)) univ := by
        rw [Measure.map_apply (continuous_pathArea L).measurable MeasurableSet.univ,preimage_univ]
      _ = _ := by rw [hPdf,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hMassEq : ENNReal.ofReal (suppressiveZ L variance u v) =
      ENNReal.ofReal C * ∫⁻ r, ENNReal.ofReal (w r) ∂ν := by
    rw [hLInt]
    have hVan : (fun a => ENNReal.ofReal (unnormalizedAreaDensity L variance u v a)) =
        U.indicator (fun a => ENNReal.ofReal (unnormalizedAreaDensity L variance u v a)) := by
      funext a
      by_cases ha : a ∈ U
      · rw [indicator_of_mem ha]
      · have h : ¬ 0 < a := ha
        rw [indicator_of_notMem ha,unnormalizedAreaDensity,if_neg h,ENNReal.ofReal_zero]
    nth_rw 1 [hVan]
    rw [lintegral_indicator measurableSet_Ioi]
    have hEval : (∫⁻ a in U, ENNReal.ofReal (unnormalizedAreaDensity L variance u v a)) =
        ∫⁻ a in U, ENNReal.ofReal c * ∫⁻ r, g (a,r) ∂ν :=
      setLIntegral_congr_fun measurableSet_Ioi hLeft
    rw [hEval,lintegral_const_mul _ hg.lintegral_prod_right',← lintegral_prod _ hg.aemeasurable,
      lintegral_prod_symm _ hg.aemeasurable]
    have hEval' : (∫⁻ r in U, ∫⁻ a, g (a,r) ∂ν) =
        ∫⁻ r in U, ENNReal.ofReal (2*b^s)*ENNReal.ofReal (w r) :=
      setLIntegral_congr_fun measurableSet_Ioi hRight
    rw [hEval',lintegral_const_mul _ hw.ennreal_ofReal,← mul_assoc,← ENNReal.ofReal_mul hc.le]
    congr 2
    dsimp only [c,C,s]
    have hpow : b^(-2*v)*b^(v-u) = b^(-u-v) := by rw [← Real.rpow_add hb]; congr 1; ring
    rw [show (Real.pi/Real.sinh Real.pi*b^(-2*v))*(2*b^(v-u)) =
      (2*Real.pi/Real.sinh Real.pi)*(b^(-2*v)*b^(v-u)) by ring,hpow]
  have hInt : Integrable w ν := by
    have hNot : (∫⁻ r, ENNReal.ofReal (w r) ∂ν) ≠ ∞ := by
      intro h
      rw [h,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne'] at hMassEq
      exact ENNReal.ofReal_ne_top hMassEq
    exact ⟨hw.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hwNonneg).mpr
      (lt_top_iff_ne_top.mpr hNot)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hwNonneg,← ENNReal.ofReal_mul hC.le] at hMassEq
  have hZ := (suppressiveIntervalTransport hL hvar u v).2.1
  have hReal := (ENNReal.ofReal_eq_ofReal_iff hZ.le (mul_nonneg hC.le (integral_nonneg_of_ae hwNonneg))).mp hMassEq
  have hProd : 0 < C * lengthI u v t := hReal ▸ hZ
  exact ⟨hReal, pos_of_mul_pos_right hProd hC.le⟩

private theorem suppressiveGapLaw_eq_normalized {L variance : ℝ} (hL : 0 < L)
    (hvar : 0 < variance) (u v : ℝ) :
    suppressiveGapLaw L variance u v =
      ENNReal.ofReal (suppressiveZ L variance u v)⁻¹ • suppressiveUnnormalized L variance u v := by
  let Z := suppressiveZ L variance u v
  have hZ : 0 < Z := (suppressiveIntervalTransport hL hvar u v).2.1
  let f := fun η => ENNReal.ofReal (suppressiveGapWeight L variance u v η)
  have hf : Measurable f := by
    have hArea := continuous_pathArea L
    have hQuad := continuous_quadraticArea L
    have hr := continuous_rawGapWeight hL u v
    change Measurable (fun η => ENNReal.ofReal (rawGapWeight L u v η *
      Real.exp (-thermalCoefficient variance*quadraticArea L η / (pathArea L η)^2)))
    fun_prop
  unfold suppressiveGapLaw suppressiveUnnormalized
  rw [← withDensity_smul _ hf]
  congr 1
  funext η
  change ENNReal.ofReal (suppressiveGapWeight L variance u v η / Z) =
    ENNReal.ofReal Z⁻¹ * f η
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le)]
  congr 1
  ring

private theorem map_areaDensity_length (D : ℝ → ℝ) (hD : Measurable D) :
    (volume.withDensity (fun a => ENNReal.ofReal (D a))).map (fun a => Real.pi*a) =
      volume.withDensity (fun ℓ => ENNReal.ofReal (D (ℓ/Real.pi) / Real.pi)) := by
  have hMap : Measurable (fun a : ℝ => Real.pi*a) := measurable_const.mul measurable_id
  let g := fun ℓ => ENNReal.ofReal (D (ℓ/Real.pi))
  have hg : Measurable g := (hD.comp (measurable_id.div_const _)).ennreal_ofReal
  rw [map_withDensity_of_ae_eq hMap hg (ae_of_all _ fun a => by
    change ENNReal.ofReal (D a) = ENNReal.ofReal (D ((Real.pi*a)/Real.pi))
    rw [mul_div_cancel_left₀ _ Real.pi_ne_zero]),
    Real.map_volume_mul_left Real.pi_ne_zero,abs_of_nonneg (inv_nonneg.mpr Real.pi_pos.le),
    withDensity_smul_measure,← withDensity_smul _ hg]
  congr 1
  funext ℓ
  change ENNReal.ofReal (Real.pi)⁻¹ * g ℓ = _
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
  congr 1
  ring

private theorem lengthDensity_factor {L variance ℓ : ℝ} (hvar : 0 < variance)
    (u v : ℝ) (hI : 0 < lengthI u v (lengthTau L variance)) :
    (unnormalizedAreaDensity L variance u v (ℓ/Real.pi)/Real.pi) /
      exactSuppressiveNormalization L variance u v = lengthDensity L variance u v ℓ := by
  have hb := lengthBStar_pos hvar
  have hSinh := Real.sinh_pos_iff.mpr Real.pi_pos
  by_cases hℓ : 0 < ℓ
  · unfold unnormalizedAreaDensity exactSuppressiveNormalization lengthDensity lengthPrefactor
    rw [if_pos (div_pos hℓ Real.pi_pos),if_pos hℓ,Real.div_rpow hℓ.le Real.pi_pos.le,
      Real.mul_rpow Real.pi_pos.le hb.le, ← div_mul_eq_mul_div]
    have hExp : -lengthVariationalConstant/(variance*(ℓ/Real.pi)) =
        -lengthExponentConstant/(variance*ℓ) := by
      unfold lengthVariationalConstant lengthExponentConstant
      field_simp [hℓ.ne',hvar.ne',hSinh.ne',Real.pi_ne_zero]
    rw [hExp,show lengthDStar variance * (ℓ/Real.pi) = lengthDStar variance*ℓ/Real.pi by ring]
    have hp : Real.pi^(v-u-1) = (Real.pi^(u-v))⁻¹/Real.pi := by
      rw [Real.rpow_sub_one Real.pi_ne_zero,show v-u = -(u-v) by ring,Real.rpow_neg Real.pi_pos.le]
    have hB : (lengthBStar variance)^(-2*v) =
        (lengthBStar variance)^(-u-v)*(lengthBStar variance)^(u-v) := by
      rw [← Real.rpow_add hb,show -u-v+(u-v) = -2*v by ring]
    rw [hp,hB]
    have hπ := (Real.rpow_pos_of_pos Real.pi_pos (u-v)).ne'
    have hB' := (Real.rpow_pos_of_pos hb (-u-v)).ne'
    field_simp [hπ,hB',hI.ne',hSinh.ne',Real.pi_ne_zero]
  · have hA : ¬ 0 < ℓ/Real.pi := fun h => hℓ ((div_pos_iff_of_pos_right Real.pi_pos).mp h)
    simp [unnormalizedAreaDensity,lengthDensity,hℓ,hA]

theorem exactLengthLaw_of_weighted_joint {L variance : ℝ} (hL : 0 < L) (hvar : 0 < variance)
    (u v : ℝ) (hJoint : WeightedAreaEndpointLaw L variance)
    (hHW : ∀ r > 0, 0 ≤ hartmanWatson r (lengthTau L variance))
    (hPos : ∃ r > 0, 0 < hartmanWatson r (lengthTau L variance)) : ExactLengthLaw L variance u v := by
  obtain ⟨hZ,hI⟩ := suppressiveZ_exact_of_weighted_joint hL hvar u v hJoint hHW
  have hPdf : Measurable (lengthDensity L variance u v) := by
    have hF : Measurable (fun ℓ => lengthF v (lengthDStar variance*ℓ/Real.pi) (lengthTau L variance)) :=
      (measurable_lengthF v _).comp (by fun_prop)
    have hP : Measurable (fun ℓ => lengthPrefactor L variance u v ℓ) := by
      unfold lengthPrefactor
      fun_prop
    exact (hP.mul hF).ite measurableSet_Ioi measurable_const
  have hPush : (suppressiveGapLaw L variance u v).map (lengthValue L) =
      volume.withDensity (fun ℓ => ENNReal.ofReal (lengthDensity L variance u v ℓ)) := by
    have hLen : lengthValue L = (fun a => Real.pi*a) ∘ pathArea L := by
      funext η
      exact lengthValue_eq_pi_pathArea L η
    have hScale : Measurable (fun a : ℝ => Real.pi*a) := measurable_const.mul measurable_id
    have hLenMeas : Measurable (lengthValue L) := hLen.symm ▸ hScale.comp (continuous_pathArea L).measurable
    rw [suppressiveGapLaw_eq_normalized hL hvar u v,Measure.map_smul _ hLenMeas.aemeasurable,
      hLen,← Measure.map_map hScale (continuous_pathArea L).measurable,
      suppressiveUnnormalized_area_density hL hvar u v hJoint hHW,
      map_areaDensity_length _ (measurable_unnormalizedAreaDensity _ _ _ _)]
    have hD : Measurable (fun ℓ => ENNReal.ofReal
        (unnormalizedAreaDensity L variance u v (ℓ/Real.pi)/Real.pi)) :=
      (((measurable_unnormalizedAreaDensity L variance u v).comp
        (measurable_id.div_const _)).div_const _).ennreal_ofReal
    rw [← withDensity_smul _ hD]
    congr 1
    funext ℓ
    have hPos := (suppressiveIntervalTransport hL hvar u v).2.1
    change ENNReal.ofReal (suppressiveZ L variance u v)⁻¹ * ENNReal.ofReal
      (unnormalizedAreaDensity L variance u v (ℓ/Real.pi)/Real.pi) = _
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hPos.le)]
    congr 1
    rw [mul_comm,← div_eq_mul_inv,hZ,lengthDensity_factor hvar u v hI]
  refine ⟨hI,hPdf,?_,hZ,hPush,?_⟩
  · intro ℓ hℓ
    unfold lengthDensity lengthPrefactor
    rw [if_pos hℓ]
    have hF := lengthF_pos (div_pos (mul_pos hvar hL) (by norm_num : (0:ℝ) < 4)) v
      (div_nonneg (mul_nonneg (lengthDStar_pos hvar).le hℓ.le) Real.pi_pos.le) hHW hPos
    exact mul_pos (mul_pos (mul_pos
      (div_pos (Real.rpow_pos_of_pos (mul_pos Real.pi_pos (lengthBStar_pos hvar)) _) (mul_pos two_pos hI))
      (Real.rpow_pos_of_pos hℓ _)) (Real.exp_pos _)) hF
  · let : BorelSpace IntervalDiffeomorphism :=
      inferInstanceAs (BorelSpace {d : Profile // (∀ t, 0 < d t) ∧ unitPrimitive d 1 = 1})
    have hMeas : Measurable (intervalLength L) := by
      have hEval : Measurable (fun φ : IntervalDiffeomorphism => φ.val 0) :=
        (continuous_eval_const 0).measurable.comp measurable_subtype_coe
      exact measurable_const.div (hEval.div_const _)
    unfold suppressiveIntervalLaw
    rw [Measure.map_map hMeas continuous_intervalClock.measurable]
    have hAe : (intervalLength L ∘ intervalClock) =ᵐ[suppressiveGapLaw L variance u v] lengthValue L := by
      have hZero : ∀ᵐ η ∂wienerLaw L variance, (η : Profile) 0 = 0 :=
        ProbabilityTheory.ae_eval_zero_wienerMeasure (variance * L).toNNReal
      have hAC : suppressiveGapLaw L variance u v ≪ wienerLaw L variance :=
        withDensity_absolutelyContinuous _ _
      have hAnchor : ∀ᵐ η ∂suppressiveGapLaw L variance u v, (η : Profile) 0 = 0 := hAC.ae_le hZero
      exact hAnchor.mono fun η hη => intervalLength_intervalClock L η hη
    rw [Measure.map_congr hAe]
    exact hPush

theorem intervalGeometry_of_weighted_joint {L variance : ℝ} (hL : 0 < L) (hv : 0 < variance)
    (u v : ℝ) (hJ : WeightedAreaEndpointLaw L variance) : IntervalGeometry L variance u v := by
  have hT : 0 < lengthTau L variance := div_pos (mul_pos hv hL) (by norm_num)
  have hHW r (hr : 0 < r) := hartmanWatson_nonneg hr hT
  have hPos := hartmanWatson_pos_somewhere hT
  have hExact := exactLengthLaw_of_weighted_joint hL hv u v hJ hHW hPos
  have hMellin := hwMellin_pos hT v hHW hPos
  exact ⟨intervalTransport hL hv u v, hExact, lengthExpansion_of_pos hL hv u v hExact.1 hMellin,
    augmentedCutting hL hv u v, intervalGluing hv.le u v⟩

theorem intervalGeometry_of_oscillator {L variance : ℝ} (hL : 0 < L) (hv : 0 < variance)
    (u v : ℝ) (hLaw : OscillatorAreaEndpointLaw L variance) : IntervalGeometry L variance u v :=
  intervalGeometry_of_weighted_joint hL hv u v (weightedAreaEndpointLaw_of_oscillator hL hv hLaw)

end KPZJT.Geometry
