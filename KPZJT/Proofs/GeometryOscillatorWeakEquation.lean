import KPZJT.Proofs.GeometryHartmanWatsonHeat
import KPZJT.Proofs.GeometryOscillatorMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace KPZJT.Geometry

private theorem intervalIntegral_swap_continuousOn {l u L U : ℝ}
    {f : ℝ → ℝ → ℝ} (hl : l ≤ u) (hL : L ≤ U)
    (hf : ContinuousOn f.uncurry (Icc l u ×ˢ Icc L U)) :
    (∫ x in l..u, ∫ y in L..U, f x y) = ∫ y in L..U, ∫ x in l..u, f x y := by
  apply intervalIntegral_intervalIntegral_swap
  rw [uIoc_of_le hl, uIoc_of_le hL]
  exact (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private theorem intervalIntegral_rotate_continuousOn {t₀ t₁ a₀ a₁ b₀ b₁ : ℝ}
    (ht : t₀ ≤ t₁) (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁) {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc t₀ t₁ ×ˢ (Icc a₀ a₁ ×ˢ Icc b₀ b₁))) :
    (∫ a in a₀..a₁, ∫ b in b₀..b₁, ∫ t in t₀..t₁, f (t,a,b)) =
      ∫ t in t₀..t₁, ∫ a in a₀..a₁, ∫ b in b₀..b₁, f (t,a,b) := by
  let μt := (volume : Measure ℝ).restrict (Ioc t₀ t₁)
  let μa := (volume : Measure ℝ).restrict (Ioc a₀ a₁)
  let μb := (volume : Measure ℝ).restrict (Ioc b₀ b₁)
  have hIC : IntegrableOn f (Icc t₀ t₁ ×ˢ (Icc a₀ a₁ ×ˢ Icc b₀ b₁))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)) :=
    hf.integrableOn_compact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hI : Integrable f (μt.prod (μa.prod μb)) := by
    simpa only [μt,μa,μb, Measure.prod_restrict, IntegrableOn] using hIC.mono_set
      (Set.prod_mono Ioc_subset_Icc_self (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
  simp only [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ha,
    intervalIntegral.integral_of_le hb]
  change (∫ a, ∫ b, ∫ t, f (t,a,b) ∂μt ∂μb ∂μa) = ∫ t, ∫ a, ∫ b, f (t,a,b) ∂μb ∂μa ∂μt
  calc
    _ = ∫ p, ∫ t, f (t,p) ∂μt ∂μa.prod μb := (integral_prod _ hI.integral_prod_right).symm
    _ = ∫ t, ∫ p, f (t,p) ∂μa.prod μb ∂μt := (integral_integral_swap (f := fun t p => f (t,p)) hI).symm
    _ = _ := integral_congr_ae (hI.prod_right_ae.mono fun _ h => integral_prod _ h)

private theorem integral_mul_secondDerivative {l u : ℝ} (hlu : l ≤ u)
    {f f' f'' ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψl : ψ l = 0) (hψu : ψ u = 0)
    (hψ'l : deriv ψ l = 0) (hψ'u : deriv ψ u = 0)
    (hf : ∀ b ∈ Icc l u, HasDerivAt f (f' b) b)
    (hf' : ∀ b ∈ Icc l u, HasDerivAt f' (f'' b) b)
    (hf'c : ContinuousOn f' (Icc l u))
    (hf''c : ContinuousOn f'' (Icc l u)) :
    (∫ b in l..u, ψ b * f'' b) = ∫ b in l..u, deriv (deriv ψ) b * f b := by
  have hψ' : ContDiff ℝ 1 (deriv ψ) := hψ.deriv'
  have hψ'' : Continuous (deriv (deriv ψ)) := hψ'.continuous_deriv_one
  have hI₁ := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := ψ) (v := f')
    (fun x _ => (hψ.differentiable (by norm_num) x).hasDerivAt)
    (fun x hx => hf' x (uIcc_of_le hlu ▸ hx))
    ((hψ.continuous_deriv (by norm_num)).intervalIntegrable l u)
    (hf''c.intervalIntegrable_of_Icc hlu)
  have hI₂ := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := deriv ψ) (v := f)
    (fun x _ => (hψ'.differentiable_one x).hasDerivAt)
    (fun x hx => hf x (uIcc_of_le hlu ▸ hx))
    (hψ''.intervalIntegrable l u) (hf'c.intervalIntegrable_of_Icc hlu)
  simp only [hψl,hψu,hψ'l,hψ'u,zero_mul,sub_zero,zero_sub] at hI₁ hI₂
  rw [hI₁,hI₂,neg_neg]

private theorem integral_exp_mul_areaDerivative {l u lam : ℝ} (hlu : l ≤ u)
    {f f' : ℝ → ℝ} (hf : ∀ a ∈ Icc l u, HasDerivAt f (f' a) a)
    (hf' : ContinuousOn f' (Icc l u)) :
    (∫ a in l..u, Real.exp (-lam*a) * f' a) =
      Real.exp (-lam*u)*f u - Real.exp (-lam*l)*f l +
        lam * ∫ a in l..u, Real.exp (-lam*a) * f a := by
  have hExp (a : ℝ) : HasDerivAt (fun a => Real.exp (-lam*a)) (-lam*Real.exp (-lam*a)) a := by
    simpa only [id_eq,mul_one,mul_comm] using ((hasDerivAt_id a).const_mul (-lam)).exp
  have hExpC : Continuous (fun a => -lam*Real.exp (-lam*a)) := by fun_prop
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := fun a => Real.exp (-lam*a))
    (fun a _ => hExp a) (fun a ha => hf a (uIcc_of_le hlu ▸ ha))
    (hExpC.intervalIntegrable _ _) (hf'.intervalIntegrable_of_Icc hlu)]
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
  ring

private def oscillatorPositiveDomain : Set (ℝ × ℝ × ℝ) :=
  Ioi 0 ×ˢ (Ioi 0 ×ˢ univ)

private abbrev oscillatorDensityTimeDerivative (ω : ℝ) (p : ℝ × ℝ × ℝ) :=
  deriv (fun s => standardOscillatorDensity s ω p.2) p.1

private abbrev oscillatorDensityAreaDerivative (ω : ℝ) (p : ℝ × ℝ × ℝ) :=
  deriv (fun a => standardOscillatorDensity p.1 ω (a,p.2.2)) p.2.1

private abbrev oscillatorDensityEndpointDerivative (ω : ℝ) (p : ℝ × ℝ × ℝ) :=
  deriv (fun b => standardOscillatorDensity p.1 ω (p.2.1,b)) p.2.2

private abbrev oscillatorDensityEndpointSecondDerivative (ω : ℝ) (p : ℝ × ℝ × ℝ) :=
  deriv (deriv (fun b => standardOscillatorDensity p.1 ω (p.2.1,b))) p.2.2

private theorem oscillatorDensity_continuousOn {ω : ℝ} (hω : 0 < ω) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => standardOscillatorDensity p.1 ω p.2) oscillatorPositiveDomain ∧
    ContinuousOn (oscillatorDensityTimeDerivative ω) oscillatorPositiveDomain ∧
    ContinuousOn (oscillatorDensityAreaDerivative ω) oscillatorPositiveDomain ∧
    ContinuousOn (oscillatorDensityEndpointDerivative ω) oscillatorPositiveDomain ∧
    ContinuousOn (oscillatorDensityEndpointSecondDerivative ω) oscillatorPositiveDomain := by
  have hC (p : ℝ × ℝ × ℝ) (hp : p ∈ oscillatorPositiveDomain) :
      ContinuousAt (fun q : ℝ × ℝ × ℝ => standardOscillatorDensity q.1 ω q.2) p ∧
      ContinuousAt (oscillatorDensityTimeDerivative ω) p ∧
      ContinuousAt (oscillatorDensityAreaDerivative ω) p ∧
      ContinuousAt (oscillatorDensityEndpointDerivative ω) p ∧
      ContinuousAt (oscillatorDensityEndpointSecondDerivative ω) p := by
    obtain ⟨t,a,b⟩ := p
    have ht : 0 < t := hp.1
    have ha : 0 < a := hp.2.1
    exact continuousAt_standardOscillatorDensity_derivatives hω ht ha b hartmanWatson_heatEquation
      (fun _ hr _ hs => ⟨continuousAt_hartmanWatson_pair hr hs,
        continuousAt_hartmanWatson_radiusDerivatives hr hs⟩)
  exact ⟨fun p hp => (hC p hp).1.continuousWithinAt,
    fun p hp => (hC p hp).2.1.continuousWithinAt,
    fun p hp => (hC p hp).2.2.1.continuousWithinAt,
    fun p hp => (hC p hp).2.2.2.1.continuousWithinAt,
    fun p hp => (hC p hp).2.2.2.2.continuousWithinAt⟩

private def oscillatorRectangle (a₀ a₁ b₀ b₁ : ℝ) : Measure (ℝ × ℝ) :=
  ((volume : Measure ℝ).restrict (Ioc a₀ a₁)).prod (volume.restrict (Ioc b₀ b₁))

private theorem oscillatorRectangle_integrable {a₀ a₁ b₀ b₁ : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (Icc a₀ a₁ ×ˢ Icc b₀ b₁)) : Integrable F (oscillatorRectangle a₀ a₁ b₀ b₁) := by
  have h := (hF.integrableOn_compact (μ := (volume : Measure ℝ).prod volume)
    (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simpa only [oscillatorRectangle, Measure.prod_restrict, IntegrableOn] using h

private theorem integral_oscillatorRectangle {a₀ a₁ b₀ b₁ : ℝ} (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁)
    {F : ℝ × ℝ → ℝ} (hF : Integrable F (oscillatorRectangle a₀ a₁ b₀ b₁)) :
    (∫ p, F p ∂oscillatorRectangle a₀ a₁ b₀ b₁) = ∫ a in a₀..a₁, ∫ b in b₀..b₁, F (a,b) := by
  rw [oscillatorRectangle, integral_prod _ hF]
  simp only [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le hb]

private theorem integral_oscillatorRectangle_symm {a₀ a₁ b₀ b₁ : ℝ} (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁)
    {F : ℝ × ℝ → ℝ} (hF : Integrable F (oscillatorRectangle a₀ a₁ b₀ b₁)) :
    (∫ p, F p ∂oscillatorRectangle a₀ a₁ b₀ b₁) = ∫ b in b₀..b₁, ∫ a in a₀..a₁, F (a,b) := by
  rw [oscillatorRectangle, integral_prod_symm _ hF]
  simp only [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le hb]

private theorem ae_oscillatorRectangle {a₀ a₁ b₀ b₁ : ℝ} :
    ∀ᵐ p ∂oscillatorRectangle a₀ a₁ b₀ b₁, p ∈ Icc a₀ a₁ ×ˢ Icc b₀ b₁ := by
  rw [oscillatorRectangle, Measure.prod_restrict]
  exact ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp =>
    ⟨Ioc_subset_Icc_self hp.1,Ioc_subset_Icc_self hp.2⟩

private theorem oscillatorDensity_area_boundaries {ω m N : ℝ} (hω : 0 < ω) (hm : 0 < m) (hN : m ≤ N)
    (b₀ b₁ : ℝ) :
    TendstoUniformlyOn (fun a (p : ℝ × ℝ) => standardOscillatorDensity p.1 ω (a,p.2))
      (fun _ => 0) (𝓝[>] 0) (Icc m N ×ˢ Icc b₀ b₁) ∧
    TendstoUniformlyOn (fun a (p : ℝ × ℝ) => standardOscillatorDensity p.1 ω (a,p.2))
      (fun _ => 0) atTop (Icc m N ×ˢ Icc b₀ b₁) := by
  obtain ⟨C,hC,hBound⟩ := hartmanWatson_radius_bound_uniform hm hN
  let r (a b : ℝ) := ω * Real.exp b / Real.sinh (ω*a)
  let A := Real.exp (-b₀) * C
  have hA : 0 ≤ A := by unfold A; positivity
  have hr (a b : ℝ) (ha : 0 < a) : 0 < r a b :=
    div_pos (mul_pos hω (Real.exp_pos _)) (Real.sinh_pos_iff.mpr (mul_pos hω ha))
  have hDensity {t a b : ℝ} (ht : t ∈ Icc m N) (ha : 0 < a) (hb : b₀ ≤ b) :
      ‖standardOscillatorDensity t ω (a,b)‖ ≤ A * ((r a b)^2 * Real.exp (-r a b)) := by
    have hs : 0 < Real.sinh (ω*a) := Real.sinh_pos_iff.mpr (mul_pos hω ha)
    have hE : Real.exp (-ω/2 * (Real.cosh (ω*a)/Real.sinh (ω*a)) * (1+Real.exp (2*b))) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hω.le) (by norm_num))
        (div_nonneg (Real.cosh_pos _).le hs.le)) (by positivity)
    have hCoeff : ω / Real.sinh (ω*a) = Real.exp (-b) * r a b := by
      have hE : Real.exp (-b) * Real.exp b = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc
        _ = (Real.exp (-b) * Real.exp b) * (ω/Real.sinh (ω*a)) := by rw [hE,one_mul]
        _ = _ := by unfold r; ring
    rw [Real.norm_eq_abs,standardOscillatorDensity, ite_eq_left ha, abs_mul,abs_mul,
      abs_of_nonneg (div_nonneg hω.le hs.le),abs_of_nonneg (Real.exp_pos _).le]
    change _ * _ * |hartmanWatson (r a b) t| ≤ _
    calc
      _ ≤ (ω/Real.sinh (ω*a)) * 1 * (C * r a b * Real.exp (-r a b)) := by gcongr; exact hBound t ht _ (hr a b ha).le
      _ = Real.exp (-b) * C * ((r a b)^2 * Real.exp (-r a b)) := by rw [hCoeff]; ring
      _ ≤ _ := by unfold A; gcongr
  have hLo : Tendsto (fun a => r a b₀) (𝓝[>] 0) atTop := by
    have hS : Tendsto (fun a : ℝ => Real.sinh (ω*a)) (𝓝[>] 0) (𝓝[>] 0) := by
      have hCont : ContinuousAt (fun a : ℝ => Real.sinh (ω*a)) 0 := by fun_prop
      refine tendsto_inf.2 ⟨?_,tendsto_principal.2 ?_⟩
      · simpa using hCont.tendsto.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
      · filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)] with a ha
        exact Real.sinh_pos_iff.mpr (mul_pos hω ha)
    simpa only [r,div_eq_mul_inv,Function.comp_apply] using
      (tendsto_inv_nhdsGT_zero.comp hS).const_mul_atTop (mul_pos hω (Real.exp_pos b₀))
  constructor
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hDecay : Tendsto (fun r : ℝ => A * (r^2 * Real.exp (-r))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul A
    obtain ⟨R,hR⟩ := eventually_atTop.1 ((tendsto_order.1 hDecay).2 ε hε)
    filter_upwards [hLo.eventually_ge_atTop R, (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)] with a ha hapos
    intro p hp
    have hpos : 0 < a := hapos
    have hMono : r a b₀ ≤ r a p.2 := by
      unfold r
      gcongr
      exact hp.2.1
    rw [dist_comm, dist_zero_right]
    exact (hDensity hp.1 hpos hp.2.1).trans_lt (hR _ (ha.trans hMono))
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hInv : Tendsto (fun a : ℝ => Real.exp b₁ / a) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul (Real.exp b₁))
    have hDecay : Tendsto (fun a : ℝ => A * (Real.exp b₁/a)^2) atTop (𝓝 0) := by
      simpa using (hInv.pow 2).const_mul A
    filter_upwards [(tendsto_order.1 hDecay).2 ε hε, eventually_gt_atTop (0 : ℝ)] with a ha hapos
    intro p hp
    have hR : r a p.2 ≤ Real.exp b₁/a := by
      calc
        _ ≤ ω * Real.exp b₁ / (ω*a) := by
          unfold r
          gcongr
          · exact hp.2.2
          · exact Real.self_le_sinh_iff.mpr (mul_nonneg hω.le hapos.le)
        _ = _ := by rw [mul_div_mul_left _ _ hω.ne']
    rw [dist_comm, dist_zero_right]
    refine (hDensity hp.1 hapos hp.2.1).trans_lt ((mul_le_mul_of_nonneg_left ?_ hA).trans_lt ha)
    exact (mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (hr a p.2 hapos).le))).trans (pow_le_pow_left₀ (hr a p.2 hapos).le hR _)

set_option maxHeartbeats 1500000 in
private theorem oscillatorDensity_rectangle_adjoint {ω t lam a₀ a₁ b₀ b₁ : ℝ}
    (hω : 0 < ω) (ht : 0 < t) (ha₀ : 0 < a₀) (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψ₀ : ψ b₀ = 0) (hψ₁ : ψ b₁ = 0)
    (hψ'₀ : deriv ψ b₀ = 0) (hψ'₁ : deriv ψ b₁ = 0) :
    (∫ p, oscillatorDensityTimeDerivative ω (t,p) * Real.exp (-lam*p.1) * ψ p.2
      ∂oscillatorRectangle a₀ a₁ b₀ b₁) =
      (∫ p, standardOscillatorDensity t ω p * Real.exp (-lam*p.1) *
        (deriv (deriv ψ) p.2 / 2 - oscillatorLaplacePotential ω lam p.2 * ψ p.2)
          ∂oscillatorRectangle a₀ a₁ b₀ b₁) -
      ∫ b in b₀..b₁, Real.exp (2*b) * ψ b *
        (Real.exp (-lam*a₁) * standardOscillatorDensity t ω (a₁,b) -
          Real.exp (-lam*a₀) * standardOscillatorDensity t ω (a₀,b)) := by
  let Q := oscillatorRectangle a₀ a₁ b₀ b₁
  let K := Icc a₀ a₁ ×ˢ Icc b₀ b₁
  let d (p : ℝ × ℝ) := standardOscillatorDensity t ω p
  let da (p : ℝ × ℝ) := oscillatorDensityAreaDerivative ω (t,p)
  let db (p : ℝ × ℝ) := oscillatorDensityEndpointDerivative ω (t,p)
  let dbb (p : ℝ × ℝ) := oscillatorDensityEndpointSecondDerivative ω (t,p)
  let w (a : ℝ) := Real.exp (-lam*a)
  let c (b : ℝ) := Real.exp (2*b) * ψ b
  have hMap : MapsTo (fun p : ℝ × ℝ => (t,p)) K oscillatorPositiveDomain :=
    fun _ hp => ⟨ht,ha₀.trans_le hp.1.1,mem_univ _⟩
  have hComp : Continuous (fun p : ℝ × ℝ => (t,p)) := continuous_const.prodMk continuous_id
  obtain ⟨hD,_,hDa,hDb,hDbb⟩ := oscillatorDensity_continuousOn hω
  have hD : ContinuousOn d K := hD.comp hComp.continuousOn hMap
  have hDa : ContinuousOn da K := hDa.comp hComp.continuousOn hMap
  have hDb : ContinuousOn db K := hDb.comp hComp.continuousOn hMap
  have hDbb : ContinuousOn dbb K := hDbb.comp hComp.continuousOn hMap
  have hψ' : ContDiff ℝ 1 (deriv ψ) := hψ.deriv'
  have hψ'' := hψ'.continuous_deriv_one
  have hw : Continuous w := by unfold w; fun_prop
  have hc : Continuous c := by have h := hψ.continuous; unfold c; fun_prop
  have hw₁ := (hw.comp (continuous_fst (X := ℝ) (Y := ℝ))).continuousOn (s := K)
  have hψ₂ := (hψ.continuous.comp (continuous_snd (X := ℝ) (Y := ℝ))).continuousOn (s := K)
  have hψ''₂ := (hψ''.comp (continuous_snd (X := ℝ) (Y := ℝ))).continuousOn (s := K)
  have hc₂ := (hc.comp (continuous_snd (X := ℝ) (Y := ℝ))).continuousOn (s := K)
  have hI (F : ℝ × ℝ → ℝ) (hF : ContinuousOn F K) : Integrable F Q := oscillatorRectangle_integrable hF
  have hEndInt : Integrable (fun p => w p.1 * (ψ p.2 * dbb p)) Q := hI _ (hw₁.mul (hψ₂.mul hDbb))
  have hEndInt' : Integrable (fun p => w p.1 * (deriv (deriv ψ) p.2 * d p)) Q :=
    hI _ (hw₁.mul (hψ''₂.mul hD))
  have hEnd : (∫ p, w p.1 * (ψ p.2 * dbb p) ∂Q) =
      ∫ p, w p.1 * (deriv (deriv ψ) p.2 * d p) ∂Q := by
    rw [integral_oscillatorRectangle ha hb hEndInt, integral_oscillatorRectangle ha hb hEndInt']
    simp_rw [intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro a ha'
    rw [uIcc_of_le ha] at ha'
    have haPos := ha₀.trans_le ha'.1
    have hSlice : MapsTo (fun b : ℝ => (a,b)) (Icc b₀ b₁) K := fun _ h => ⟨ha',h⟩
    have hSliceC : Continuous (fun b : ℝ => (a,b)) := continuous_const.prodMk continuous_id
    have hDb' := hDb.comp hSliceC.continuousOn hSlice
    have hDbb' := hDbb.comp hSliceC.continuousOn hSlice
    have hLocal := integral_mul_secondDerivative (f := fun b => d (a,b))
      (f' := fun b => db (a,b)) (f'' := fun b => dbb (a,b)) hb hψ hψ₀ hψ₁ hψ'₀ hψ'₁
      (fun b _ => (standardOscillatorDensity_differentiableAt hω ht haPos b hartmanWatson_heatEquation).2.2.1.hasDerivAt)
      (fun b _ => (standardOscillatorDensity_differentiableAt hω ht haPos b hartmanWatson_heatEquation).2.2.2.hasDerivAt)
      hDb' hDbb'
    exact congrArg (w a * ·) hLocal
  have hAreaInt : Integrable (fun p => c p.2 * (w p.1 * da p)) Q := hI _ (hc₂.mul (hw₁.mul hDa))
  have hAreaInt' : Integrable (fun p => c p.2 * (w p.1 * d p)) Q := hI _ (hc₂.mul (hw₁.mul hD))
  have hArea : (∫ p, c p.2 * (w p.1 * da p) ∂Q) =
      (∫ b in b₀..b₁, c b * (w a₁ * d (a₁,b) - w a₀ * d (a₀,b))) +
        lam * (∫ p, c p.2 * (w p.1 * d p) ∂Q) := by
    rw [integral_oscillatorRectangle_symm ha hb hAreaInt, integral_oscillatorRectangle_symm ha hb hAreaInt']
    have hFirst : ContinuousOn (fun b => c b * (w a₁ * d (a₁,b) - w a₀ * d (a₀,b))) (Icc b₀ b₁) :=
      hc.continuousOn.mul (((hD.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hp => ⟨right_mem_Icc.mpr ha,hp⟩)).const_mul _).sub
        ((hD.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun _ hp => ⟨left_mem_Icc.mpr ha,hp⟩)).const_mul _))
    have hSecond : IntervalIntegrable (fun b => lam * (∫ a in a₀..a₁, c b * (w a * d (a,b))))
        volume b₀ b₁ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
      have hInt := hAreaInt'.integral_prod_right
      simpa only [intervalIntegral.integral_of_le ha, IntegrableOn] using hInt.const_mul lam
    calc
      _ = ∫ b in b₀..b₁, c b * (w a₁ * d (a₁,b) - w a₀ * d (a₀,b)) +
          lam * (∫ a in a₀..a₁, c b * (w a * d (a,b))) := by
        apply intervalIntegral.integral_congr
        intro b hb'
        rw [uIcc_of_le hb] at hb'
        change (∫ a in a₀..a₁, c b * (w a * da (a,b))) =
          c b * (w a₁*d (a₁,b) - w a₀*d (a₀,b)) + lam * (∫ a in a₀..a₁, c b * (w a * d (a,b)))
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        have hSlice : MapsTo (fun a : ℝ => (a,b)) (Icc a₀ a₁) K := fun _ h => ⟨h,hb'⟩
        have hSliceC : Continuous (fun a : ℝ => (a,b)) := continuous_id.prodMk continuous_const
        have hDA := hDa.comp hSliceC.continuousOn hSlice
        have hLocal := integral_exp_mul_areaDerivative (f := fun a => d (a,b)) (f' := fun a => da (a,b)) (lam := lam) ha
          (fun a ha' => (standardOscillatorDensity_differentiableAt hω ht (ha₀.trans_le ha'.1) b
            hartmanWatson_heatEquation).2.1.hasDerivAt) hDA
        rw [show (∫ a in a₀..a₁, w a * da (a,b)) = _ from hLocal]
        ring
      _ = _ := by rw [intervalIntegral.integral_add (hFirst.intervalIntegrable_of_Icc hb) hSecond,
        intervalIntegral.integral_const_mul]
  have hKilling : Continuous (fun b : ℝ => (ω^2/2)*Real.exp (4*b)) := by fun_prop
  have hKilling₂ := (hKilling.comp (continuous_snd (X := ℝ) (Y := ℝ))).continuousOn (s := K)
  have hKillInt : Integrable (fun p => w p.1 * ψ p.2 * ((ω^2/2)*Real.exp (4*p.2)) * d p) Q :=
    hI _ (((hw₁.mul hψ₂).mul hKilling₂).mul hD)
  calc
    _ = ∫ p, w p.1 * (ψ p.2 * dbb p)/2 - c p.2 * (w p.1 * da p) -
        w p.1 * ψ p.2 * ((ω^2/2)*Real.exp (4*p.2))*d p ∂Q := by
      apply integral_congr_ae
      filter_upwards [ae_oscillatorRectangle (a₀ := a₀) (a₁ := a₁) (b₀ := b₀) (b₁ := b₁)] with p hp
      rw [oscillatorDensityTimeDerivative, standardOscillatorDensity_forward hω (ha₀.trans_le hp.1.1)
        ht p.2 hartmanWatson_heatEquation]
      change (dbb p/2 - Real.exp (2*p.2) * da p - (ω^2/2)*Real.exp (4*p.2)*d p) * w p.1 * ψ p.2 = _
      unfold c
      ring
    _ = _ := by
      have hSplit₁ := integral_sub ((hEndInt.div_const 2).sub hAreaInt) hKillInt
      have hSplit₂ := integral_sub (hEndInt.div_const 2) hAreaInt
      simp only [Pi.sub_apply] at hSplit₁ hSplit₂
      rw [hSplit₁,hSplit₂,integral_div,hEnd,hArea]
      rw [← integral_div, ← integral_const_mul lam]
      have hLinear : (∫ p, w p.1 * (deriv (deriv ψ) p.2 * d p)/2 ∂Q) -
          (∫ p, lam * (c p.2 * (w p.1 * d p)) ∂Q) -
          (∫ p, w p.1 * ψ p.2 * ((ω^2/2)*Real.exp (4*p.2))*d p ∂Q) =
          ∫ p, d p * w p.1 * (deriv (deriv ψ) p.2/2 - oscillatorLaplacePotential ω lam p.2 * ψ p.2) ∂Q := by
        have hSplit₁ := integral_sub ((hEndInt'.div_const 2).sub (hAreaInt'.const_mul lam)) hKillInt
        have hSplit₂ := integral_sub (hEndInt'.div_const 2) (hAreaInt'.const_mul lam)
        simp only [Pi.sub_apply] at hSplit₁ hSplit₂
        rw [← hSplit₂,← hSplit₁]
        apply integral_congr_ae
        exact ae_of_all _ fun p => by unfold c oscillatorLaplacePotential; ring
      linarith [hLinear]

set_option maxHeartbeats 1500000 in
private theorem oscillatorDensity_rectangle_evolution {ω t₀ t₁ lam a₀ a₁ b₀ b₁ : ℝ}
    (hω : 0 < ω) (ht₀ : 0 < t₀) (ht : t₀ ≤ t₁) (ha₀ : 0 < a₀) (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψ₀ : ψ b₀ = 0) (hψ₁ : ψ b₁ = 0)
    (hψ'₀ : deriv ψ b₀ = 0) (hψ'₁ : deriv ψ b₁ = 0) :
    (∫ p, standardOscillatorDensity t₁ ω p * Real.exp (-lam*p.1) * ψ p.2 ∂oscillatorRectangle a₀ a₁ b₀ b₁) -
      (∫ p, standardOscillatorDensity t₀ ω p * Real.exp (-lam*p.1) * ψ p.2 ∂oscillatorRectangle a₀ a₁ b₀ b₁) =
      ∫ t in t₀..t₁,
        (∫ p, standardOscillatorDensity t ω p * Real.exp (-lam*p.1) *
          (deriv (deriv ψ) p.2 / 2 - oscillatorLaplacePotential ω lam p.2 * ψ p.2)
            ∂oscillatorRectangle a₀ a₁ b₀ b₁) -
        ∫ b in b₀..b₁, Real.exp (2*b) * ψ b *
          (Real.exp (-lam*a₁) * standardOscillatorDensity t ω (a₁,b) -
            Real.exp (-lam*a₀) * standardOscillatorDensity t ω (a₀,b)) := by
  let Q := oscillatorRectangle a₀ a₁ b₀ b₁
  let K := Icc a₀ a₁ ×ˢ Icc b₀ b₁
  let φ (p : ℝ × ℝ) := Real.exp (-lam*p.1) * ψ p.2
  have : SFinite Q := by unfold Q oscillatorRectangle; infer_instance
  let F (t : ℝ) (p : ℝ × ℝ) := standardOscillatorDensity t ω p * Real.exp (-lam*p.1) * ψ p.2
  let Dt (t : ℝ) (p : ℝ × ℝ) := oscillatorDensityTimeDerivative ω (t,p) * Real.exp (-lam*p.1) * ψ p.2
  have hψC := hψ.continuous
  have hφ : Continuous φ := by unfold φ; fun_prop
  obtain ⟨hD,hDt,_,_,_⟩ := oscillatorDensity_continuousOn hω
  have hPos t (ht : 0 < t) : MapsTo (fun p : ℝ × ℝ => (t,p)) K oscillatorPositiveDomain :=
    fun _ hp => ⟨ht,ha₀.trans_le hp.1.1,mem_univ _⟩
  have hIntF t (ht : 0 < t) : Integrable (F t) Q := oscillatorRectangle_integrable
    (show ContinuousOn (F t) K by
      have h := hD.comp (continuous_const.prodMk continuous_id).continuousOn (hPos t ht)
      have h' : F t = (fun p => standardOscillatorDensity t ω p * φ p) := by funext p; unfold F φ; ring
      rw [h']
      exact h.mul hφ.continuousOn)
  have hCross : ContinuousOn (Function.uncurry Dt) (Icc t₀ t₁ ×ˢ K) := by
    have hc : Icc t₀ t₁ ×ˢ K ⊆ oscillatorPositiveDomain := fun p hp =>
      ⟨ht₀.trans_le hp.1.1,ha₀.trans_le hp.2.1.1,mem_univ _⟩
    have hEq : Function.uncurry Dt = oscillatorDensityTimeDerivative ω * (φ ∘ Prod.snd) := by
      funext p
      change oscillatorDensityTimeDerivative ω p * Real.exp (-lam*p.2.1) * ψ p.2.2 = _
      unfold φ
      simp only [Pi.mul_apply,Function.comp_apply,mul_assoc]
    rw [hEq]
    exact (hDt.mono hc).mul (hφ.comp continuous_snd).continuousOn
  have hCrossInt : Integrable (Function.uncurry Dt) ((volume.restrict (uIoc t₀ t₁)).prod Q) := by
    have hh := hCross.integrableOn_compact (μ := (volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume))
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    change Integrable (Function.uncurry Dt) ((volume.restrict (uIoc t₀ t₁)).prod
      ((volume.restrict (Ioc a₀ a₁)).prod (volume.restrict (Ioc b₀ b₁))))
    rw [Measure.prod_restrict, Measure.prod_restrict, uIoc_of_le ht]
    exact hh.mono_set (Set.prod_mono Ioc_subset_Icc_self
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
  have hFTC (p : ℝ × ℝ) (hp : p ∈ K) : (∫ t in t₀..t₁, Dt t p) = F t₁ p - F t₀ p := by
    have hMap : MapsTo (fun t : ℝ => (t,p)) (Icc t₀ t₁) (Icc t₀ t₁ ×ˢ K) := fun _ h => ⟨h,hp⟩
    have hMapC : Continuous (fun t : ℝ => (t,p)) := continuous_id.prodMk continuous_const
    have hVal : ContinuousOn (fun t => Dt t p) (Icc t₀ t₁) := by
      simpa only [Function.uncurry_apply_pair,Function.comp_def] using hCross.comp hMapC.continuousOn hMap
    have hDeriv (t : ℝ) (h : t ∈ uIcc t₀ t₁) : HasDerivAt (fun s => F s p) (Dt t p) t := by
      rw [uIcc_of_le ht] at h
      have hd := (standardOscillatorDensity_differentiableAt hω (ht₀.trans_le h.1)
        (ha₀.trans_le hp.1.1) p.2 hartmanWatson_heatEquation).1.hasDerivAt
      exact (hd.mul_const (Real.exp (-lam*p.1))).mul_const (ψ p.2)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv (hVal.intervalIntegrable_of_Icc ht)
  change (∫ p, F t₁ p ∂Q) - (∫ p, F t₀ p ∂Q) = _
  rw [← integral_sub (hIntF t₁ (ht₀.trans_le ht)) (hIntF t₀ ht₀)]
  calc
    _ = ∫ p, (∫ t in t₀..t₁, Dt t p) ∂Q := integral_congr_ae
      (ae_oscillatorRectangle.mono fun p hp => (hFTC p hp).symm)
    _ = ∫ t in t₀..t₁, ∫ p, Dt t p ∂Q := (intervalIntegral_integral_swap hCrossInt).symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t h
      rw [uIcc_of_le ht] at h
      exact oscillatorDensity_rectangle_adjoint hω (ht₀.trans_le h.1) ha₀ ha hb hψ hψ₀ hψ₁ hψ'₀ hψ'₁

private abbrev oscillatorAreaExhaustion : Filter (ℝ × ℝ) := (𝓝[>] (0 : ℝ)) ×ˢ (atTop : Filter ℝ)

private theorem tendsto_oscillatorRectangle_integral {b₀ b₁ : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : Integrable g (volume.prod (volume.restrict (Ioc b₀ b₁))))
    (hZero : ∀ p : ℝ × ℝ, p.1 ≤ 0 → g p = 0) :
    Tendsto (fun q : ℝ × ℝ => ∫ p, g p ∂oscillatorRectangle q.1 q.2 b₀ b₁)
      oscillatorAreaExhaustion (𝓝 (∫ p, g p ∂volume.prod (volume.restrict (Ioc b₀ b₁)))) := by
  let μ : Measure (ℝ × ℝ) := volume.prod (volume.restrict (Ioc b₀ b₁))
  let S : ℝ × ℝ → Set (ℝ × ℝ) := fun q => Prod.fst ⁻¹' Ioc q.1 q.2
  have hS (q : ℝ × ℝ) : MeasurableSet (S q) := measurable_fst measurableSet_Ioc
  have hEq (q : ℝ × ℝ) : oscillatorRectangle q.1 q.2 b₀ b₁ = μ.restrict (S q) := by
    have hP : S q = Ioc q.1 q.2 ×ˢ (univ : Set ℝ) := by ext p; simp [S]
    rw [hP]
    unfold μ oscillatorRectangle
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hLo : Tendsto (fun q : ℝ × ℝ => q.1) oscillatorAreaExhaustion (𝓝 (0 : ℝ)) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hHi : Tendsto (fun q : ℝ × ℝ => q.2) oscillatorAreaExhaustion atTop := tendsto_snd
  simp_rw [hEq, ← integral_indicator (hS _)]
  apply tendsto_integral_filter_of_dominated_convergence (fun p => ‖g p‖)
  · exact Eventually.of_forall fun q => hg.aestronglyMeasurable.indicator (hS q)
  · exact Eventually.of_forall fun q => ae_of_all _ fun _ => norm_indicator_le_norm_self _ _
  · exact hg.norm
  · exact ae_of_all _ fun p => by
      by_cases hp : 0 < p.1
      · apply tendsto_const_nhds.congr'
        filter_upwards [(tendsto_order.1 hLo).2 _ hp,hHi.eventually_ge_atTop p.1] with q hq₁ hq₂
        exact (indicator_of_mem (show p ∈ S q from ⟨hq₁,hq₂⟩) _).symm
      · have hp₀ := hZero p (le_of_not_gt hp)
        have he : (fun q => (S q).indicator g p) = fun _ => 0 := by
          funext q
          simp [hp₀]
        rw [he,hp₀]
        exact tendsto_const_nhds

private theorem oscillatorDensity_rectangle_test_bound {a₀ a₁ b₀ b₁ t ω lam B : ℝ}
    (ht : 0 < t) (hω : 0 < ω) (hLam : 0 ≤ lam) (hB : 0 ≤ B) {g : ℝ → ℝ}
    (hg : Measurable g) (hgB : ∀ b ∈ Icc b₀ b₁, ‖g b‖ ≤ B) :
    ‖∫ p, standardOscillatorDensity t ω p * Real.exp (-lam*p.1) * g p.2 ∂oscillatorRectangle a₀ a₁ b₀ b₁‖ ≤ B := by
  let Q := oscillatorRectangle a₀ a₁ b₀ b₁
  let d := standardOscillatorDensity t ω
  let F (p : ℝ × ℝ) := d p * Real.exp (-lam*p.1) * g p.2
  have hQ : Q ≤ volume.prod volume := Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have hD := integrable_standardOscillatorDensity ht hω
  have hDom := (hD.const_mul B).mono_measure hQ
  have hMeas : Measurable F := by
    have hd : Measurable d := (measurable_standardOscillatorDensity ω).comp (measurable_const.prodMk measurable_id)
    unfold F
    fun_prop
  have hPoint : ∀ᵐ p ∂Q, ‖F p‖ ≤ B * d p := by
    filter_upwards [ae_oscillatorRectangle] with p hp
    have hg' := hgB p.2 hp.2
    by_cases ha : 0 < p.1
    · have hE : Real.exp (-lam*p.1) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hLam) ha.le)
      have hd : 0 ≤ d p := standardOscillatorDensity_nonneg ht hω p
      unfold F
      rw [norm_mul,norm_mul, Real.norm_of_nonneg hd, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm B]
      exact mul_le_mul (mul_le_of_le_one_right hd hE) hg' (norm_nonneg _) hd
    · simp [F,d,standardOscillatorDensity,ha]
  have hInt := hDom.mono' hMeas.aestronglyMeasurable hPoint
  have hMass : (∫ p, d p ∂volume.prod volume) ≤ 1 := by
    have he := integral_standardOscillatorDensityMeasure ht hω (fun _ => 1)
    simp only [integral_const, smul_eq_mul,mul_one] at he
    rw [← he]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (standardOscillatorDensityMeasure_mass_le ht hω)).trans_eq
      ENNReal.toReal_one
  calc
    _ ≤ ∫ p, ‖F p‖ ∂Q := norm_integral_le_integral_norm _
    _ ≤ ∫ p, B*d p ∂Q := integral_mono_ae hInt.norm hDom hPoint
    _ ≤ ∫ p, B*d p ∂volume.prod volume := integral_mono_measure hQ
      (ae_of_all _ fun p => mul_nonneg hB (standardOscillatorDensity_nonneg ht hω p)) (hD.const_mul B)
    _ ≤ B := by rw [integral_const_mul]; exact mul_le_of_le_one_right hB hMass

private theorem tendsto_oscillatorDensity_rectangle_test {t ω lam b₀ b₁ B : ℝ}
    (ht : 0 < t) (hω : 0 < ω) (hLam : 0 ≤ lam) {g : ℝ → ℝ} (hg : Measurable g)
    (hB : ∀ b, ‖g b‖ ≤ B) (hZero : ∀ b ∉ Ioc b₀ b₁, g b = 0) :
    Tendsto (fun q : ℝ × ℝ => ∫ p, standardOscillatorDensity t ω p * Real.exp (-lam*p.1) * g p.2
      ∂oscillatorRectangle q.1 q.2 b₀ b₁) oscillatorAreaExhaustion
        (𝓝 (∫ b, g b ∂standardOscillatorLaplaceMeasure t ω lam)) := by
  let F (p : ℝ × ℝ) := standardOscillatorDensity t ω p * Real.exp (-lam*p.1) * g p.2
  have hIntG : Integrable g (gaussianReal 0 t.toNNReal) :=
    Integrable.of_bound hg.aestronglyMeasurable B (ae_of_all _ hB)
  have hF : Integrable F (volume.prod volume) :=
    integrable_standardOscillatorLaplace_density_mul ht hω hLam hg hIntG
  have hZeroF (p : ℝ × ℝ) (hp : p.1 ≤ 0) : F p = 0 := by
    simp [F,standardOscillatorDensity,not_lt_of_ge hp]
  let μ := (volume : Measure ℝ).prod (volume.restrict (Ioc b₀ b₁))
  have hμ : μ ≤ volume.prod volume := Measure.prod_mono le_rfl Measure.restrict_le_self
  have hEq : (∫ p, F p ∂μ) = ∫ b, g b ∂standardOscillatorLaplaceMeasure t ω lam := by
    have hS : MeasurableSet (Prod.snd ⁻¹' Ioc b₀ b₁ : Set (ℝ × ℝ)) := measurable_snd measurableSet_Ioc
    have hP : (Prod.snd ⁻¹' Ioc b₀ b₁ : Set (ℝ × ℝ)) = (univ : Set ℝ) ×ˢ Ioc b₀ b₁ := by ext p; simp
    have hR : μ = (volume.prod volume).restrict (Prod.snd ⁻¹' Ioc b₀ b₁) := by
      rw [hP]
      unfold μ
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hR, ← integral_indicator hS, integral_standardOscillatorLaplaceMeasure ht hω hg]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      by_cases hp : p.2 ∈ Ioc b₀ b₁
      · exact indicator_of_mem (show p ∈ Prod.snd ⁻¹' Ioc b₀ b₁ from hp) _
      · rw [indicator_of_notMem (show p ∉ Prod.snd ⁻¹' Ioc b₀ b₁ from hp)]
        exact (show F p = 0 by simp [F, hZero p.2 hp]).symm
  rw [← hEq]
  exact tendsto_oscillatorRectangle_integral (hF.mono_measure hμ) hZeroF

private theorem tendsto_oscillatorDensity_rectangle_time_integral {t₀ t₁ ω lam b₀ b₁ B : ℝ}
    (ht₀ : 0 < t₀) (ht : t₀ ≤ t₁) (hω : 0 < ω) (hLam : 0 ≤ lam) {g : ℝ → ℝ} (hg : Measurable g)
    (hB : ∀ b, ‖g b‖ ≤ B) (hZero : ∀ b ∉ Ioc b₀ b₁, g b = 0) :
    Tendsto (fun q : ℝ × ℝ => ∫ t in t₀..t₁,
      ∫ p, standardOscillatorDensity t ω p * Real.exp (-lam*p.1) * g p.2
        ∂oscillatorRectangle q.1 q.2 b₀ b₁) oscillatorAreaExhaustion
      (𝓝 (∫ t in t₀..t₁, ∫ b, g b ∂standardOscillatorLaplaceMeasure t ω lam)) := by
  simp only [intervalIntegral.integral_of_le ht]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => B)
  · apply Eventually.of_forall
    intro q
    let Q := oscillatorRectangle q.1 q.2 b₀ b₁
    have : SFinite Q := by unfold Q oscillatorRectangle; infer_instance
    have hD := measurable_standardOscillatorDensity ω
    have hMeas : Measurable (fun p : ℝ × ℝ × ℝ =>
        standardOscillatorDensity p.1 ω p.2 * Real.exp (-lam*p.2.1) * g p.2.2) := by fun_prop
    exact (hMeas.stronglyMeasurable.integral_prod_right' (ν := Q)).aestronglyMeasurable
  · exact Eventually.of_forall fun q => ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
      oscillatorDensity_rectangle_test_bound (ht₀.trans ht.1) hω hLam ((norm_nonneg _).trans (hB 0))
        hg (fun b _ => hB b)
  · exact integrable_const _
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
      tendsto_oscillatorDensity_rectangle_test (ht₀.trans ht.1) hω hLam hg hB hZero

private theorem tendsto_oscillator_area_boundary_integral {ω lam t₀ t₁ b₀ b₁ : ℝ} {l : Filter ℝ}
    (hLam : 0 ≤ lam) (ht : t₀ ≤ t₁) (hb : b₀ ≤ b₁) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc b₀ b₁))
    (hl : ∀ᶠ a in l, 0 < a)
    (hLim : TendstoUniformlyOn (fun a (p : ℝ × ℝ) => standardOscillatorDensity p.1 ω (a,p.2))
      (fun _ => 0) l (Icc t₀ t₁ ×ˢ Icc b₀ b₁)) :
    Tendsto (fun a => ∫ t in t₀..t₁, ∫ b in b₀..b₁, g b * (Real.exp (-lam*a) *
      standardOscillatorDensity t ω (a,b))) l (𝓝 0) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hg.norm
  let C := max 0 B
  let R := C * |b₁-b₀| * |t₁-t₀|
  have hR : 0 ≤ R := by unfold R C; positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε/(1+R)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [hl, Metric.tendstoUniformlyOn_iff.mp hLim δ hδ] with a ha hClose
  rw [dist_zero_right]
  have hE : Real.exp (-lam*a) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hLam) ha.le)
  have hNorm (t : ℝ) (ht' : t ∈ uIoc t₀ t₁) :
      ‖∫ b in b₀..b₁, g b * (Real.exp (-lam*a) * standardOscillatorDensity t ω (a,b))‖ ≤
        (C*δ) * |b₁-b₀| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro b hb'
    rw [uIoc_of_le ht] at ht'
    rw [uIoc_of_le hb] at hb'
    have hSmall := hClose (t,b) ⟨Ioc_subset_Icc_self ht',Ioc_subset_Icc_self hb'⟩
    rw [dist_comm, dist_zero_right] at hSmall
    rw [norm_mul,norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul ((hB (mem_image_of_mem _ (Ioc_subset_Icc_self hb'))).trans (le_max_right _ _))
      ((mul_le_of_le_one_left (norm_nonneg _) hE).trans hSmall.le) (by positivity) (le_max_left _ _)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hNorm).trans_lt ?_
  have hStrict : R * δ < ε := by unfold δ; rw [← mul_div_assoc]; exact
    (div_lt_iff₀ (by positivity : 0 < 1+R)).mpr (by linarith [mul_pos hε zero_lt_one])
  convert hStrict using 1
  unfold R
  ring

private theorem oscillatorBoundary_intervalIntegrable {ω lam a t₀ t₁ b₀ b₁ : ℝ}
    (hω : 0 < ω) (ha : 0 < a) (ht₀ : 0 < t₀) (ht : t₀ ≤ t₁) (hb : b₀ ≤ b₁)
    {g : ℝ → ℝ} (hg : Continuous g) : IntervalIntegrable
      (fun t => ∫ b in b₀..b₁, g b * (Real.exp (-lam*a) * standardOscillatorDensity t ω (a,b))) volume t₀ t₁ := by
  have hMap : MapsTo (fun p : ℝ × ℝ => (p.1,a,p.2)) (Icc t₀ t₁ ×ˢ Icc b₀ b₁) oscillatorPositiveDomain :=
    fun _ hp => ⟨ht₀.trans_le hp.1.1,ha,mem_univ _⟩
  have hC : Continuous (fun p : ℝ × ℝ => (p.1,a,p.2)) := continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  have hD := (oscillatorDensity_continuousOn hω).1.comp hC.continuousOn hMap
  have hFun : ContinuousOn (fun p : ℝ × ℝ => g p.2 * (Real.exp (-lam*a) * standardOscillatorDensity p.1 ω (a,p.2)))
      (Icc t₀ t₁ ×ˢ Icc b₀ b₁) := (hg.comp continuous_snd).continuousOn.mul (hD.const_mul _)
  have hInt : Integrable (fun p : ℝ × ℝ => g p.2 * (Real.exp (-lam*a) * standardOscillatorDensity p.1 ω (a,p.2)))
      ((volume.restrict (Ioc t₀ t₁)).prod (volume.restrict (Ioc b₀ b₁))) := by
    rw [Measure.prod_restrict]
    exact (hFun.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  simpa only [intervalIntegral.integral_of_le hb, IntegrableOn] using hInt.integral_prod_left

set_option maxHeartbeats 1500000 in
/-- Compactly supported endpoint tests satisfy the integrated heat equation after
Laplace transformation in the area. -/
theorem standardOscillatorLaplaceMeasure_weak_evolution {ω lam t₀ t₁ b₀ b₁ : ℝ} (hω : 0 < ω)
    (hLam : 0 ≤ lam) (ht₀ : 0 < t₀) (ht : t₀ ≤ t₁) (hb : b₀ ≤ b₁)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hSupp : tsupport ψ ⊆ Ioo b₀ b₁) :
    (∫ b, ψ b ∂standardOscillatorLaplaceMeasure t₁ ω lam) -
      (∫ b, ψ b ∂standardOscillatorLaplaceMeasure t₀ ω lam) =
      ∫ t in t₀..t₁, ∫ b, (deriv (deriv ψ) b / 2 - oscillatorLaplacePotential ω lam b * ψ b)
          ∂standardOscillatorLaplaceMeasure t ω lam := by
  let g : ℝ → ℝ := fun b => deriv (deriv ψ) b / 2 - oscillatorLaplacePotential ω lam b * ψ b
  let c : ℝ → ℝ := fun b => Real.exp (2*b) * ψ b
  let test (f : ℝ → ℝ) (q : ℝ × ℝ) (t : ℝ) :=
    ∫ p, standardOscillatorDensity t ω p * Real.exp (-lam*p.1) * f p.2 ∂oscillatorRectangle q.1 q.2 b₀ b₁
  let edge (a t : ℝ) := ∫ b in b₀..b₁, c b * (Real.exp (-lam*a) * standardOscillatorDensity t ω (a,b))
  have hOff (b : ℝ) (h : b ∉ Ioo b₀ b₁) : b ∉ tsupport ψ := fun h' => h (hSupp h')
  have hZeroψ (b : ℝ) (h : b ∉ Ioc b₀ b₁) : ψ b = 0 :=
    image_eq_zero_of_notMem_tsupport (hOff b (fun hb' => h (Ioo_subset_Ioc_self hb')))
  have hZeroG (b : ℝ) (h : b ∉ Ioc b₀ b₁) : g b = 0 := by
    have h' := hOff b (fun hb' => h (Ioo_subset_Ioc_self hb'))
    simp [g, hZeroψ b h, deriv_of_notMem_tsupport (fun h => h' (tsupport_deriv_subset h))]
  have hψ₀ : ψ b₀ = 0 := image_eq_zero_of_notMem_tsupport (hOff b₀ fun h => (lt_irrefl _ h.1))
  have hψ₁ : ψ b₁ = 0 := image_eq_zero_of_notMem_tsupport (hOff b₁ fun h => (lt_irrefl _ h.2))
  have hψ'₀ : deriv ψ b₀ = 0 := deriv_of_notMem_tsupport (hOff b₀ fun h => (lt_irrefl _ h.1))
  have hψ'₁ : deriv ψ b₁ = 0 := deriv_of_notMem_tsupport (hOff b₁ fun h => (lt_irrefl _ h.2))
  have hψC := hψ.continuous
  have hgC : Continuous g := by
    have hψ' : ContDiff ℝ 1 (deriv ψ) := hψ.deriv'
    have hV : Continuous (oscillatorLaplacePotential ω lam) := by unfold oscillatorLaplacePotential; fun_prop
    exact (hψ'.continuous_deriv_one.div_const 2).sub (hV.mul hψC)
  have hcC : Continuous c := by unfold c; fun_prop
  have hBound (f : ℝ → ℝ) (hC : Continuous f) (hZero : ∀ b ∉ Ioc b₀ b₁, f b = 0) :
      ∃ B : ℝ, ∀ b, ‖f b‖ ≤ B := by
    obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image (K := Icc b₀ b₁) hC.continuousOn.norm
    refine ⟨max 0 B, fun b => ?_⟩
    by_cases hb' : b ∈ Ioc b₀ b₁
    · exact (hB (mem_image_of_mem _ (Ioc_subset_Icc_self hb'))).trans (le_max_right _ _)
    · rw [hZero b hb',norm_zero]; exact le_max_left _ _
  obtain ⟨Bψ,hBψ⟩ := hBound ψ hψC hZeroψ
  obtain ⟨Bg,hBg⟩ := hBound g hgC hZeroG
  have hL := (tendsto_oscillatorDensity_rectangle_test (ht₀.trans_le ht) hω hLam hψC.measurable hBψ hZeroψ).sub
    (tendsto_oscillatorDensity_rectangle_test ht₀ hω hLam hψC.measurable hBψ hZeroψ)
  have hR := tendsto_oscillatorDensity_rectangle_time_integral ht₀ ht hω hLam hgC.measurable hBg hZeroG
  obtain ⟨hLo,hHi⟩ := oscillatorDensity_area_boundaries hω ht₀ ht b₀ b₁
  have hLoInt := tendsto_oscillator_area_boundary_integral hLam ht hb hcC.continuousOn
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0) hLo
  have hHiInt := tendsto_oscillator_area_boundary_integral hLam ht hb hcC.continuousOn
    (eventually_gt_atTop (0 : ℝ)) hHi
  have hFst : Tendsto (fun q : ℝ × ℝ => q.1) oscillatorAreaExhaustion (𝓝[>] 0) := tendsto_fst
  have hSnd : Tendsto (fun q : ℝ × ℝ => q.2) oscillatorAreaExhaustion atTop := tendsto_snd
  have hDiff := (hHiInt.comp hSnd).sub (hLoInt.comp hFst)
  have hR' := hR.sub hDiff
  have hRel : (fun q => test ψ q t₁ - test ψ q t₀) =ᶠ[oscillatorAreaExhaustion]
      (fun q => (∫ t in t₀..t₁, test g q t) - ((∫ t in t₀..t₁, edge q.2 t) - ∫ t in t₀..t₁, edge q.1 t)) := by
    have hlo : ∀ᶠ q : ℝ × ℝ in oscillatorAreaExhaustion, 0 < q.1 := hFst self_mem_nhdsWithin
    have hlo' : ∀ᶠ q : ℝ × ℝ in oscillatorAreaExhaustion, q.1 < 1 :=
      (hFst.mono_right nhdsWithin_le_nhds) (Iio_mem_nhds zero_lt_one)
    filter_upwards [hlo,hlo',hSnd.eventually_ge_atTop (1 : ℝ)] with q hq hq' hq''
    have hEq := oscillatorDensity_rectangle_evolution (lam := lam) hω ht₀ ht hq (hq'.le.trans hq'') hb
      hψ hψ₀ hψ₁ hψ'₀ hψ'₁
    have hBulk : IntervalIntegrable (test g q) volume t₀ t₁ := by
      let Q := oscillatorRectangle q.1 q.2 b₀ b₁
      have : SFinite Q := by unfold Q oscillatorRectangle; infer_instance
      have hD := measurable_standardOscillatorDensity ω
      have hG := hgC.measurable
      have hMeas : Measurable (fun p : ℝ × ℝ × ℝ =>
          standardOscillatorDensity p.1 ω p.2 * Real.exp (-lam*p.2.1) * g p.2.2) := by fun_prop
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
      exact Integrable.of_bound (hMeas.stronglyMeasurable.integral_prod_right' (ν := Q)).aestronglyMeasurable Bg
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t htt => oscillatorDensity_rectangle_test_bound
          (ht₀.trans htt.1) hω hLam ((norm_nonneg _).trans (hBg 0)) hG (fun b _ => hBg b))
    have hEdge₁ := oscillatorBoundary_intervalIntegrable (lam := lam) hω (zero_lt_one.trans_le hq'') ht₀ ht hb hcC
    have hEdge₀ := oscillatorBoundary_intervalIntegrable (lam := lam) hω hq ht₀ ht hb hcC
    rw [← intervalIntegral.integral_sub hEdge₁ hEdge₀, ← intervalIntegral.integral_sub hBulk (hEdge₁.sub hEdge₀)]
    refine hEq.trans (intervalIntegral.integral_congr fun t htt => ?_)
    rw [uIcc_of_le ht] at htt
    have hBoundInt (a : ℝ) (ha : 0 < a) : IntervalIntegrable
        (fun b => c b * (Real.exp (-lam*a) * standardOscillatorDensity t ω (a,b))) volume b₀ b₁ := by
      have hMap : MapsTo (fun b : ℝ => (t,a,b)) (Icc b₀ b₁) oscillatorPositiveDomain :=
        fun _ _ => ⟨ht₀.trans_le htt.1,ha,mem_univ _⟩
      have hC : Continuous (fun b : ℝ => (t,a,b)) := continuous_const.prodMk (continuous_const.prodMk continuous_id)
      have hFun : ContinuousOn
          (fun b => c b * (Real.exp (-lam*a) * standardOscillatorDensity t ω (a,b))) (Icc b₀ b₁) :=
        hcC.continuousOn.mul (((oscillatorDensity_continuousOn hω).1.comp hC.continuousOn hMap).const_mul _)
      exact hFun.intervalIntegrable_of_Icc hb
    change _ - (∫ b in b₀..b₁, c b * (Real.exp (-lam*q.2) * standardOscillatorDensity t ω (q.2,b) -
      Real.exp (-lam*q.1) * standardOscillatorDensity t ω (q.1,b))) = _
    simp_rw [mul_sub, intervalIntegral.integral_sub (hBoundInt _ (zero_lt_one.trans_le hq'')) (hBoundInt _ hq)]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun p => by dsimp only [g]; ring
  exact tendsto_nhds_unique_of_eventuallyEq hL (by simpa only [Function.comp_apply,sub_zero] using hR') hRel

end KPZJT.Geometry
