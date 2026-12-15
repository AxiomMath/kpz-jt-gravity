module

public import KPZJT.Proofs.SpectralDictionaryHeight
import Mathlib.Analysis.Calculus.DSlope

public section

open Filter Set
open scoped Topology

namespace KPZJT

theorem tendsto_dictionaryQ_nhdsLT :
    Tendsto dictionaryQ (𝓝[>] (0 : ℝ)) (𝓝[<] (1 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hc : Continuous dictionaryQ := by unfold dictionaryQ; fun_prop
    have ht := hc.continuousAt (x := 0) |>.tendsto
    simpa [dictionaryQ] using ht.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with eps he
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he)

theorem dictionaryQ_cpow (eps : ℝ) (z : ℂ) :
    (dictionaryQ eps : ℂ)^z = Complex.exp (-(eps : ℂ) * z) := by
  rw [dictionaryQ, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, Complex.ofReal_neg]

private noncomputable def expSlope (z : ℂ) : ℂ := dslope Complex.exp 0 z

private theorem expSlope_analyticAt (z : ℂ) : AnalyticAt ℂ expSlope z :=
  analyticAt_cexp.dslope 0

private theorem expSlope_zero : expSlope 0 = 1 := by
  rw [expSlope, dslope_same, (Complex.hasDerivAt_exp 0).deriv, Complex.exp_zero]

private theorem mul_expSlope (z : ℂ) : z * expSlope z = Complex.exp z - 1 := by
  simpa only [sub_zero, smul_eq_mul, Complex.exp_zero, expSlope] using
    sub_smul_dslope Complex.exp 0 z

private noncomputable def scaledExpSlope (eps : ℝ) (z : ℂ) : ℂ :=
  expSlope (-(eps : ℂ) * z) / expSlope (-(eps : ℂ))

private theorem scaledExpSlope_analyticAt (eps : ℝ) (z : ℂ) :
    AnalyticAt ℂ (scaledExpSlope eps) z :=
  ((expSlope_analyticAt _).comp ((analyticAt_const).mul analyticAt_id)).div_const

private theorem qBracket_eq_mul_scaledExpSlope {eps : ℝ} (he : 0 < eps) (z : ℂ) :
    qBracket (dictionaryQ eps) z = z * scaledExpSlope eps z := by
  have hne : (-(eps : ℂ)) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr he.ne')
  have hmul : ((1 - dictionaryQ eps : ℝ) : ℂ) =
      (eps : ℂ) * expSlope (-(eps : ℂ)) := by
    have hs := mul_expSlope (-(eps : ℂ))
    push_cast [dictionaryQ] at hs ⊢
    linear_combination hs
  have hnum : 1 - Complex.exp (-(eps : ℂ) * z) =
      (eps : ℂ) * z * expSlope (-(eps : ℂ) * z) := by
    linear_combination mul_expSlope (-(eps : ℂ) * z)
  rw [qBracket, dictionaryQ_cpow, hnum, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    hmul, scaledExpSlope]
  have he' : (eps : ℂ) ≠ 0 := neg_ne_zero.mp hne
  have hden : expSlope (-(eps : ℂ)) ≠ 0 := by
    intro hz
    rw [hz, mul_zero, Complex.ofReal_eq_zero] at hmul
    exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he))).ne' hmul
  field_simp [he', hden]

private theorem scaledExpSlope_tendstoUniformlyOn {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn scaledExpSlope (fun _ => 1) (𝓝[>] (0 : ℝ)) K := by
  have hc : Continuous expSlope := continuous_iff_continuousAt.mpr
    fun z => (expSlope_analyticAt z).continuousAt
  refine (TendstoUniformlyOnFilter.mono_left
    (TendstoUniformlyOn.tendstoUniformlyOnFilter
      (tendstoUniformlyOn_constant_of_joint_continuousAt hK (x₀ := (0 : ℝ))
        (f := scaledExpSlope) ?_ ?_)) nhdsWithin_le_nhds).tendstoUniformlyOn
  · intro z _
    have hnum : Continuous (fun v : ℝ × ℂ => expSlope (-(v.1 : ℂ) * v.2)) := by
      exact hc.comp (by fun_prop)
    have hden : Continuous (fun v : ℝ × ℂ => expSlope (-(v.1 : ℂ))) := by
      exact hc.comp (by fun_prop)
    exact hnum.continuousAt.div hden.continuousAt (by simp [expSlope_zero])
  · intro z _
    simp [scaledExpSlope, expSlope_zero]

private theorem eventually_nonzero_of_tendstoUniformlyOn_one {I X : Type*} {l : Filter I}
    {K : Set X} {F : I → X → ℂ}
    (hF : TendstoUniformlyOn F (fun _ => 1) l K) : ∀ᶠ i in l, ∀ x ∈ K, F i x ≠ 0 := by
  rw [Metric.tendstoUniformlyOn_iff] at hF
  filter_upwards [hF 1 zero_lt_one] with i hi x hx hz
  simpa [hz, dist_eq_norm] using hi x hx

theorem tendstoUniformlyOn_inv_one {I X : Type*} {l : Filter I}
    {K : Set X} {F : I → X → ℂ}
    (hF : TendstoUniformlyOn F (fun _ => 1) l K) :
    TendstoUniformlyOn (fun i x => (F i x)⁻¹) (fun _ => 1) l K := by
  rw [Metric.tendstoUniformlyOn_iff] at hF ⊢
  intro ε hε
  filter_upwards [hF (min (1/2) (ε/2)) (by positivity)] with i hi x hx
  have hd : ‖(1 : ℂ)-F i x‖ < min (1/2) (ε/2) := by
    simpa only [dist_eq_norm] using hi x hx
  have hf : 1/2 < ‖F i x‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (F i x)
    rw [norm_one] at h
    linarith [hd.trans_le (min_le_left _ _)]
  have hf' : F i x ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1/2).trans hf)
  rw [dist_comm, dist_eq_norm, show (F i x)⁻¹ - 1 = (1-F i x)/(F i x) by field_simp,
    norm_div, div_lt_iff₀ (by positivity)]
  exact (hd.trans_le (min_le_right _ _)).trans_le <| by
    simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hf.le hε.le

private theorem complexQGamma_analyticAt_of_pos {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ (complexQGamma q) z := by
  have hb : ((1-q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hq').ne'
  have hqn : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hc (c : ℂ) (hc : c ≠ 0) : AnalyticAt ℂ (fun w : ℂ => c ^ w) z := by
    simp_rw [Complex.cpow_def_of_ne_zero hc]
    exact analyticAt_cexp.comp (analyticAt_const.mul analyticAt_id)
  have hc' : AnalyticAt ℂ (fun w : ℂ => ((1-q : ℝ) : ℂ)^(1-w)) z := by
    simp_rw [Complex.cpow_def_of_ne_zero hb]
    exact analyticAt_cexp.comp (analyticAt_const.mul (analyticAt_const.sub analyticAt_id))
  have han : AnalyticAt ℂ (qPochhammer q) ((q : ℂ)^z) :=
    (spectralPairing q hq hq').1 _ (mem_univ _)
  have hne : qPochhammer q ((q : ℂ)^z) ≠ 0 := by
    apply qPochhammer_ne_zero_small hq.le hq'
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hq]
    exact Real.rpow_lt_one hq.le hq' hz
  change AnalyticAt ℂ (fun w => complexQGamma q w) z
  simp_rw [qGamma_def, QGammaProducts.qPochhammerInf_real]
  exact (hc'.mul analyticAt_const).div (han.comp (hc _ hqn)) hne

private theorem Gamma_analyticOnNhd_re_pos :
    AnalyticOnNhd ℂ Complex.Gamma {z | 0 < z.re} := by
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lt continuous_const Complex.continuous_re)
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply Complex.differentiableAt_Gamma
  intro n hn
  have h := congrArg Complex.re hn
  simp only [Complex.neg_re, Complex.natCast_re] at h
  exact (not_lt_of_ge (h.trans_le (neg_nonpos.mpr (Nat.cast_nonneg n)))) hz

private noncomputable def gammaComparison : ℕ → ℝ → ℂ → ℂ
  | 0, eps, z => complexQGamma (dictionaryQ eps) z / Complex.Gamma z
  | n+1, eps, z => gammaComparison n eps (z+1) / scaledExpSlope eps z

private theorem gammaComparison_eq_ratio (n : ℕ) {eps : ℝ} (he : 0 < eps) (z : ℂ)
    (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    gammaComparison n eps z = complexQGamma (dictionaryQ eps) z / Complex.Gamma z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    have hpos : 0 < dictionaryQ eps := Real.exp_pos _
    have hlt : dictionaryQ eps < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he)
    have hz0 : z ≠ 0 := by simpa using hz 0
    have hs : ∀ m : ℕ, z+1 ≠ -(m : ℂ) := by
      intro m hm
      apply hz (m+1)
      push_cast
      linear_combination hm
    rw [gammaComparison, ih (z+1) hs, qGamma_eq_shift_div hpos hlt z,
      Complex.Gamma_add_one z hz0, qBracket_eq_mul_scaledExpSlope he z]
    simp only [div_eq_mul_inv, mul_inv]
    ring

private theorem gammaComparison_tendstoUniformlyOn (n : ℕ) {K : Set ℂ} (hK : IsCompact K)
    (hpos : ∀ z ∈ K, 0 < (z+(n : ℂ)).re) :
    TendstoUniformlyOn (gammaComparison n) (fun _ => 1) (𝓝[>] (0 : ℝ)) K := by
  induction n generalizing K with
  | zero =>
    have hpos' : ∀ z ∈ K, 0 < z.re := by simpa using hpos
    have hΓ := tendstoUniformlyOn_qGamma hK hpos'
    have hq : TendstoUniformlyOn
        (fun eps z => complexQGamma (dictionaryQ eps) z) Complex.Gamma (𝓝[>] (0 : ℝ)) K := by
      rw [Metric.tendstoUniformlyOn_iff] at hΓ ⊢
      exact fun ε hε => tendsto_dictionaryQ_nhdsLT.eventually (hΓ ε hε)
    have hcont : ContinuousOn Complex.Gamma K := fun z hz =>
      (Gamma_analyticOnNhd_re_pos z (hpos' z hz)).continuousAt.continuousWithinAt
    have hcontInv : ContinuousOn (fun z => (Complex.Gamma z)⁻¹) K :=
      hcont.inv₀ fun z hz => Complex.Gamma_ne_zero_of_re_pos (hpos' z hz)
    have hi : TendstoUniformlyOn (fun (_ : ℝ) z => (Complex.Gamma z)⁻¹)
        (fun z => (Complex.Gamma z)⁻¹) (𝓝[>] (0 : ℝ)) K :=
      Metric.tendstoUniformlyOn_iff.mpr fun _ hε => .of_forall fun _ _ _ => by simpa
    have hp := tendstoUniformlyOn_mul_of_bdd hq hi (hK.exists_bound_of_continuousOn hcont)
      (hK.exists_bound_of_continuousOn hcontInv)
    exact (hp.congr (.of_forall fun _ _ _ => (div_eq_mul_inv _ _).symm)).congr_right
      (fun z hz => mul_inv_cancel₀ (Complex.Gamma_ne_zero_of_re_pos (hpos' z hz)))
  | succ n ih =>
    let φ : ℂ → ℂ := fun z => z+1
    have hφ : Continuous φ := by dsimp [φ]; fun_prop
    have hshift := ih (hK.image hφ) (by
      rintro _ ⟨z, hz, rfl⟩
      have heq : φ z + (n : ℂ) = z + ((n+1 : ℕ) : ℂ) := by dsimp [φ]; push_cast; ring
      rw [heq]
      exact hpos z hz)
    have h1 : TendstoUniformlyOn (fun eps z => gammaComparison n eps (φ z)) (fun _ => 1)
        (𝓝[>] (0 : ℝ)) K := (hshift.comp φ).mono fun z hz => ⟨z, hz, rfl⟩
    have hp := tendstoUniformlyOn_mul_of_bdd h1
      (tendstoUniformlyOn_inv_one (scaledExpSlope_tendstoUniformlyOn hK))
      ⟨1, fun _ _ => norm_one.le⟩ ⟨1, fun _ _ => norm_one.le⟩
    simpa only [gammaComparison, φ, div_eq_mul_inv, mul_one] using hp

private theorem gammaComparison_analyticOnNhd (n : ℕ) {K : Set ℂ} (hK : IsCompact K)
    (hpos : ∀ z ∈ K, 0 < (z+(n : ℂ)).re) :
    ∀ᶠ eps in 𝓝[>] (0 : ℝ), AnalyticOnNhd ℂ (gammaComparison n eps) K := by
  induction n generalizing K with
  | zero =>
    have hpos' : ∀ z ∈ K, 0 < z.re := by simpa using hpos
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with eps he z hz
    have hq : 0 < dictionaryQ eps := Real.exp_pos _
    have hq' : dictionaryQ eps < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he)
    exact (complexQGamma_analyticAt_of_pos hq hq' (hpos' z hz)).div
      (Gamma_analyticOnNhd_re_pos z (hpos' z hz))
      (Complex.Gamma_ne_zero_of_re_pos (hpos' z hz))
  | succ n ih =>
    let φ : ℂ → ℂ := fun z => z+1
    have hφ : Continuous φ := by dsimp [φ]; fun_prop
    have hshift := ih (hK.image hφ) (by
      rintro _ ⟨z, hz, rfl⟩
      have heq : φ z + (n : ℂ) = z + ((n+1 : ℕ) : ℂ) := by dsimp [φ]; push_cast; ring
      rw [heq]
      exact hpos z hz)
    filter_upwards [hshift,
      eventually_nonzero_of_tendstoUniformlyOn_one (scaledExpSlope_tendstoUniformlyOn hK)]
      with eps hA hne z hz
    have hφA : AnalyticAt ℂ φ z := analyticAt_id.add analyticAt_const
    exact ((hA _ ⟨z, hz, rfl⟩).comp hφA).div (scaledExpSlope_analyticAt eps z) (hne z hz)

theorem exists_analytic_qGamma_comparison {K : Set ℂ} (hK : IsCompact K) :
    ∃ F : ℝ → ℂ → ℂ,
      (∀ᶠ eps in 𝓝[>] (0 : ℝ), AnalyticOnNhd ℂ (F eps) K ∧ ∀ z ∈ K, F eps z ≠ 0) ∧
      TendstoUniformlyOn F (fun _ => 1) (𝓝[>] 0) K ∧
      ∀ eps : ℝ, 0 < eps → ∀ z : ℂ, z ∉ nonpositiveIntegers →
        F eps z = complexQGamma (dictionaryQ eps) z / Complex.Gamma z := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hpos (z) (hz : z ∈ K) : 0 < (z+(n : ℂ)).re := by
    rw [Complex.add_re, Complex.natCast_re]
    have hbound : ‖z‖ ≤ M := hM z hz
    linarith only [hbound, hn, Complex.abs_re_le_norm z, neg_le_abs z.re]
  have hF := gammaComparison_tendstoUniformlyOn n hK hpos
  refine ⟨gammaComparison n, (gammaComparison_analyticOnNhd n hK hpos).and
    (eventually_nonzero_of_tendstoUniformlyOn_one hF), hF, ?_⟩
  intro eps he z hz
  exact gammaComparison_eq_ratio n he z fun m hm => hz ⟨m, hm.symm⟩

theorem reciprocalGamma_analyticOnNhd : AnalyticOnNhd ℂ reciprocalGamma univ :=
  Complex.differentiable_one_div_Gamma.differentiableOn.analyticOnNhd isOpen_univ

theorem qPochhammer_cpow_eq (q : ℝ) (hq : 0 < q) (hq' : q < 1) (z : ℂ) :
    qPochhammer q ((q : ℂ)^z) =
      qPochhammer q q * ((1-q : ℝ) : ℂ)^(1-z) * (complexQGamma q z)⁻¹ := by
  have hP : qPochhammer q q ≠ 0 := by
    apply qPochhammer_ne_zero_small hq.le hq'
    rwa [Complex.norm_real, Real.norm_of_nonneg hq.le]
  have hB : ((1-q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hq').ne'
  rw [qGamma_def, QGammaProducts.qPochhammerInf_real, QGammaProducts.qPochhammerInf_real,
    inv_div]
  apply Eq.symm
  have hbpow : ((1-q : ℝ) : ℂ)^(1-z) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hB)
  rw [mul_comm (qPochhammer q q), ← mul_div_assoc,
    mul_div_cancel_left₀ _ (mul_ne_zero hbpow hP)]

theorem qGamma_eq_zero_of_nonpositiveInteger {eps : ℝ} (he : 0 < eps)
    {z : ℂ} (hz : z ∈ nonpositiveIntegers) : complexQGamma (dictionaryQ eps) z = 0 := by
  obtain ⟨n, rfl⟩ := hz
  rw [qGamma_def, QGammaProducts.qPochhammerInf_real, QGammaProducts.qPochhammerInf_real]
  have hq : 0 < dictionaryQ eps := Real.exp_pos _
  have hq' : dictionaryQ eps < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he)
  have hcoll : ((dictionaryQ eps : ℂ) ^ (-(n : ℂ))) ∈ qCollision (dictionaryQ eps) := by
    simp [qCollision, hq.ne', Complex.cpow_neg, Complex.cpow_natCast]
  rw [(qPochhammer_product_and_zeros hq hq' _).2.mpr hcoll, div_zero]

theorem qGamma_inv_eq_reciprocalGamma_div {F : ℝ → ℂ → ℂ}
    (hF : ∀ eps : ℝ, 0 < eps → ∀ z : ℂ, z ∉ nonpositiveIntegers →
      F eps z = complexQGamma (dictionaryQ eps) z / Complex.Gamma z)
    {eps : ℝ} (he : 0 < eps) (z : ℂ) :
    (complexQGamma (dictionaryQ eps) z)⁻¹ = reciprocalGamma z / F eps z := by
  by_cases hz : z ∈ nonpositiveIntegers
  · rw [qGamma_eq_zero_of_nonpositiveInteger he hz, inv_zero, reciprocalGamma]
    obtain ⟨n, rfl⟩ := hz
    rw [Complex.Gamma_neg_nat_eq_zero, inv_zero, zero_div]
  · rw [hF eps he z hz, reciprocalGamma, div_div_eq_mul_div, inv_mul_cancel₀]
    · simp [one_div]
    · exact Complex.Gamma_ne_zero fun n hn => hz ⟨n, hn.symm⟩

theorem tendstoUniformlyOn_reciprocal_qGamma {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun eps z => (complexQGamma (dictionaryQ eps) z)⁻¹)
      reciprocalGamma (𝓝[>] (0 : ℝ)) K := by
  obtain ⟨F, _, hlim, hF⟩ := exists_analytic_qGamma_comparison hK
  have hid : TendstoUniformlyOn (fun (_ : ℝ) z => reciprocalGamma z) reciprocalGamma
      (𝓝[>] 0) K := Metric.tendstoUniformlyOn_iff.mpr fun _ hε =>
        .of_forall fun _ _ _ => by simpa
  have hcont : ContinuousOn reciprocalGamma K := fun z _ =>
    (reciprocalGamma_analyticOnNhd z (mem_univ _)).continuousAt.continuousWithinAt
  have hp := tendstoUniformlyOn_mul_of_bdd hid (tendstoUniformlyOn_inv_one hlim)
    (hK.exists_bound_of_continuousOn hcont) ⟨1, fun _ _ => norm_one.le⟩
  simp only [mul_one] at hp
  apply hp.congr
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with eps he z _
  exact (qGamma_inv_eq_reciprocalGamma_div hF he z).symm

theorem tendsto_dictionary_measure_ratio :
    Tendsto (fun eps : ℝ => (eps : ℂ) / (1 - (dictionaryQ eps : ℂ)))
      (𝓝[>] 0) (𝓝 1) := by
  have hc : ContinuousAt (fun eps : ℝ => expSlope (-(eps : ℂ))) 0 := by
    have h := (expSlope_analyticAt 0).continuousAt
    exact ContinuousAt.comp (g := expSlope) (f := fun eps : ℝ => -(eps : ℂ))
      (by simpa only [Complex.ofReal_zero, neg_zero] using h) (by fun_prop)
  have hlim : Tendsto (fun eps : ℝ => (expSlope (-(eps : ℂ)))⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have hi := hc.inv₀ (by simp [expSlope_zero])
    change ContinuousAt (fun eps : ℝ => (expSlope (-(eps : ℂ)))⁻¹) 0 at hi
    simpa [expSlope_zero] using hi.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with eps he
  have h := mul_expSlope (-(eps : ℂ))
  have h' : 1 - (dictionaryQ eps : ℂ) = (eps : ℂ) * expSlope (-(eps : ℂ)) := by
    unfold dictionaryQ
    rw [Complex.ofReal_exp, Complex.ofReal_neg]
    linear_combination h
  rw [h', div_mul_eq_div_div, div_self (Complex.ofReal_ne_zero.mpr he.ne'), one_div]

theorem tendstoUniformlyOn_dictionary_negative_ratio (y : ℂ) {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun eps z => negativeQPochhammer (dictionaryQ eps) y /
        negativeQPochhammer (dictionaryQ eps) z)
      (fun z => (2 : ℂ)^(z-y)) (𝓝[>] 0) K := by
  have h := tendstoUniformlyOn_negativeQPochhammer_ratio y hK
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  exact fun ε hε => tendsto_dictionaryQ_nhdsLT.eventually (h ε hε)

theorem eventually_negativeQPochhammer_ne_zero (K : Set ℂ) (hK : IsCompact K) :
    ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ z ∈ K, negativeQPochhammer (dictionaryQ eps) z ≠ 0 := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  have hcont : Continuous (fun z : ℂ => (2 : ℂ)^z) := by
    simp_rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
    fun_prop
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hKne hcont.norm.continuousOn
  have hδ : 0 < ‖(2 : ℂ)^z₀‖ :=
    norm_pos_iff.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num)))
  have h := tendstoUniformlyOn_dictionary_negative_ratio 0 hK
  rw [Metric.tendstoUniformlyOn_iff] at h
  filter_upwards [h ‖(2 : ℂ)^z₀‖ hδ] with eps he z hz hzero
  have hz' := he z hz
  rw [hzero, div_zero, sub_zero, dist_eq_norm, sub_zero] at hz'
  exact (not_lt_of_ge (hmin hz)) hz'

theorem eventually_analyticOnNhd_dictionary_negative_ratio (y : ℂ) {K : Set ℂ}
    (hK : IsCompact K) :
    ∀ᶠ eps in 𝓝[>] (0 : ℝ), AnalyticOnNhd ℂ
      (fun z => negativeQPochhammer (dictionaryQ eps) y /
        negativeQPochhammer (dictionaryQ eps) z) K := by
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    eventually_negativeQPochhammer_ne_zero K hK] with eps he hne z hz
  have hq : 0 < dictionaryQ eps := Real.exp_pos _
  have hq' : dictionaryQ eps < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he)
  refine analyticAt_const.div ?_ (hne z hz)
  change AnalyticAt ℂ (fun z => negativeQPochhammer (dictionaryQ eps) z) z
  simp only [negativeQPochhammer, QGammaProducts.qPochhammerInf_real, dictionaryQ_cpow]
  exact ((spectralPairing _ hq hq').1 _ (mem_univ _)).comp
    (analyticAt_cexp.comp (analyticAt_const.mul analyticAt_id)).neg

end KPZJT
