module

public import KPZJT.Proofs.SpectralDictionaryGamma

public section

open Filter Set
open scoped Topology BigOperators

namespace KPZJT

theorem dictionaryExp_eq_cpow (eps : ℝ) (z : ℂ) :
    dictionaryExp eps z = (dictionaryQ eps : ℂ)^(-z/2) := by
  rw [dictionaryQ_cpow, dictionaryExp]
  congr 1
  ring

private theorem dictionaryQ_pos (eps : ℝ) : 0 < dictionaryQ eps := Real.exp_pos _

private theorem dictionaryQ_ne_zero (eps : ℝ) : (dictionaryQ eps : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (dictionaryQ_pos eps).ne'

theorem dictionaryFiniteSafe_avoidsBarnesGammaPoles {d : ℕ} {eps : ℝ}
    (u v r s : ℝ) (lam w : Fin (d+1) → ℂ)
    (h : dictionaryFiniteSafe eps u v r s lam w) :
    avoidsBarnesGammaPoles ((u : ℂ), (v : ℂ), lam) w := by
  let q := dictionaryQ eps
  let R := dictionaryRoots eps u v r s
  let z := fun i => dictionaryExp eps (w i)
  let t := fun i => dictionaryExp eps (lam i)
  have hq := dictionaryQ_ne_zero eps
  have hqR := (dictionaryQ_pos eps).ne'
  have hrootC : (R.C : ℂ) = (q : ℂ)^(u : ℂ) :=
    Complex.ofReal_cpow (dictionaryQ_pos eps).le u
  have hrootA : (R.A : ℂ) = (q : ℂ)^(v : ℂ) :=
    Complex.ofReal_cpow (dictionaryQ_pos eps).le v
  have hcol {a : ℂ} (ha : (q : ℂ)^a ∉ qCollision q) : a ∉ nonpositiveIntegers := by
    rintro ⟨n, rfl⟩
    apply ha
    simp [q, qCollision, hqR, Complex.cpow_neg, Complex.cpow_natCast]
  have hcL : (R.C : ℂ) / t 0 ∈ ({(R.C : ℂ) / t 0, (R.D : ℂ) / t 0} : Set ℂ) := by simp
  have hcR : (R.A : ℂ) * t (Fin.last d) ∈
      ({(R.A : ℂ) * t (Fin.last d), (R.B : ℂ) * t (Fin.last d)} : Set ℂ) := by simp
  rcases h with ⟨hL, hR, hT⟩
  specialize hL _ hcL
  specialize hR _ hcR
  change _ * z 0 ∉ qCollision q ∧ _ / z 0 ∉ qCollision q at hL
  change _ * z (Fin.last d) ∉ qCollision q ∧ _ / z (Fin.last d) ∉ qCollision q at hR
  dsimp only [z, t] at hL hR
  rw [hrootC] at hL
  rw [hrootA] at hR
  dsimp only [q] at hL hR
  simp only [dictionaryExp_eq_cpow, ← Complex.cpow_add _ _ hq,
    ← Complex.cpow_sub _ _ hq] at hL hR
  refine ⟨fun a => ?_, fun a => ?_, fun i a b => ?_⟩
  · cases a
    · apply hcol
      convert hL.1 using 3
      simp [barnesSign]
      ring
    · apply hcol
      convert hL.2 using 3
      simp [barnesSign]
      ring
  · cases a
    · apply hcol
      convert hR.2 using 3
      simp [barnesSign]
      ring
    · apply hcol
      convert hR.1 using 3
      simp [barnesSign]
      ring
  · have ht := hT i (!a) (!b)
    change t i.castSucc / t i.succ * dictionaryExp eps
      (barnesSign (!a) * w i.castSucc + barnesSign (!b) * w i.succ) ∉ qCollision q at ht
    dsimp only [t] at ht
    simp only [dictionaryExp_eq_cpow, ← Complex.cpow_add _ _ hq, ← Complex.cpow_sub _ _ hq] at ht
    apply hcol
    convert ht using 3
    cases a <;> cases b <;> simp [barnesTransitionArg, barnesSign, barnesDelta] <;> ring

theorem dictionaryDelta_sum {d : ℕ} (p : BarnesParams (d+1)) :
    (∑ i : Fin d, barnesDelta p i) = p.2.2 0 - p.2.2 (Fin.last d) := by
  simp only [barnesDelta, Finset.sum_sub_distrib]
  have h := congrArg id (Eq.trans (Fin.sum_univ_castSucc p.2.2).symm
    (Fin.sum_univ_succ p.2.2))
  change (∑ i : Fin d, p.2.2 i.castSucc) + p.2.2 (Fin.last d) =
    p.2.2 0 + ∑ i : Fin d, p.2.2 i.succ at h
  linear_combination h

theorem cpow_sum_eq_prod {ι : Type*} (s : Finset ι) (b : ℂ) (hb : b ≠ 0)
    (f : ι → ℂ) : b ^ (∑ i ∈ s, f i) = ∏ i ∈ s, b^(f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hjs ih =>
    rw [Finset.sum_insert hjs, Finset.prod_insert hjs, Complex.cpow_add _ _ hb, ih]

theorem qPochhammer_prod_cpow_eq {ι : Type*} {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (s : Finset ι) (a : ι → ℂ) :
    (∏ i ∈ s, qPochhammer q ((q : ℂ)^(a i))) =
      (qPochhammer q q)^s.card * ((1-q : ℝ) : ℂ)^(∑ i ∈ s, (1-a i)) *
        ∏ i ∈ s, (complexQGamma q (a i))⁻¹ := by
  simp_rw [qPochhammer_cpow_eq q hq hq', Finset.prod_mul_distrib,
    Finset.prod_const, ← cpow_sum_eq_prod _ _ (Complex.ofReal_ne_zero.mpr (sub_pos.mpr hq').ne')]

theorem qPochhammer_prod_cpow_div {ι κ : Type*} {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (s : Finset ι) (t : Finset κ) (hcard : s.card = t.card) (a : ι → ℂ) (b : κ → ℂ) :
    (∏ i ∈ s, qPochhammer q ((q : ℂ)^(a i))) /
      (∏ i ∈ t, qPochhammer q ((q : ℂ)^(b i))) =
      ((1-q : ℝ) : ℂ)^(∑ i ∈ t, b i - ∑ i ∈ s, a i) *
        (∏ i ∈ s, (complexQGamma q (a i))⁻¹) * (∏ i ∈ t, complexQGamma q (b i)) := by
  have hP : qPochhammer q q ≠ 0 := by
    apply qPochhammer_ne_zero_small hq.le hq'
    rwa [Complex.norm_real, Real.norm_of_nonneg hq.le]
  have hB : ((1-q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hq').ne'
  have hsum : (∑ i ∈ s, (1-a i)) - (∑ i ∈ t, (1-b i)) =
      ∑ i ∈ t, b i - ∑ i ∈ s, a i := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    ring
  rw [qPochhammer_prod_cpow_eq hq hq', qPochhammer_prod_cpow_eq hq hq', hcard,
    ← hsum, Complex.cpow_sub _ _ hB]
  have hc := mul_inv_cancel₀ (pow_ne_zero t.card hP)
  simp only [div_eq_mul_inv, mul_inv, ← Finset.prod_inv_distrib, inv_inv]
  linear_combination
    (((1-q : ℝ) : ℂ)^(∑ i ∈ s, (1-a i)) * (((1-q : ℝ) : ℂ)^(∑ i ∈ t, (1-b i)))⁻¹ *
      (∏ i ∈ s, (complexQGamma q (a i))⁻¹) * (∏ i ∈ t, complexQGamma q (b i))) * hc

theorem dictionaryHeightCenter_prod {d : ℕ} (eps : ℝ) (lam : Fin (d+1) → ℂ)
    (m : Fin (d+1) → ℕ) :
    (∏ i, 4 ^ m i * Complex.exp ((eps : ℂ) * lam i / 2 * m i)) =
      (4 : ℂ)^(∑ i, m i) * Complex.exp ((eps : ℂ) / 2 * ∑ i, lam i * m i) := by
  rw [Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum,
    ← Complex.exp_sum, Finset.mul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  ring

set_option maxHeartbeats 800000 in
theorem tendstoUniformlyOn_dictionaryHeightProduct {d : ℕ} (lam : Fin (d+1) → ℂ)
    (tau : Fin (d+1) → ℝ) (m : ℝ → Fin (d+1) → ℕ)
    (hm : ∀ i, Tendsto (fun eps : ℝ => eps^2 * (m eps i : ℝ)) (𝓝[>] 0) (𝓝 (4*tau i)))
    {K : Set (Fin (d+1) → ℂ)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun eps w =>
      (∏ i, awEigenvalue (dictionaryExp eps (lam i)) (dictionaryExp eps (w i)) ^ m eps i) /
        (4^(∑ i, m eps i) * Complex.exp ((eps : ℂ)/2 * ∑ i, lam i * m eps i)))
      (fun w => Complex.exp ((∑ i, (tau i : ℂ)*(lam i^2 + w i^2))/4)) (𝓝[>] 0) K := by
  have hi (i : Fin (d+1)) := tendstoUniformlyOn_dictionaryEigenvalue (lam i) (tau i)
    (fun eps => m eps i) (hm i) (hK.image (continuous_apply i))
  have hi' (i : Fin (d+1)) :
      TendstoUniformlyOn (fun eps w =>
        awEigenvalue (dictionaryExp eps (lam i)) (dictionaryExp eps (w i)) ^ m eps i /
          (4^m eps i * Complex.exp ((eps : ℂ) * lam i / 2 * m eps i)))
        (fun w => Complex.exp ((tau i : ℂ)*(lam i^2 + w i^2)/4)) (𝓝[>] 0) K :=
    ((hi i).comp (fun w : Fin (d+1) → ℂ => w i)).mono fun w hw => ⟨w, hw, rfl⟩
  have hp := tendstoUniformlyOn_finset_prod hK Finset.univ (fun i _ => hi' i)
    (fun i _ => (show Continuous (fun w : Fin (d+1) → ℂ =>
      Complex.exp ((tau i : ℂ)*(lam i^2 + w i^2)/4)) by fun_prop).continuousOn)
  refine (hp.congr (.of_forall fun eps w _ => ?_)).congr_right (fun w _ => ?_)
  · simp only [Finset.prod_div_distrib, dictionaryHeightCenter_prod]
  · simp only [← Complex.exp_sum, Finset.sum_div]

theorem analyticAt_finset_product {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) {f : ι → E → ℂ} {z : E} (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z) :
    AnalyticAt ℂ (fun z => ∏ i ∈ s, f i z) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact analyticAt_const
  | insert i s hi ih =>
    have ha := hf i (Finset.mem_insert_self _ _)
    have hs := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simpa only [Finset.prod_insert hi, Pi.mul_def] using ha.mul hs

theorem dictionaryHeightProduct_analyticOnNhd {d : ℕ} (eps : ℝ) (lam : Fin (d+1) → ℂ)
    (m : Fin (d+1) → ℕ) :
    AnalyticOnNhd ℂ (fun w =>
      (∏ i, awEigenvalue (dictionaryExp eps (lam i)) (dictionaryExp eps (w i)) ^ m i) /
        (4^(∑ i, m i) * Complex.exp ((eps : ℂ)/2 * ∑ i, lam i * m i)))
      (univ : Set (Fin (d+1) → ℂ)) := by
  intro w _
  apply AnalyticAt.div_const
  apply analyticAt_finset_product
  intro i _
  apply AnalyticAt.pow
  unfold awEigenvalue
  have hproj : AnalyticAt ℂ (fun w : Fin (d+1) → ℂ => w i) w :=
    (ContinuousLinearMap.proj (R := ℂ) i : (Fin (d+1) → ℂ) →L[ℂ] ℂ).analyticAt w
  have hExp : AnalyticAt ℂ (fun w : Fin (d+1) → ℂ => dictionaryExp eps (w i)) w := by
    unfold dictionaryExp
    exact analyticAt_cexp.comp ((analyticAt_const.mul hproj).div_const)
  exact (analyticAt_const.add (analyticAt_const.mul hExp)).mul
    (analyticAt_const.add (analyticAt_const.div hExp (Complex.exp_ne_zero _)))

end KPZJT
