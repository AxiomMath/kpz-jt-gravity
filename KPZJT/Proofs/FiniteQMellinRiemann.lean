import KPZJT.Proofs.FiniteLogGrid
import KPZJT.Proofs.FiniteQProductLimit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Set Filter MeasureTheory
open scoped Topology

namespace KPZJT

noncomputable def qMellinMesh (q : ℝ) : ℝ := -Real.log q

private theorem qMellinMesh_pos {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) : 0 < qMellinMesh q :=
  neg_pos.mpr (Real.log_neg hq hq₁)

noncomputable def qMellinSampling (q : ℝ) (p : List ℝ) (r : ℕ) (s : ℂ) (y : ℝ) : ℂ :=
  let M := p.sum
  Complex.exp (s*(y:ℂ)) * (qDifferenceValue q p r (Real.exp y/M)/(M^r):ℝ)

noncomputable def qMellinGrid (q : ℝ) (p : List ℝ) (r : ℕ) (s : ℂ) : ℝ → ℂ :=
  Set.indicator (Iic (Real.log p.sum)) (fun y =>
    qMellinSampling q p r s (logGrid (qMellinMesh q) (Real.log p.sum) y))

private noncomputable def qMellinMajor (a b : ℝ) (r : ℕ) (y : ℝ) : ℝ :=
  Real.exp ((r:ℝ)+b+(b+1)^2) * if y ≤ 0 then Real.exp (a*y) else Real.exp (-y)

private theorem qMellinMajor_integrable {a b : ℝ} (ha : 0 < a) (r : ℕ) :
    Integrable (qMellinMajor a b r) := by
  have h₀ : IntegrableOn (fun y : ℝ => Real.exp (a*y)) (Iic 0) := integrableOn_exp_mul_Iic ha 0
  have h₁ : IntegrableOn (fun y : ℝ => Real.exp (-y)) (Ioi 0) := by
    simpa only [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
  unfold qMellinMajor
  apply Integrable.const_mul _ _
  convert (h₀.integrable_indicator measurableSet_Iic).add (h₁.integrable_indicator measurableSet_Ioi) using 1
  ext y
  by_cases hy : y ≤ 0
  · simp [hy, show ¬ 0 < y from not_lt.mpr hy]
  · simp [hy,lt_of_not_ge hy]

theorem qMellinGrid_measurable (q : ℝ) (p : List ℝ) (r : ℕ) (s : ℂ) :
    Measurable (qMellinGrid q p r s) := by
  apply Measurable.indicator _ measurableSet_Iic
  have hc : Continuous (qMellinSampling q p r s) := by
    have hp (l : List ℝ) : Continuous (walkRealProduct l) := by
      induction l with
      | nil => exact continuous_const
      | cons x l ih => exact (continuous_const.sub (continuous_const.mul continuous_id)).mul ih
    have hD : Continuous (qDifferenceValue q p r) := by
      unfold qDifferenceValue
      induction qDifferenceIter q p r with
      | nil => exact continuous_const
      | cons x l ih =>
        simp only [List.map_cons,List.sum_cons]
        exact (continuous_const.mul (hp x.2)).add ih
    exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp ((hD.comp (Real.continuous_exp.div_const _)).div_const _))
  exact hc.measurable.comp (logGrid_measurable ..)

private theorem norm_qMellinGrid_bound {q : ℝ} {p : List ℝ} (r : ℕ) {s : ℂ} {a b : ℝ}
    (hq : 0 < q) (hq₁ : q < 1) (hh : qMellinMesh q ≤ 1) (hqr : 1/2 ≤ q^r)
    (hM : 0 < p.sum) (hp : ∀ x ∈ p, 0 ≤ x ∧ x ≤ 1) (ha : 0 < a)
    (hs₀ : a ≤ s.re) (hs₁ : s.re ≤ b) (y : ℝ) :
    ‖qMellinGrid q p r s y‖ ≤ qMellinMajor a b r y := by
  by_cases hy : y ≤ Real.log p.sum
  · let H := logGrid (qMellinMesh q) (Real.log p.sum) y
    let x := Real.exp H / p.sum
    have hx : 0 ≤ x := by positivity
    have hx₁ : x ≤ 1 := by
      have hg : H ≤ Real.log p.sum := sub_le_self _ (by positivity [qMellinMesh_pos hq hq₁])
      exact (div_le_one hM).2 ((Real.exp_le_exp.mpr hg).trans_eq (Real.exp_log hM))
    have hyH := logGrid_between (qMellinMesh_pos hq hq₁) hy
    have hy' : H ≤ y+1 := hyH.2.le.trans (add_le_add_right hh y)
    have h₀ := (qDifferenceValue_estimate hq.le hq₁.le hp r hx hx₁).1
    have h₁ := qDifferenceValue_bound hq.le hq₁.le hp r hx hx₁
    have hV : qDifferenceValue q p r x / p.sum^r ≤ Real.exp r * Real.exp (-q^r*Real.exp H) := by
      apply (div_le_iff₀ (pow_pos hM r)).2
      convert h₁ using 1
      have he : -q^r*p.sum*x = -q^r*Real.exp H := by dsimp only [x]; field_simp
      rw [he]
      ring
    rw [qMellinGrid,Set.indicator_of_mem (show y ∈ Iic (Real.log p.sum) from hy), qMellinSampling]
    change ‖Complex.exp (s*(H:ℂ)) * ((qDifferenceValue q p r x / p.sum^r:ℝ):ℂ)‖ ≤ _
    rw [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      Complex.norm_of_nonneg (div_nonneg h₀ (pow_nonneg hM.le _))]
    refine (mul_le_mul_of_nonneg_left hV (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,← Real.exp_add,qMellinMajor]
    have hb : 0 ≤ b := ha.le.trans (hs₀.trans hs₁)
    have hhY := mul_le_mul_of_nonneg_left hy' (ha.le.trans hs₀)
    by_cases hy₀ : y ≤ 0
    · rw [ite_eq_left hy₀,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have haY := mul_le_mul_of_nonpos_right hs₀ hy₀
      nlinarith only [hhY,haY,hs₁,mul_nonneg (pow_nonneg hq.le r) (Real.exp_pos H).le,sq_nonneg (b+1)]
    · rw [ite_eq_right hy₀,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hy₁ : 0 ≤ y := (lt_of_not_ge hy₀).le
      have hye := Real.exp_le_exp.mpr hyH.1
      have he₂ := Real.quadratic_le_exp_of_nonneg hy₁
      have hqE : (1/2 : ℝ)*Real.exp y ≤ q^r*Real.exp H :=
        mul_le_mul hqr hye (Real.exp_pos _).le (pow_nonneg hq.le r)
      have hbY := mul_le_mul_of_nonneg_right hs₁ (by positivity : 0 ≤ y+1)
      have hSq : y^2/4 ≤ q^r*Real.exp H := by linarith only [he₂,hqE,hy₁]
      calc
        _ ≤ b*(y+1)+((r:ℝ)-y^2/4) := by linarith only [hhY.trans hbY,hSq]
        _ ≤ _ := by nlinarith only [sq_nonneg (y/2-(b+1))]
  · rw [qMellinGrid,Set.indicator_of_notMem (show y ∉ Iic (Real.log p.sum) from hy),norm_zero]
    unfold qMellinMajor
    split <;> positivity

private theorem qMellinGrid_integral_eq {q : ℝ} {p : List ℝ} (r : ℕ) (s : ℂ)
    (hq : 0 < q) (hq₁ : q < 1) (hM : 0 < p.sum) (hi : Integrable (qMellinGrid q p r s)) :
    ∫ y, qMellinGrid q p r s y = (qMellinMesh q : ℂ) *
      (positiveComplexPow p.sum s / (p.sum^r : ℝ)) *
      ∑' k : ℕ, (positiveComplexPow q s)^k * (qDifferenceValue q p r (q^k):ℂ) := by
  have heq (k : ℕ) :
      qMellinSampling q p r s (Real.log p.sum-qMellinMesh q*k) =
      (positiveComplexPow p.sum s / (p.sum^r : ℝ)) *
        ((positiveComplexPow q s)^k * (qDifferenceValue q p r (q^k):ℂ)) := by
    have he : Real.exp (Real.log p.sum-qMellinMesh q*k)/p.sum = q^k := by
      rw [qMellinMesh,neg_mul,sub_neg_eq_add,Real.exp_add,Real.exp_log hM,mul_comm,
        mul_div_cancel_right₀ _ hM.ne',mul_comm (Real.log q),Real.exp_nat_mul,Real.exp_log hq]
    rw [qMellinSampling,he]
    simp only [qMellinMesh,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_natCast,
      Complex.ofReal_div,Complex.ofReal_pow]
    have hExpo : Complex.exp (s*(↑(Real.log p.sum)- -↑(Real.log q)*(k:ℂ))) =
        positiveComplexPow p.sum s * (positiveComplexPow q s)^k := by
      rw [positiveComplexPow,positiveComplexPow,← Complex.exp_nat_mul,← Complex.exp_add]
      congr 1
      ring
    rw [hExpo]
    ring
  rw [qMellinGrid,integral_indicator measurableSet_Iic, integral_logGrid (qMellinMesh_pos hq hq₁)]
  · simp_rw [heq,tsum_mul_left]
    ring
  · exact (integrable_indicator_iff measurableSet_Iic).mp hi

set_option maxHeartbeats 600000 in
theorem qMellin_sum_tendsto {q : ℕ → ℝ} {p : ℕ → List ℝ} {s : ℕ → ℂ} {z : ℂ}
    (hq : Tendsto q atTop (𝓝 1)) (hq₀ : ∀ n, 0 < q n) (hq₁ : ∀ n, q n < 1)
    (hp : ∀ n a, a ∈ p n → 0 ≤ a ∧ a ≤ 1)
    (hP : ∀ n, 0 < (p n).sum) (hM : Tendsto (fun n => (p n).sum) atTop atTop)
    (r : ℕ) (hs : Tendsto s atTop (𝓝 z)) (hz : 0 < z.re) :
    Tendsto (fun n => (qMellinMesh (q n):ℂ) * (positiveComplexPow (p n).sum (s n) / ((p n).sum^r : ℝ)) *
      ∑' k : ℕ, (positiveComplexPow (q n) (s n))^k * (qDifferenceValue (q n) (p n) r ((q n)^k):ℂ))
      atTop (𝓝 (Complex.Gamma z)) := by
  let F (n : ℕ) := qMellinGrid (q n) (p n) r (s n)
  let a := z.re/2
  let b := z.re+1
  have ha : 0 < a := half_pos hz
  have hqmesh : Tendsto (fun n => qMellinMesh (q n)) atTop (𝓝 0) := by
    have h := ((Real.continuousAt_log one_ne_zero).tendsto.comp hq).neg
    simpa only [qMellinMesh,Real.log_one,neg_zero,Function.comp_apply] using h
  have hqr : Tendsto (fun n => (q n)^r) atTop (𝓝 1) := by simpa only [one_pow] using hq.pow r
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hs
  have hbz : z.re < b := lt_add_of_pos_right _ zero_lt_one
  have hB : ∀ᶠ n in atTop, qMellinMesh (q n) ≤ 1 ∧ 1/2 ≤ (q n)^r ∧ a ≤ (s n).re ∧ (s n).re ≤ b := by
    filter_upwards [hqmesh.eventually_lt_const zero_lt_one,hqr.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1),
      hre.eventually_const_lt (half_lt_self hz),hre.eventually_lt_const hbz] with n h₀ h₁ h₂ h₃
    exact ⟨h₀.le,h₁.le,h₂.le,h₃.le⟩
  have hb (n : ℕ) (hn : qMellinMesh (q n) ≤ 1 ∧ 1/2 ≤ (q n)^r ∧ a ≤ (s n).re ∧ (s n).re ≤ b) :
      ∀ y, ‖F n y‖ ≤ qMellinMajor a b r y := norm_qMellinGrid_bound r (hq₀ n) (hq₁ n)
        hn.1 hn.2.1 (hP n) (hp n) ha hn.2.2.1 hn.2.2.2
  have hi : Integrable (qMellinMajor a b r) := qMellinMajor_integrable ha r
  have hm (n : ℕ) : Measurable (F n) := qMellinGrid_measurable ..
  have hA : Tendsto (fun n => Real.log (p n).sum) atTop atTop := Real.tendsto_log_atTop.comp hM
  have hpnt (y : ℝ) : Tendsto (fun n => F n y) atTop (𝓝 (Complex.exp (z*(y:ℂ) - (Real.exp y : ℂ)))) := by
    let H (n : ℕ) := logGrid (qMellinMesh (q n)) (Real.log (p n).sum) y
    have hH : Tendsto H atTop (𝓝 y) := logGrid_tendsto (fun n => qMellinMesh_pos (hq₀ n) (hq₁ n)) hqmesh hA y
    have hV := qDifferenceValue_tendsto hq (fun n => (hq₀ n).le) (fun n => (hq₁ n).le) hp hM r
      (Real.continuous_exp.continuousAt.tendsto.comp hH) (.of_forall fun _ => (Real.exp_pos _).le)
    have hel : Tendsto (fun n => qMellinSampling (q n) (p n) r (s n) (H n)) atTop
        (𝓝 (Complex.exp (z*(y:ℂ) - (Real.exp y:ℂ)))) := by
      have ht := (hs.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hH)).cexp.mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hV)
      simpa only [qMellinSampling,Complex.ofReal_exp,Complex.ofReal_neg,← Complex.exp_add,sub_eq_add_neg,Function.comp_apply] using ht
    apply hel.congr'
    filter_upwards [hA.eventually_ge_atTop y] with n hn
    change qMellinSampling (q n) (p n) r (s n) (H n) = qMellinGrid (q n) (p n) r (s n) y
    exact (Set.indicator_of_mem (show y ∈ Iic (Real.log (p n).sum) from hn)
      (fun x : ℝ => qMellinSampling (q n) (p n) r (s n) (logGrid (qMellinMesh (q n)) (Real.log (p n).sum) x))).symm
  rw [Gamma_eq_integral_exp hz]
  have ht := tendsto_integral_filter_of_dominated_convergence (qMellinMajor a b r)
    (Eventually.of_forall fun n => (hm n).aestronglyMeasurable) (hB.mono fun n hn =>
      ae_of_all _ (hb n hn)) hi (ae_of_all _ hpnt)
  apply ht.congr'
  filter_upwards [hB] with n hn
  exact qMellinGrid_integral_eq r (s n) (hq₀ n) (hq₁ n) (hP n)
    (hi.mono' (hm n).aestronglyMeasurable (ae_of_all _ (hb n hn)))

end KPZJT
