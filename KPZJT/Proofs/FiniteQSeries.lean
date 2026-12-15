import KPZJT.Proofs.FiniteQDifference
import KPZJT.Proofs.SpectralQGamma
import Mathlib.Analysis.Analytic.Uniqueness

open Set Filter
open scoped BigOperators Topology

namespace KPZJT

theorem positiveComplexPow_eq_cpow {q : ℝ} (hq : 0 < q) (z : ℂ) :
    positiveComplexPow q z = (q:ℂ)^z := by
  rw [positiveComplexPow,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne'),
    ← Complex.ofReal_log hq.le, mul_comm]

theorem qGamma_eq_complexQGamma {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (s : ℂ) :
    qGamma q s = complexQGamma q s := by
  rw [qGamma,qGamma_def,QGammaProducts.qPochhammerInf_real,QGammaProducts.qPochhammerInf_real,
    positiveComplexPow_eq_cpow hq, positiveComplexPow_eq_cpow (sub_pos.mpr hq₁),mul_comm]

noncomputable def walkGammaInv (q : ℝ) (s : ℂ) : ℂ :=
  qPochhammer q (positiveComplexPow q s) / (qPochhammer q q * positiveComplexPow (1-q) (1-s))

theorem walkGammaInv_eq_inv (q : ℝ) (s : ℂ) : walkGammaInv q s = (qGamma q s)⁻¹ := by
  unfold walkGammaInv qGamma
  rw [inv_div]

private theorem qPochhammer_at_base_ne_zero {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    qPochhammer q (q:ℂ) ≠ 0 :=
  qPochhammer_ne_zero_small hq.le hq₁ (by rw [Complex.norm_of_nonneg hq.le]; exact hq₁)

@[local fun_prop] private theorem positiveComplexPow_analytic (q : ℝ) (s : ℂ) :
    AnalyticAt ℂ (positiveComplexPow q) s := by unfold positiveComplexPow; fun_prop

theorem walkGammaInv_analytic (q : ℝ) (hq : 0 < q) (hq₁ : q < 1) (s : ℂ) :
    AnalyticAt ℂ (walkGammaInv q) s := by
  unfold walkGammaInv
  apply AnalyticAt.fun_div
  · exact (qPochhammer_analyticOnNhd hq.le hq₁ _ (mem_univ _)).comp
      (positiveComplexPow_analytic q s)
  · fun_prop
  · exact mul_ne_zero (qPochhammer_at_base_ne_zero hq hq₁) (Complex.exp_ne_zero _)

noncomputable def walkListMellin (q : ℝ) (p : List ℝ) (s : ℂ) : ℂ :=
  ∑' k : ℕ, (positiveComplexPow q s)^k * walkProduct p ((q:ℂ)^k)

noncomputable def walkListRegularized (q : ℝ) (p : List ℝ) (s : ℂ) : ℂ :=
  regularizedQMellin q (fun i : Fin p.length => (p.get i : ℂ)) s

theorem walkProduct_eq_fin_prod (p : List ℝ) (x : ℂ) :
    walkProduct p x = ∏ i : Fin p.length, (1-(p.get i:ℂ)*x) := by
  rw [walkProduct, ← List.ofFn_getElem_eq_map p (fun a : ℝ => 1-(a:ℂ)*x),List.prod_ofFn]
  rfl

theorem walkListRegularized_eq {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (p : List ℝ)
    {s : ℂ} (hs : 0 < s.re) :
    walkListRegularized q p s = walkListMellin q p s * walkGammaInv q s := by
  rw [walkListRegularized,regularizedQMellin_eq_walkMellinSum_div_qGamma hq hq₁ _ hs,
    walkListMellin,walkMellinSum,walkGammaInv_eq_inv,div_eq_mul_inv]
  simp only [walkProduct_eq_fin_prod]

theorem walkListRegularized_analytic {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (p : List ℝ) (s : ℂ) :
    AnalyticAt ℂ (walkListRegularized q p) s :=
  regularizedQMellin_analyticAt (qPochhammer_analyticOnNhd hq.le hq₁)
    (qPochhammer_at_base_ne_zero hq hq₁) _ s

private theorem norm_walkProduct_le (p : List ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖walkProduct p z‖ ≤ (p.map fun a => 1+|a|).prod := by
  induction p with
  | nil => simp
  | cons a p ih =>
    simp only [walkProduct_cons,List.map_cons,List.prod_cons,norm_mul]
    refine mul_le_mul ((norm_sub_le _ _).trans ?_) ih (norm_nonneg _) (by positivity)
    simp only [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add_right (mul_le_of_le_one_right (abs_nonneg _) hz) _

theorem summable_walkListMellin {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (p : List ℝ)
    {s : ℂ} (hs : 0 < s.re) :
    Summable (fun k : ℕ => (positiveComplexPow q s)^k * walkProduct p ((q:ℂ)^k)) := by
  let M := (p.map fun a => 1+|a|).prod
  have hsum : Summable (fun k : ℕ => ‖positiveComplexPow q s‖^k * M) :=
    (summable_geometric_of_lt_one (norm_nonneg _) (norm_positiveComplexPow_lt_one hq hq₁ hs)).mul_right _
  refine hsum.of_norm_bounded (fun k => ?_)
  rw [norm_mul,norm_pow]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (norm_nonneg _) _)
  exact norm_walkProduct_le p (by rw [norm_pow,Complex.norm_of_nonneg hq.le]; exact pow_le_one₀ hq.le hq₁.le)

private theorem list_sum_mul_map {X : Type*} (l : List X) (a : ℂ) (f : X → ℂ) :
    (l.map fun x => a*f x).sum = a*(l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih,mul_add]

private theorem summable_list_map {X : Type*} (l : List X) (f : X → ℕ → ℂ)
    (hf : ∀ x ∈ l, Summable (f x)) : Summable (fun n => (l.map fun x => f x n).sum) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (hf x (by simp)).add (ih (fun y hy => hf y (by simp [hy])))

theorem tsum_list_map {X : Type*} (l : List X) (f : X → ℕ → ℂ)
    (hf : ∀ x ∈ l, Summable (f x)) :
    (∑' n, (l.map fun x => f x n).sum) = (l.map fun x => ∑' n, f x n).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := hf x (by simp)
    have hl : ∀ y ∈ l, Summable (f y) := fun y hy => hf y (by simp [hy])
    have hs := summable_list_map l f hl
    simp only [List.map_cons,List.sum_cons]
    rw [hx.tsum_add hs,ih hl]

set_option maxHeartbeats 500000 in
private theorem walkListMellin_parts {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (p : List ℝ)
    {s : ℂ} (hs : 0 < s.re) :
    (1-positiveComplexPow q s)*walkListMellin q p s = walkProduct p 1 +
      (1-(q:ℂ))*positiveComplexPow q s *
      ((qDifference q p).map fun (c,l) => (c:ℂ)*walkListMellin q l (s+1)).sum := by
  let Q := positiveComplexPow q s
  let f (k : ℕ) := Q^k * walkProduct p ((q:ℂ)^k)
  have hf : Summable f := summable_walkListMellin hq hq₁ p hs
  have hf' : Summable (fun k => f (k+1)) := (summable_nat_add_iff 1).2 hf
  have hJ := hf.tsum_eq_zero_add
  calc
    (1-Q)*(∑' k, f k) = walkProduct p 1 + ∑' k, (f (k+1)-Q*f k) := by
      rw [hf'.tsum_sub (hf.mul_left Q),tsum_mul_left]
      have h0 : f 0 = walkProduct p 1 := by simp [f]
      rw [h0] at hJ
      linear_combination hJ
    _ = _ := by
      have hQ : positiveComplexPow q (s+1) = Q*(q:ℂ) := by
        rw [positiveComplexPow_add,show positiveComplexPow q 1 = (q:ℂ) by
          simpa using positiveComplexPow_natCast hq 1]
      have he (k : ℕ) : f (k+1)-Q*f k =
          ((1-(q:ℂ))*Q) * ((qDifference q p).map fun (c,l) =>
            (c:ℂ) * ((positiveComplexPow q (s+1))^k * walkProduct l ((q:ℂ)^k))).sum := by
        have hdiff := walkProduct_qdiff q p ((q:ℂ)^k)
        calc
          _ = (Q*Q^k) * (walkProduct p ((q:ℂ)*(q:ℂ)^k) - walkProduct p ((q:ℂ)^k)) := by
            simp only [f,pow_succ']
            ring
          _ = _ := by
            rw [hdiff, ←mul_assoc (Q*Q^k) ((1-(q:ℂ))*(q:ℂ)^k),
              ← list_sum_mul_map, ← list_sum_mul_map, hQ, mul_pow]
            congr 1
            apply List.map_congr_left
            rintro ⟨c,l⟩ _
            ring
      simp_rw [he,tsum_mul_left]
      let g (x : ℝ × List ℝ) (k : ℕ) := (x.1:ℂ)*
        ((positiveComplexPow q (s+1))^k * walkProduct x.2 ((q:ℂ)^k))
      have he' := tsum_list_map (qDifference q p) g (fun x _ =>
        (summable_walkListMellin hq hq₁ x.2 (s := s+1) (by simp;linarith)).mul_left _)
      simpa only [g,walkListMellin,tsum_mul_left,Q] using congrArg (fun w => walkProduct p 1 + (1-(q:ℂ))*Q*w) he'

set_option maxHeartbeats 500000 in
theorem walkListRegularized_parts {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (p : List ℝ) (s : ℂ) :
    walkListRegularized q p s = walkGammaInv q (s+1)/(1-(q:ℂ)) * walkProduct p 1 +
      positiveComplexPow q s *
        ((qDifference q p).map fun (c,l) => (c:ℂ)*walkListRegularized q l (s+1)).sum := by
  let F := walkListRegularized q p
  let G (z : ℂ) := walkGammaInv q (z+1)/(1-(q:ℂ)) * walkProduct p 1 + positiveComplexPow q z *
    ((qDifference q p).map fun (c,l) => (c:ℂ)*walkListRegularized q l (z+1)).sum
  have hF : AnalyticOnNhd ℂ F univ := fun z _ => walkListRegularized_analytic hq hq₁ p z
  have hG : AnalyticOnNhd ℂ G univ := by
    intro z _
    have hS : AnalyticAt ℂ (fun y : ℂ => y+1) z := by fun_prop
    apply AnalyticAt.fun_add
    · have hq0 : (1-(q:ℂ)) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hq₁.ne' : 1-q ≠ 0)
      exact (((walkGammaInv_analytic q hq hq₁ (z+1)).comp (f := fun y : ℂ => y+1) hS).fun_div
        analyticAt_const hq0).fun_mul analyticAt_const
    · apply AnalyticAt.fun_mul (positiveComplexPow_analytic q z)
      induction qDifference q p with
      | nil => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0:ℂ)) z)
      | cons x l ih =>
        simp only [List.map_cons,List.sum_cons]
        exact (analyticAt_const.fun_mul ((walkListRegularized_analytic hq hq₁ x.2 (z+1)).comp (f := fun y : ℂ => y+1) hS)).fun_add ih
  have hE : F =ᶠ[𝓝 (1:ℂ)] G := by
    have hH : ∀ᶠ z : ℂ in 𝓝 1, 0 < z.re := Complex.continuous_re.continuousAt.eventually
      (Ioi_mem_nhds (by simp : 0 < (1:ℂ).re))
    filter_upwards [hH] with z hz
    have hz' : 0 < (z+1).re := by simp; linarith
    have hstep := qGamma_add_one hq hq₁ hz
    rw [← qGamma_eq_complexQGamma hq hq₁,← qGamma_eq_complexQGamma hq hq₁,
      ← positiveComplexPow_eq_cpow hq] at hstep
    let Q := positiveComplexPow q z
    have hq0 : (1-(q:ℂ)) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hq₁.ne' : 1-q ≠ 0)
    have hQ0 : 1-Q ≠ 0 := by
      apply sub_ne_zero.mpr
      intro e
      have hlt := norm_positiveComplexPow_lt_one hq hq₁ hz
      change ‖Q‖ < 1 at hlt
      rw [← e,norm_one] at hlt
      exact (lt_irrefl _) hlt
    have hg0 := qGamma_ne_zero hq hq₁ hz
    rw [← qGamma_eq_complexQGamma hq hq₁] at hg0
    have hInv : (1-Q) * (walkGammaInv q (z+1)/(1-(q:ℂ))) = walkGammaInv q z := by
      simp only [walkGammaInv_eq_inv,hstep]
      change (1-positiveComplexPow q z) * _ = _
      field_simp [hq0,hg0,hQ0]
      exact div_self hQ0
    have hparts := walkListMellin_parts hq hq₁ p hz
    dsimp only [F,G]
    rw [walkListRegularized_eq hq hq₁ p hz, ← hInv]
    simp only [walkListRegularized_eq hq hq₁ _ hz']
    have hsum : ((qDifference q p).map (fun (c,l) => (c:ℂ)*
        (walkListMellin q l (z+1)*walkGammaInv q (z+1)))).sum =
        walkGammaInv q (z+1) * ((qDifference q p).map fun (c,l) => (c:ℂ)*walkListMellin q l (z+1)).sum := by
      rw [← list_sum_mul_map]
      congr 1
      apply List.map_congr_left
      rintro ⟨c,l⟩ _
      ring
    rw [hsum]
    dsimp only [Q]
    field_simp [hq0]
    linear_combination walkGammaInv q (z+1) * hparts
  exact congrFun (hF.eq_of_eventuallyEq hG hE) s

end KPZJT
