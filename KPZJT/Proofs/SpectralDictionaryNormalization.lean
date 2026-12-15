module

public import KPZJT.Proofs.SpectralDictionaryFactors

public section

open Filter Set
open scoped Topology BigOperators

namespace KPZJT

private abbrev PositiveNumerator (d : ℕ) := Bool ⊕ (Fin d ⊕ (Fin (d+1) × Fin 3))

private abbrev PositiveDenominator (d : ℕ) := Unit ⊕ ((Bool × Bool) ⊕ (Fin d × Bool × Bool))

private def positiveNumeratorArg {d : ℕ} (p : BarnesParams (d+1))
    (r s : ℝ) (w : Fin (d+1) → ℂ) : PositiveNumerator d → ℂ
  | .inl false => p.1 + p.2.1
  | .inl true => (r : ℂ) + s
  | .inr (.inl i) => -barnesDelta p i
  | .inr (.inr (i, j)) => ![1, w i, -w i] j

private noncomputable def positiveDenominatorArg {d : ℕ} (p : BarnesParams (d+1))
    (r s : ℝ) (w : Fin (d+1) → ℂ) : PositiveDenominator d → ℂ
  | .inl _ => p.1 + p.2.1 + r + s
  | .inr (.inl (false, a)) => p.1 + (p.2.2 0 + barnesSign a * w 0)/2
  | .inr (.inl (true, a)) =>
      p.2.1 - (p.2.2 (Fin.last d) + barnesSign a * w (Fin.last d))/2
  | .inr (.inr (i, a, b)) => barnesTransitionArg p w i a b

private theorem positiveCard_eq (d : ℕ) :
    Fintype.card (PositiveNumerator d) = Fintype.card (PositiveDenominator d) := by
  simp [PositiveNumerator, PositiveDenominator]
  omega

private theorem positiveNumeratorArg_sum {d : ℕ} (p : BarnesParams (d+1))
    (r s : ℝ) (w : Fin (d+1) → ℂ) :
    (∑ j, positiveNumeratorArg p r s w j) =
      (r : ℂ) + s + (p.1 + p.2.1) - (p.2.2 0 - p.2.2 (Fin.last d)) + (d+1 : ℕ) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, positiveNumeratorArg]
  have hMu (i : Fin (d+1)) : (∑ j : Fin 3, (![1, w i, -w i] : Fin 3 → ℂ) j) = 1 := by
    simp [Fin.sum_univ_succ]
  simp_rw [hMu]
  rw [Finset.sum_neg_distrib, dictionaryDelta_sum]
  simp
  ring

private theorem positiveDenominatorArg_sum {d : ℕ} (p : BarnesParams (d+1))
    (r s : ℝ) (w : Fin (d+1) → ℂ) :
    (∑ j, positiveDenominatorArg p r s w j) =
      p.1 + p.2.1 + r + s + 2*(p.1+p.2.1) - (p.2.2 0 - p.2.2 (Fin.last d)) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool,
    positiveDenominatorArg]
  have hT (i : Fin d) : barnesTransitionArg p w i true true +
      barnesTransitionArg p w i true false +
      (barnesTransitionArg p w i false true + barnesTransitionArg p w i false false) =
      -2 * barnesDelta p i := by
    simp [barnesTransitionArg, barnesSign]
    ring
  simp_rw [hT]
  rw [← Finset.mul_sum, dictionaryDelta_sum]
  simp [barnesSign]
  ring

noncomputable def dictionaryPositiveProduct {d : ℕ} (q : ℝ)
    (p : BarnesParams (d+1)) (r s : ℝ) (w : Fin (d+1) → ℂ) : ℂ :=
  (∏ j, qPochhammer q ((q : ℂ) ^ (positiveNumeratorArg p r s w j))) /
    (∏ j, qPochhammer q ((q : ℂ) ^ (positiveDenominatorArg p r s w j)))

noncomputable def dictionaryGammaProduct {d : ℕ} (gamma : ℂ → ℂ)
    (p : BarnesParams (d+1)) (r s : ℝ) (w : Fin (d+1) → ℂ) : ℂ :=
  (∏ j, (gamma (positiveNumeratorArg p r s w j))⁻¹) *
    (∏ j, gamma (positiveDenominatorArg p r s w j))

theorem dictionaryPositiveProduct_eq {d : ℕ} {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (p : BarnesParams (d+1)) (r s : ℝ) (w : Fin (d+1) → ℂ) :
    dictionaryPositiveProduct q p r s w =
      ((1-q : ℝ) : ℂ)^(2*(p.1+p.2.1)-((d+1 : ℕ) : ℂ)) *
        dictionaryGammaProduct (complexQGamma q) p r s w := by
  unfold dictionaryPositiveProduct dictionaryGammaProduct
  rw [qPochhammer_prod_cpow_div hq hq' _ _ (by simpa only [Finset.card_univ] using positiveCard_eq d),
    positiveNumeratorArg_sum, positiveDenominatorArg_sum]
  rw [show p.1 + p.2.1 + (r : ℂ) + s + 2*(p.1+p.2.1) -
      (p.2.2 0 - p.2.2 (Fin.last d)) -
      ((r : ℂ) + s + (p.1 + p.2.1) - (p.2.2 0 - p.2.2 (Fin.last d)) + (d+1 : ℕ)) =
      2*(p.1+p.2.1)-((d+1 : ℕ) : ℂ) by ring]
  ring

private theorem dictionaryGammaProduct_eq {d : ℕ} (gamma : ℂ → ℂ) (hGamma : gamma 1 = 1)
    (p : BarnesParams (d+1)) (r s : ℝ) (w : Fin (d+1) → ℂ) :
    dictionaryGammaProduct gamma p r s w =
      (gamma (p.1+p.2.1))⁻¹ * (gamma ((r : ℂ)+s))⁻¹ *
        gamma (p.1+p.2.1+r+s) *
        (∏ i : Fin d, (gamma (-barnesDelta p i))⁻¹) *
        (∏ i : Fin (d+1), (gamma (w i))⁻¹ * (gamma (-w i))⁻¹) *
        (∏ a : Bool, gamma (p.1 + (p.2.2 0 + barnesSign a * w 0)/2) *
          gamma (p.2.1 - (p.2.2 (Fin.last d) + barnesSign a * w (Fin.last d))/2)) *
        (∏ i : Fin d, ∏ a : Bool, ∏ b : Bool, gamma (barnesTransitionArg p w i a b)) := by
  unfold dictionaryGammaProduct
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_unique, Fintype.prod_bool,
    positiveNumeratorArg, positiveDenominatorArg]
  have hMu (i : Fin (d+1)) :
      (∏ j : Fin 3, (gamma ((![1, w i, -w i] : Fin 3 → ℂ) j))⁻¹) =
        (gamma (w i))⁻¹ * (gamma (-w i))⁻¹ := by
    simp [Fin.prod_univ_succ, hGamma, mul_comm]
  simp_rw [hMu]
  ring

private def negativeNumeratorArg {d : ℕ} (p : BarnesParams (d+1)) (r s : ℝ) :
    Bool × Bool → ℂ
  | (false, true) => p.2.1+r
  | (false, false) => p.1+r+p.2.2 0
  | (true, true) => p.1+s
  | (true, false) => p.2.1+s-p.2.2 (Fin.last d)

private noncomputable def negativeDenominatorArg {d : ℕ} (p : BarnesParams (d+1))
    (r s : ℝ) (j : Bool × Bool) (w : Fin (d+1) → ℂ) : ℂ :=
  if j.1 then (s : ℂ) - (p.2.2 (Fin.last d) + barnesSign j.2 * w (Fin.last d))/2
  else (r : ℂ) + (p.2.2 0 + barnesSign j.2 * w 0)/2

noncomputable def dictionaryNegativeProduct {d : ℕ} (eps : ℝ) (p : BarnesParams (d+1))
    (r s : ℝ) (w : Fin (d+1) → ℂ) : ℂ :=
  ∏ j : Bool × Bool, negativeQPochhammer (dictionaryQ eps) (negativeNumeratorArg p r s j) /
    negativeQPochhammer (dictionaryQ eps) (negativeDenominatorArg p r s j w)

private theorem negativeDenominatorArg_analyticAt {d : ℕ} (p : BarnesParams (d+1))
    (r s : ℝ) (j : Bool × Bool) (w : Fin (d+1) → ℂ) :
    AnalyticAt ℂ (negativeDenominatorArg p r s j) w := by
  have hproj (i : Fin (d+1)) : AnalyticAt ℂ (fun w : Fin (d+1) → ℂ => w i) w :=
    (ContinuousLinearMap.proj (R := ℂ) i : (Fin (d+1) → ℂ) →L[ℂ] ℂ).analyticAt w
  unfold negativeDenominatorArg
  rcases j with ⟨b, a⟩
  cases b
  · exact analyticAt_const.add
      ((analyticAt_const.add (analyticAt_const.mul (hproj 0))).div_const)
  · exact analyticAt_const.sub
      ((analyticAt_const.add (analyticAt_const.mul (hproj (Fin.last d)))).div_const)

private theorem negativeDenominatorArg_continuous {d : ℕ} (p : BarnesParams (d+1))
    (r s : ℝ) (j : Bool × Bool) : Continuous (negativeDenominatorArg p r s j) :=
  continuous_iff_continuousAt.mpr fun w => (negativeDenominatorArg_analyticAt p r s j w).continuousAt

theorem dictionaryNegativeProduct_tendstoUniformlyOn {d : ℕ} (p : BarnesParams (d+1))
    (r s : ℝ) {K : Set (Fin (d+1) → ℂ)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun eps => dictionaryNegativeProduct eps p r s)
      (fun _ => (2 : ℂ)^(-2*(p.1+p.2.1))) (𝓝[>] 0) K := by
  let g := negativeDenominatorArg p r s
  let a := negativeNumeratorArg p r s
  have hA (j : Bool × Bool) :
      TendstoUniformlyOn (fun eps w =>
        negativeQPochhammer (dictionaryQ eps) (a j) / negativeQPochhammer (dictionaryQ eps) (g j w))
        (fun w => (2 : ℂ)^(g j w - a j)) (𝓝[>] 0) K :=
    ((tendstoUniformlyOn_dictionary_negative_ratio (a j)
      (hK.image (negativeDenominatorArg_continuous p r s j))).comp (g j)).mono
        fun w hw => ⟨w, hw, rfl⟩
  have hh (j : Bool × Bool) : Continuous (fun w => (2 : ℂ)^(g j w-a j)) := by
    have hg := negativeDenominatorArg_continuous p r s j
    simp_rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
    exact Complex.continuous_exp.comp ((hg.sub continuous_const).const_mul _)
  have hprod := tendstoUniformlyOn_finset_prod hK Finset.univ (fun j _ => hA j)
    (fun j _ => (hh j).continuousOn)
  refine hprod.congr_right fun w _ => ?_
  change (∏ j : Bool × Bool, (2 : ℂ)^(g j w-a j)) = _
  rw [← cpow_sum_eq_prod _ _ (by norm_num : (2 : ℂ) ≠ 0)]
  congr 1
  simp [a, g, Fintype.sum_prod_type, negativeDenominatorArg,
    negativeNumeratorArg, barnesSign]
  ring

theorem dictionaryNegativeProduct_analyticOnNhd {d : ℕ} (p : BarnesParams (d+1))
    (r s : ℝ) {K : Set (Fin (d+1) → ℂ)} (hK : IsCompact K) :
    ∀ᶠ eps in 𝓝[>] (0 : ℝ), AnalyticOnNhd ℂ (dictionaryNegativeProduct eps p r s) K := by
  let g := negativeDenominatorArg p r s
  let a := negativeNumeratorArg p r s
  have hAll : ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ j : Bool × Bool, AnalyticOnNhd ℂ
      (fun z => negativeQPochhammer (dictionaryQ eps) (a j) /
        negativeQPochhammer (dictionaryQ eps) z) (g j '' K) := by
    rw [eventually_all]
    exact fun j => eventually_analyticOnNhd_dictionary_negative_ratio (a j)
      (hK.image (negativeDenominatorArg_continuous p r s j))
  filter_upwards [hAll] with eps hA w hw
  apply analyticAt_finset_product
  intro j _
  exact (hA j _ ⟨w, hw, rfl⟩).comp (negativeDenominatorArg_analyticAt p r s j w)

private noncomputable def chartPochhammer (eps : ℝ) (z : ℂ) : ℂ :=
  qPochhammer (dictionaryQ eps) ((dictionaryQ eps : ℂ)^z)

private theorem dictionaryRho_eq (eps : ℝ) (w : ℂ) :
    awRho (dictionaryQ eps) (dictionaryExp eps w) * ((eps : ℂ)/2 * dictionaryExp eps w) =
      chartPochhammer eps 1 * chartPochhammer eps w * chartPochhammer eps (-w) *
        ((eps : ℂ) / (8*(Real.pi : ℂ)*Complex.I)) := by
  have hq : 0 < dictionaryQ eps := Real.exp_pos _
  have hcn := Complex.ofReal_ne_zero.mpr hq.ne'
  have hn : dictionaryExp eps w ≠ 0 := Complex.exp_ne_zero _
  have hs : dictionaryExp eps w ^ 2 = (dictionaryQ eps : ℂ)^(-w) := by
    rw [dictionaryExp_eq_cpow, pow_two, ← Complex.cpow_add _ _ hcn]
    congr 1
    ring
  rw [awRho, chartPochhammer, chartPochhammer, chartPochhammer, Complex.cpow_one,
    hs, ← Complex.cpow_neg, neg_neg]
  field_simp [hn, Real.pi_ne_zero, Complex.I_ne_zero]
  ring

private theorem dictionaryVertex_eq {d : ℕ} (eps : ℝ) (p : BarnesParams (d+1))
    (w : Fin (d+1) → ℂ) (i : Fin d) :
    awVertex (dictionaryQ eps) (dictionaryExp eps (p.2.2 i.castSucc) /
        dictionaryExp eps (p.2.2 i.succ))
      (dictionaryExp eps (w i.castSucc)) (dictionaryExp eps (w i.succ)) =
      chartPochhammer eps (-barnesDelta p i) /
        (∏ a : Bool, ∏ b : Bool, chartPochhammer eps (barnesTransitionArg p w i a b)) := by
  have hq : (dictionaryQ eps : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  simp only [awVertex, chartPochhammer, Fintype.prod_bool, dictionaryExp_eq_cpow, pow_two,
    ← Complex.cpow_add _ _ hq, ← Complex.cpow_sub _ _ hq]
  simp [barnesTransitionArg, barnesSign, barnesDelta]
  ring_nf

private theorem dictionaryLeftPsi_eq (eps u r : ℝ) (lam w : ℂ) :
    awPsi (dictionaryQ eps)
        (((dictionaryQ eps)^u : ℝ) / dictionaryExp eps lam)
        (-(((dictionaryQ eps)^r : ℝ) : ℂ) / dictionaryExp eps lam)
        (dictionaryExp eps w) =
      negativeQPochhammer (dictionaryQ eps) ((u : ℂ) + r + lam) /
        ((∏ a : Bool, chartPochhammer eps ((u : ℂ)+(lam+barnesSign a*w)/2)) *
          ∏ a : Bool, negativeQPochhammer (dictionaryQ eps) ((r : ℂ)+(lam+barnesSign a*w)/2)) := by
  have hp : 0 < dictionaryQ eps := Real.exp_pos _
  have hq : (dictionaryQ eps : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  simp only [awPsi, chartPochhammer, negativeQPochhammer, QGammaProducts.qPochhammerInf_real,
    Fintype.prod_bool, dictionaryExp_eq_cpow, Complex.ofReal_cpow hp.le, neg_div,
    neg_mul, mul_neg, ← Complex.cpow_add _ _ hq, ← Complex.cpow_sub _ _ hq]
  simp [barnesSign]
  ring_nf

private theorem dictionaryRightPsi_eq (eps v s : ℝ) (lam w : ℂ) :
    awPsi (dictionaryQ eps)
        (((dictionaryQ eps)^v : ℝ) * dictionaryExp eps lam)
        (-(((dictionaryQ eps)^s : ℝ) : ℂ) * dictionaryExp eps lam)
        (dictionaryExp eps w) =
      negativeQPochhammer (dictionaryQ eps) ((v : ℂ)+s-lam) /
        ((∏ a : Bool, chartPochhammer eps ((v : ℂ)-(lam+barnesSign a*w)/2)) *
          ∏ a : Bool, negativeQPochhammer (dictionaryQ eps) ((s : ℂ)-(lam+barnesSign a*w)/2)) := by
  have hp : 0 < dictionaryQ eps := Real.exp_pos _
  have hq : (dictionaryQ eps : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  simp only [awPsi, chartPochhammer, negativeQPochhammer, QGammaProducts.qPochhammerInf_real,
    Fintype.prod_bool, dictionaryExp_eq_cpow, Complex.ofReal_cpow hp.le,
    neg_mul, mul_neg, neg_div, ← Complex.cpow_add _ _ hq, ← Complex.cpow_sub _ _ hq]
  simp [barnesSign]
  ring_nf

private theorem dictionaryRootPrefix_eq (eps u v r s : ℝ) :
    let q := dictionaryQ eps
    let R := dictionaryRoots eps u v r s
    qPochhammer q ((R.A : ℂ) * R.C) * qPochhammer q ((R.A : ℂ) * R.D) *
      qPochhammer q ((R.B : ℂ) * R.C) * qPochhammer q ((R.B : ℂ) * R.D) /
      qPochhammer q ((R.A : ℂ) * R.B * R.C * R.D) =
      chartPochhammer eps ((u : ℂ)+v) * chartPochhammer eps ((r : ℂ)+s) /
        chartPochhammer eps ((u : ℂ)+v+r+s) *
        negativeQPochhammer q ((v : ℂ)+r) * negativeQPochhammer q ((u : ℂ)+s) := by
  have hp : 0 < dictionaryQ eps := Real.exp_pos _
  have hq : (dictionaryQ eps : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  dsimp only [dictionaryRoots]
  simp only [chartPochhammer, negativeQPochhammer, QGammaProducts.qPochhammerInf_real,
    Complex.ofReal_neg, Complex.ofReal_cpow hp.le, neg_mul, mul_neg, neg_neg,
    ← Complex.cpow_add _ _ hq]
  ring_nf

set_option maxHeartbeats 800000 in
theorem dictionaryIntegrand_eq_products {d : ℕ} (eps u v r s : ℝ)
    (m : Fin (d+1) → ℕ) (lam w : Fin (d+1) → ℂ) :
    let p : BarnesParams (d+1) := (u, v, lam)
    dictionaryIntegrand eps u v r s m lam w =
      dictionaryPositiveProduct (dictionaryQ eps) p r s w *
      dictionaryNegativeProduct eps p r s w *
      (∏ i, awEigenvalue (dictionaryExp eps (lam i)) (dictionaryExp eps (w i)) ^ m i) *
      ((eps : ℂ)/(8*(Real.pi : ℂ)*Complex.I))^(d+1) := by
  let p : BarnesParams (d+1) := (u, v, lam)
  change dictionaryIntegrand eps u v r s m lam w = dictionaryPositiveProduct (dictionaryQ eps)
    p r s w * dictionaryNegativeProduct eps p r s w * _ * _
  simp only [dictionaryIntegrand, awIntegrand]
  rw [dictionaryRootPrefix_eq eps u v r s, mul_assoc _ _ (∏ i, (eps : ℂ)/2 * dictionaryExp eps (w i)),
    ← Finset.prod_mul_distrib]
  simp only [dictionaryRoots, Complex.ofReal_neg]
  rw [dictionaryLeftPsi_eq, dictionaryRightPsi_eq]
  have hv := dictionaryVertex_eq eps p w
  simp only [p] at hv
  simp_rw [hv, mul_assoc (awEigenvalue _ _ ^ _), dictionaryRho_eq]
  simp only [dictionaryPositiveProduct, dictionaryNegativeProduct,
    Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_unique, Fintype.prod_bool,
    positiveNumeratorArg, positiveDenominatorArg, negativeNumeratorArg,
    negativeDenominatorArg]
  have hMu (i : Fin (d+1)) :
      (∏ j : Fin 3, chartPochhammer eps ((![1, w i, -w i] : Fin 3 → ℂ) j)) =
        chartPochhammer eps 1 * chartPochhammer eps (w i) * chartPochhammer eps (-w i) := by
    simp [Fin.prod_univ_succ]
    ring
  simp only [chartPochhammer] at hMu ⊢
  simp_rw [hMu]
  simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  simp [p]
  ring_nf
  norm_num

@[expose] noncomputable def dictionaryGaussian {d : ℕ} (tau : Fin (d+1) → ℝ)
    (lam w : Fin (d+1) → ℂ) : ℂ :=
  Complex.exp ((∑ i, (tau i : ℂ)*(lam i^2+w i^2))/4)

theorem dictionaryGammaProduct_mul_Gaussian {d : ℕ} (p : BarnesParams (d+1))
    (r s : ℝ) (tau : Fin (d+1) → ℝ) (w : Fin (d+1) → ℂ) :
    dictionaryGammaProduct Complex.Gamma p r s w * dictionaryGaussian tau p.2.2 w =
      (Complex.Gamma ((r : ℂ)+s))⁻¹ * Complex.Gamma (p.1+p.2.1+r+s) *
        reciprocalGamma (p.1+p.2.1) * (∏ i : Fin d, reciprocalGamma (-barnesDelta p i)) *
        barnesIntegrand tau p w := by
  rw [dictionaryGammaProduct_eq _ Complex.Gamma_one]
  unfold dictionaryGaussian barnesIntegrand reciprocalGamma
  ring

private theorem positiveNumeratorArg_analyticAt {d : ℕ} (p : BarnesParams (d+1))
    (r s : ℝ) (j : PositiveNumerator d) (w : Fin (d+1) → ℂ) :
    AnalyticAt ℂ (fun w => positiveNumeratorArg p r s w j) w := by
  rcases j with (a | i | ⟨i, j⟩)
  · cases a <;> exact analyticAt_const
  · exact analyticAt_const
  · have hproj : AnalyticAt ℂ (fun w : Fin (d+1) → ℂ => w i) w :=
      (ContinuousLinearMap.proj (R := ℂ) i : (Fin (d+1) → ℂ) →L[ℂ] ℂ).analyticAt w
    fin_cases j
    · exact analyticAt_const
    · exact hproj
    · exact hproj.neg

private theorem positiveDenominatorArg_analyticAt {d : ℕ} (p : BarnesParams (d+1))
    (r s : ℝ) (j : PositiveDenominator d) (w : Fin (d+1) → ℂ) :
    AnalyticAt ℂ (fun w => positiveDenominatorArg p r s w j) w := by
  have hproj (i : Fin (d+1)) : AnalyticAt ℂ (fun w : Fin (d+1) → ℂ => w i) w :=
    (ContinuousLinearMap.proj (R := ℂ) i : (Fin (d+1) → ℂ) →L[ℂ] ℂ).analyticAt w
  rcases j with (_ | ⟨b, a⟩ | ⟨i, a, b⟩)
  · exact analyticAt_const
  · cases b
    · exact analyticAt_const.add
        ((analyticAt_const.add (analyticAt_const.mul (hproj 0))).div_const)
    · exact analyticAt_const.sub
        ((analyticAt_const.add (analyticAt_const.mul (hproj (Fin.last d)))).div_const)
  · exact ((analyticAt_const.add (analyticAt_const.mul (hproj i.castSucc))).add
      (analyticAt_const.mul (hproj i.succ))).div_const

private theorem positiveDenominatorArg_avoids {d : ℕ} (p : BarnesParams (d+1))
    (r s : ℝ) (w : Fin (d+1) → ℂ) (hsum : p.1+p.2.1+r+s ∉ nonpositiveIntegers)
    (hsafe : avoidsBarnesGammaPoles p w) (j : PositiveDenominator d) :
    positiveDenominatorArg p r s w j ∉ nonpositiveIntegers := by
  rcases j with (_ | ⟨b, a⟩ | ⟨i, a, b⟩)
  · exact hsum
  · cases b
    · exact hsafe.1 a
    · exact hsafe.2.1 a
  · exact hsafe.2.2 i a b

set_option maxHeartbeats 1000000 in
theorem exists_analytic_dictionaryGamma_comparison {d : ℕ} (p : BarnesParams (d+1))
    (r s : ℝ) (hsum : p.1+p.2.1+r+s ∉ nonpositiveIntegers)
    {K : Set (Fin (d+1) → ℂ)} (hK : IsCompact K) :
    ∃ F : ℝ → (Fin (d+1) → ℂ) → ℂ,
      (∀ᶠ eps in 𝓝[>] (0 : ℝ), AnalyticOnNhd ℂ (F eps) K) ∧
      TendstoUniformlyOn F (fun _ => 1) (𝓝[>] 0) K ∧
      ∀ eps : ℝ, 0 < eps → ∀ w, avoidsBarnesGammaPoles p w →
        dictionaryGammaProduct (complexQGamma (dictionaryQ eps)) p r s w =
          F eps w * dictionaryGammaProduct Complex.Gamma p r s w := by
  let a := fun (j : PositiveNumerator d) w => positiveNumeratorArg p r s w j
  let b := fun (j : PositiveDenominator d) w => positiveDenominatorArg p r s w j
  let A := (⋃ j, a j '' K) ∪ (⋃ j, b j '' K)
  have ha (j) : Continuous (a j) := continuous_iff_continuousAt.mpr fun w =>
    (positiveNumeratorArg_analyticAt p r s j w).continuousAt
  have hb (j) : Continuous (b j) := continuous_iff_continuousAt.mpr fun w =>
    (positiveDenominatorArg_analyticAt p r s j w).continuousAt
  have hA : IsCompact A :=
    (isCompact_iUnion fun j => hK.image (ha j)).union (isCompact_iUnion fun j => hK.image (hb j))
  have haA (j) (w) (hw : w ∈ K) : a j w ∈ A :=
    Or.inl (mem_iUnion_of_mem j ⟨w, hw, rfl⟩)
  have hbA (j) (w) (hw : w ∈ K) : b j w ∈ A :=
    Or.inr (mem_iUnion_of_mem j ⟨w, hw, rfl⟩)
  obtain ⟨E, hAnalytic, hE, hEq⟩ := exists_analytic_qGamma_comparison hA
  let F := fun eps w => (∏ j, (E eps (a j w))⁻¹) * ∏ j, E eps (b j w)
  refine ⟨F, ?_, ?_, ?_⟩
  · filter_upwards [hAnalytic] with eps ⟨hAn, hne⟩ w hw
    have hnum : AnalyticAt ℂ (fun w => ∏ j, (E eps (a j w))⁻¹) w := by
      apply analyticAt_finset_product
      intro j _
      exact ((hAn _ (haA j w hw)).comp (positiveNumeratorArg_analyticAt p r s j w)).inv
        (hne _ (haA j w hw))
    have hden : AnalyticAt ℂ (fun w => ∏ j, E eps (b j w)) w := by
      apply analyticAt_finset_product
      intro j _
      exact (hAn _ (hbA j w hw)).comp (positiveDenominatorArg_analyticAt p r s j w)
    simpa only [F, Pi.mul_def] using hnum.mul hden
  · have hnum (j : PositiveNumerator d) :
        TendstoUniformlyOn (fun eps w => (E eps (a j w))⁻¹) (fun _ => 1) (𝓝[>] 0) K :=
      ((tendstoUniformlyOn_inv_one hE).comp (a j)).mono fun w hw => haA j w hw
    have hden (j : PositiveDenominator d) :
        TendstoUniformlyOn (fun eps w => E eps (b j w)) (fun _ => 1) (𝓝[>] 0) K :=
      (hE.comp (b j)).mono fun w hw => hbA j w hw
    have hn := tendstoUniformlyOn_finset_prod hK Finset.univ (fun j _ => hnum j)
      (fun _ _ => continuousOn_const)
    have hd := tendstoUniformlyOn_finset_prod hK Finset.univ (fun j _ => hden j)
      (fun _ _ => continuousOn_const)
    simp only [Finset.prod_const_one] at hn hd
    simpa only [F, one_mul] using tendstoUniformlyOn_mul_of_bdd hn hd
      ⟨1, fun _ _ => norm_one.le⟩ ⟨1, fun _ _ => norm_one.le⟩
  · intro eps he w hs
    have hN (j : PositiveNumerator d) : (complexQGamma (dictionaryQ eps) (a j w))⁻¹ =
        (E eps (a j w))⁻¹ * (Complex.Gamma (a j w))⁻¹ := by
      rw [qGamma_inv_eq_reciprocalGamma_div hEq he, reciprocalGamma, div_eq_mul_inv, mul_comm]
    have hD (j : PositiveDenominator d) : complexQGamma (dictionaryQ eps) (b j w) =
        E eps (b j w) * Complex.Gamma (b j w) := by
      have hb' := positiveDenominatorArg_avoids p r s w hsum hs j
      rw [hEq eps he _ hb', div_mul_cancel₀ _
        (Complex.Gamma_ne_zero fun n hn => hb' ⟨n, hn.symm⟩)]
    change ((∏ j, (complexQGamma (dictionaryQ eps) (a j w))⁻¹) *
      ∏ j, complexQGamma (dictionaryQ eps) (b j w)) =
      ((∏ j, (E eps (a j w))⁻¹) * ∏ j, E eps (b j w)) *
      ((∏ j, (Complex.Gamma (a j w))⁻¹) * ∏ j, Complex.Gamma (b j w))
    simp only [hN, hD, Finset.prod_mul_distrib]
    ring

end KPZJT
