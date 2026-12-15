import KPZJT.Proofs.FiniteEDTransform

open Set Filter
open scoped BigOperators Topology

namespace KPZJT

private theorem analyticAt_asepGenerator_rates {N : ℕ} (q : ℂ)
    {R : ℝ → BoundaryRates ℂ} {x : ℝ}
    (hα : AnalyticAt ℝ (fun y => (R y).α) x) (hβ : AnalyticAt ℝ (fun y => (R y).β) x)
    (hγ : AnalyticAt ℝ (fun y => (R y).γ) x) (hδ : AnalyticAt ℝ (fun y => (R y).δ) x)
    (τ η : Configuration N) : AnalyticAt ℝ (fun y => asepGenerator q (R y) τ η) x := by
  unfold asepGenerator
  dsimp only
  apply AnalyticAt.fun_add analyticAt_const
  apply Finset.analyticAt_fun_sum
  intro i _
  apply AnalyticAt.fun_mul _ analyticAt_const
  apply AnalyticAt.fun_add
  · by_cases h₀ : i.val = 0
    · by_cases hτ : τ i = true
      · simpa only [ite_eq_left h₀,ite_eq_left hτ] using hγ
      · simpa only [ite_eq_left h₀,ite_eq_right hτ] using hα
    · simpa only [ite_eq_right h₀] using (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ => (0:ℂ)) x)
  · by_cases hN : i.val+1 = N
    · by_cases hτ : τ i = true
      · simpa only [ite_eq_left hN,ite_eq_left hτ] using hβ
      · simpa only [ite_eq_left hN,ite_eq_right hτ] using hδ
    · simpa only [ite_eq_right hN] using (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ => (0:ℂ)) x)

private theorem analyticAt_treeWeight_rates {N : ℕ} (q : ℂ)
    {R : ℝ → BoundaryRates ℂ} {x : ℝ}
    (hα : AnalyticAt ℝ (fun y => (R y).α) x) (hβ : AnalyticAt ℝ (fun y => (R y).β) x)
    (hγ : AnalyticAt ℝ (fun y => (R y).γ) x) (hδ : AnalyticAt ℝ (fun y => (R y).δ) x)
    (τ : Configuration N) : AnalyticAt ℝ (fun y => treeWeight q (R y) τ) x := by
  classical
  unfold treeWeight
  apply Finset.analyticAt_fun_sum
  intro parent _
  by_cases hp : asRootedTree τ parent
  · simp only [ite_eq_left hp]
    apply Finset.analyticAt_fun_prod
    intro η _
    exact analyticAt_asepGenerator_rates q hα hβ hγ hδ η (parent η)
  · simpa only [ite_eq_right hp] using (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ => (0:ℂ)) x)

theorem analyticAt_scaledMassTest_u {L : ℝ} {N : ℕ} (hL : 0 < L) (hN : 0 < N)
    (u v : ℝ) (Φ : Configuration N → ℂ) :
    AnalyticAt ℝ (fun x => ∑ τ : Configuration N,
      (asepMass (qN L N) (scaledRates L N x v 1 1) τ : ℂ) * Φ τ) u := by
  let q := qN L N
  let R (x : ℝ) := complexRates (scaledRates L N x v 1 1)
  let b := q^v
  have hq : 0 < q := Real.exp_pos _
  have hbase : AnalyticAt ℝ (fun x : ℝ => ((q^x : ℝ):ℂ)) u := by
    have ht : AnalyticAt ℝ (fun x : ℝ => Real.exp (Real.log q*x)) u :=
      analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id)
    have hn : AnalyticAt ℝ (fun x : ℝ => (x:ℂ)) (Real.exp (Real.log q * u)) :=
      Complex.ofRealCLM.analyticAt _
    have hcomp : AnalyticAt ℝ (fun x : ℝ => ((Real.exp (Real.log q*x):ℝ):ℂ)) u :=
      AnalyticAt.comp (g := fun y : ℝ => (y:ℂ)) (f := fun x : ℝ => Real.exp (Real.log q*x)) hn ht
    simpa only [Real.rpow_def_of_pos hq] using hcomp
  have hR (x : ℝ) : R x = complexRates (edRates q (q^x) b) :=
    congrArg complexRates (scaledRates_eq_edRates hL hN x v)
  have hα : AnalyticAt ℝ (fun x => (R x).α) u := by
    have hnp : (1:ℂ) + ((q^u : ℝ):ℂ) ≠ 0 := by exact_mod_cast
      (ne_of_gt (add_pos zero_lt_one (Real.rpow_pos_of_pos hq u)))
    simp only [hR,complexRates,edRates,Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_one]
    exact (analyticAt_const.fun_add hbase).inv hnp
  have hβ : AnalyticAt ℝ (fun x => (R x).β) u := by
    simp only [hR,complexRates,edRates]
    exact analyticAt_const
  have hγ : AnalyticAt ℝ (fun x => (R x).γ) u := by
    have hγeq (x : ℝ) : (R x).γ = (q:ℂ) * ((q^x : ℝ):ℂ) * (R x).α := by
      simp only [hR,complexRates,edRates,Complex.ofReal_mul]
    simp only [hγeq]
    exact (analyticAt_const.fun_mul hbase).fun_mul hα
  have hδ : AnalyticAt ℝ (fun x => (R x).δ) u := by
    simp only [hR,complexRates,edRates]
    exact analyticAt_const
  have htree (τ : Configuration N) : AnalyticAt ℝ (fun x => treeWeight (q:ℂ) (R x) τ) u :=
    analyticAt_treeWeight_rates (q:ℂ) hα hβ hγ hδ τ
  simp only [ofReal_asepMass,div_mul_eq_mul_div,← Finset.sum_div,treeNormalizer]
  apply AnalyticAt.fun_div
  · refine Finset.analyticAt_fun_sum _ (fun τ _ => (htree τ).fun_mul analyticAt_const)
  · exact Finset.analyticAt_fun_sum _ (fun τ _ => htree τ)
  · exact treeNormalizer_ne_zero (rootRates_physical (scaledRoots_physical hL hN zero_lt_one zero_lt_one))

private theorem analyticAt_scaledStepTransform_u {L : ℝ} {N d : ℕ} (hL : 0 < L) (hN : 0 < N)
    (p : Partition L d) (u v : ℝ) (lam : Fin d → ℂ) :
    AnalyticAt ℝ (fun x => scaledStepTransform p N x v lam) u :=
  analyticAt_scaledMassTest_u hL hN u v _

private theorem analyticAt_asepFiniteNumerator_u {L : ℝ} {N d : ℕ} (hL : 0 < L) (hN : 0 < N)
    (p : Partition L d) (u v : ℝ) (lam : Fin d → ℂ) :
    AnalyticAt ℝ (fun x : ℝ => asepFiniteNumerator p N x v lam) u := by
  let F (z : ℂ × ℂ × (Fin d → ℂ)) := asepFiniteNumerator p N z.1 z.2.1 z.2.2
  let G (x : ℝ) : ℂ × ℂ × (Fin d → ℂ) := (x,v,lam)
  have hu : AnalyticAt ℝ (fun x : ℝ => (x:ℂ)) u := Complex.ofRealCLM.analyticAt _
  have hG : AnalyticAt ℝ G u := hu.prod analyticAt_const
  have hF : AnalyticAt ℂ F (G u) := asepFiniteNumerator_analyticOnNhd hL hN p (G u) (mem_univ _)
  exact (hF.restrictScalars (𝕜 := ℝ)).comp hG

/-- The finite walk identity at all real parameters, including the resonances where its
common analytic normalizer can vanish. -/
theorem asepFiniteNumerator_factor {L : ℝ} {N d : ℕ} (hL : 0 < L) (hN : 0 < N)
    (p : Partition L d) (u v : ℝ) (lam : Fin d → ℂ) :
    scaledStepTransform p N u v lam * asepFiniteNumerator (oneBlock L hL) N u v 0 =
      asepFiniteNumerator p N u v lam := by
  let F x := scaledStepTransform p N x v lam * asepFiniteNumerator (oneBlock L hL) N x v 0
  let G (x : ℝ) := asepFiniteNumerator p N x v lam
  have hF : AnalyticOnNhd ℝ F univ := fun x _ =>
    (analyticAt_scaledStepTransform_u hL hN p x v lam).fun_mul
      (analyticAt_asepFiniteNumerator_u hL hN (oneBlock L hL) x v 0)
  have hG : AnalyticOnNhd ℝ G univ := fun x _ => analyticAt_asepFiniteNumerator_u hL hN p x v lam
  have he : F =ᶠ[𝓝 (1-v)] G := by
    filter_upwards [Ioi_mem_nhds (show -v < 1-v by linarith)] with x hx
    exact asepFiniteNumerator_factor_of_sum_pos hL hN p (by linarith [show -v < x from hx]) lam
  exact congrFun (hF.eq_of_eventuallyEq hG he) u

end KPZJT
