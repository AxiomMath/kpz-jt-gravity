import KPZJT.Defs.FiniteSanity
import KPZJT.Proofs.FiniteTree
import Mathlib.Topology.Algebra.MvPolynomial

open scoped BigOperators
open scoped Topology
open Filter

namespace KPZJT

private noncomputable def generatorPolynomial {N : ℕ} (q : ℂ) (τ η : Configuration N) :
    RatePoly :=
  let Δ := fun σ : Configuration N => (if η = σ then (1 : RatePoly) else 0) -
    (if η = τ then (1 : RatePoly) else 0)
  (∑ i : Fin N, ∑ j : Fin N,
    if j.val = i.val + 1 then
      (if τ i && !(τ j) then 1 else if τ j && !(τ i) then MvPolynomial.C q else 0) *
        Δ (Function.update (Function.update τ i (τ j)) j (τ i))
    else 0) +
  ∑ i : Fin N,
    ((if i.val = 0 then (if τ i then MvPolynomial.X 2 else MvPolynomial.X 0) else 0) +
      (if i.val + 1 = N then (if τ i then MvPolynomial.X 1 else MvPolynomial.X 3) else 0)) *
      Δ (Function.update τ i (!(τ i)))

private theorem atRates_ite (R : BoundaryRates ℂ) (P : Prop) [Decidable P] (x y : RatePoly) :
    atRates R (if P then x else y) = if P then atRates R x else atRates R y :=
  apply_ite (atRates R) P x y

private theorem atRates_generatorPolynomial {N : ℕ} (q : ℂ) (R : BoundaryRates ℂ)
    (τ η : Configuration N) : atRates R (generatorPolynomial q τ η) = asepGenerator q R τ η := by
  unfold generatorPolynomial asepGenerator
  simp only [map_sum, map_add, map_mul, map_sub, atRates_ite, map_zero, map_one]
  simp only [atRates, MvPolynomial.eval_C, MvPolynomial.eval_X]
  rfl

private noncomputable def treeWeightPolynomial {N : ℕ} (q : ℂ) (r : Configuration N) :
    RatePoly := by
  classical
  exact ∑ f : Configuration N → Configuration N,
    if asRootedTree r f then ∏ τ ∈ Finset.univ.erase r, generatorPolynomial q τ (f τ) else 0

private theorem atRates_treeWeightPolynomial {N : ℕ} (q : ℂ) (R : BoundaryRates ℂ)
    (r : Configuration N) : atRates R (treeWeightPolynomial q r) = treeWeight q R r := by
  classical
  simp only [treeWeightPolynomial, treeWeight, map_sum, map_prod, atRates_ite,
    atRates_generatorPolynomial, map_zero]

noncomputable def heightNumeratorPolynomial {N d : ℕ} (q : ℂ) (k : Fin (d + 1) → ℕ)
    (s : Fin d → ℂ) : RatePoly :=
  ∑ τ : Configuration N, treeWeightPolynomial q τ * MvPolynomial.C (heightObservable τ k s)

noncomputable def normalizerPolynomial (N : ℕ) (q : ℂ) : RatePoly :=
  ∑ τ : Configuration N, treeWeightPolynomial q τ

theorem atRates_heightNumeratorPolynomial {N d : ℕ} (q : ℂ) (R : BoundaryRates ℂ)
    (k : Fin (d + 1) → ℕ) (s : Fin d → ℂ) :
    atRates R (heightNumeratorPolynomial (N := N) q k s) =
      ∑ τ : Configuration N, treeWeight q R τ * heightObservable τ k s := by
  simp only [heightNumeratorPolynomial, map_sum, map_mul, atRates_treeWeightPolynomial]
  simp only [atRates, MvPolynomial.eval_C]

theorem atRates_normalizerPolynomial (N : ℕ) (q : ℂ) (R : BoundaryRates ℂ) :
    atRates R (normalizerPolynomial N q) = treeNormalizer N q R := by
  simp only [normalizerPolynomial, map_sum, atRates_treeWeightPolynomial, treeNormalizer]

theorem normalizerPolynomial_eval_ne_zero {N : ℕ} {q : ℝ} {R : BoundaryRates ℝ}
    (hR : physicalRates q R) : atRates (complexRates R) (normalizerPolynomial N q) ≠ 0 := by
  rw [atRates_normalizerPolynomial]
  exact treeNormalizer_ne_zero hR

private theorem rateRoot_lt_one {q x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (h : 1 - q + 2 * y < 2 * x) : rateRoot q x y true < 1 := by
  let b := 1 - q - x + y
  have hb : b + y < x := by dsimp [b]; linarith
  have hs0 : 0 < 2 * x - b := by linarith
  have hsq : b ^ 2 + 4 * x * y < (2 * x - b) ^ 2 := by
    have hmul := mul_pos hx (sub_pos.mpr hb)
    nlinarith only [hmul]
  have hs : Real.sqrt (b ^ 2 + 4 * x * y) < 2 * x - b := by
    exact (Real.sqrt_lt' hs0).mpr hsq
  change (b + (if true = true then 1 else -1) * Real.sqrt (b ^ 2 + 4 * x * y)) /
    (2 * x) < 1
  simp only [ite_true, one_mul]
  exact (div_lt_one (by positivity)).mpr (by linarith)

private noncomputable def oscillatorRateBox (q : ℝ) (i : Fin 4) : Set ℝ :=
  if i.val < 2 then Set.Ioo (1 - q) (2 * (1 - q)) else Set.Ioo 0 ((1 - q) / 4)

private theorem oscillatorRateBox_isInfinite {q : ℝ} (hq : q < 1) (i : Fin 4) :
    (oscillatorRateBox q i).Infinite := by
  unfold oscillatorRateBox
  split_ifs <;> exact Set.Ioo_infinite (by linarith)

theorem eq_of_atRates_eq_on_oscillatorChamber {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    {P Q : RatePoly} (h : ∀ R, physicalRoots q R → oscillatorConvergenceDomain R →
      atRates (complexRates (rootRates q R)) P = atRates (complexRates (rootRates q R)) Q) : P = Q := by
  let S (i : Fin 4) : Set ℂ := Complex.ofReal '' oscillatorRateBox q i
  refine MvPolynomial.funext_set S (fun i => (oscillatorRateBox_isInfinite hq1 i).image
    Complex.ofReal_injective.injOn) (fun x hx => ?_)
  have hs (i : Fin 4) : ∃ y, y ∈ oscillatorRateBox q i ∧ (y : ℂ) = x i :=
    hx i (Set.mem_univ i)
  choose y hy hxy using hs
  let rates : BoundaryRates ℝ := ⟨y 0, y 1, y 2, y 3⟩
  have hα : 1 - q < rates.α := (hy 0).1
  have hβ : 1 - q < rates.β := (hy 1).1
  have hγ : 0 < rates.γ ∧ rates.γ < (1 - q) / 4 := hy 2
  have hδ : 0 < rates.δ ∧ rates.δ < (1 - q) / 4 := hy 3
  have realRates : physicalRates q rates :=
    ⟨hq, hq1, by linarith, by linarith, hγ.1.le, hδ.1.le⟩
  let roots := ratesRoots q rates
  obtain ⟨physical, hroundtrip⟩ := ratesRoots_roundTrip realRates
  obtain ⟨_, _, hA0, hC0, hB1, hB0, hD1, hD0⟩ := physical
  have hA1 : roots.A < 1 := rateRoot_lt_one realRates.2.2.2.1 hδ.1.le (by linarith [hδ.2])
  have hC1 : roots.C < 1 := rateRoot_lt_one realRates.2.2.1 hγ.1.le (by linarith [hγ.2])
  have result := h roots (ratesRoots_roundTrip realRates).1 ⟨hA0, hA1, hC0, hC1, hB1, hB0, hD1, hD0⟩
  rw [show rootRates q roots = rates from hroundtrip] at result
  have heval : atRates (complexRates rates) = MvPolynomial.eval x := by
    unfold atRates
    congr 1
    funext i
    fin_cases i <;> first | exact hxy 0 | exact hxy 1 | exact hxy 2 | exact hxy 3
  rwa [heval] at result

theorem rationalTransfer_of_liftedAgreement {N d : ℕ} (p : FinitePartition N d)
    {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (s : Fin d → ℂ)
    (hlift : ∀ R, physicalRoots q R → oscillatorConvergenceDomain R →
      let word := blockTiltWord (blockSize p.k) s
      let unweighted := List.replicate N (0 : ℂ)
      Summable (liftedAbsoluteSlice q R word) ∧
      Summable (liftedAbsoluteSlice q R unweighted) ∧
      liftedMatrixElement q R unweighted ≠ 0 ∧
      continuedTransferRatio (N := N) q (complexRates (rootRates q R)) p.k s =
        liftedMatrixElement q R word / liftedMatrixElement q R unweighted) :
    RationalTransfer p q s := by
  let P := heightNumeratorPolynomial (N := N) (q : ℂ) p.k s
  let Q := normalizerPolynomial N (q : ℂ)
  refine ⟨P, Q, fun R => atRates_heightNumeratorPolynomial _ R _ _,
    fun R => atRates_normalizerPolynomial _ _ R,
    fun R hR => normalizerPolynomial_eval_ne_zero hR, hlift, ?_⟩
  intro P' Q' hQ' h'
  apply mul_right_cancel₀ hQ'
  apply eq_of_atRates_eq_on_oscillatorChamber hq hq1
  intro R phys chamber
  let rates := complexRates (rootRates q R)
  by_cases hz : atRates rates Q' = 0
  · simp only [map_mul, show atRates (complexRates (rootRates q R)) Q' = 0 from hz, mul_zero]
  · have hQ0 : atRates rates Q ≠ 0 := normalizerPolynomial_eval_ne_zero (rootRates_physical phys)
    have hquot : atRates rates P / atRates rates Q =
        liftedMatrixElement q R (blockTiltWord (blockSize p.k) s) /
          liftedMatrixElement q R (List.replicate N 0) := by
      dsimp only [P, Q]
      rw [atRates_heightNumeratorPolynomial, atRates_normalizerPolynomial]
      exact (hlift R phys chamber).2.2.2
    have hcross := (div_eq_div_iff hQ0 hz).mp (hquot.trans (h' R phys chamber hz).symm)
    simp only [map_mul]
    exact congrArg (· * atRates rates Q') hcross

private theorem tendsto_atRates_of_rates {I : Type*} {F : Filter I}
    {rates : I → BoundaryRates ℝ} {R : BoundaryRates ℝ}
    (ha : Tendsto (fun i => (rates i).α) F (𝓝 R.α))
    (hb : Tendsto (fun i => (rates i).β) F (𝓝 R.β))
    (hg : Tendsto (fun i => (rates i).γ) F (𝓝 R.γ))
    (hd : Tendsto (fun i => (rates i).δ) F (𝓝 R.δ)) (P : RatePoly) :
    Tendsto (fun i => atRates (complexRates (rates i)) P) F (𝓝 (atRates (complexRates R) P)) := by
  let v (S : BoundaryRates ℝ) : Fin 4 → ℂ := ![(S.α : ℂ), S.β, S.γ, S.δ]
  have hV : Tendsto (fun i => v (rates i)) F (𝓝 (v R)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    fin_cases j <;> first
    | exact (Complex.continuous_ofReal.tendsto _).comp ha
    | exact (Complex.continuous_ofReal.tendsto _).comp hb
    | exact (Complex.continuous_ofReal.tendsto _).comp hg
    | exact (Complex.continuous_ofReal.tendsto _).comp hd
  exact (MvPolynomial.continuous_eval P).tendsto (v R) |>.comp hV

theorem tendsto_asepMass_of_rates {I : Type*} {F : Filter I} {N : ℕ} {q : ℝ}
    {rates : I → BoundaryRates ℝ} {R : BoundaryRates ℝ} (hR : physicalRates q R)
    (ha : Tendsto (fun i => (rates i).α) F (𝓝 R.α))
    (hb : Tendsto (fun i => (rates i).β) F (𝓝 R.β))
    (hg : Tendsto (fun i => (rates i).γ) F (𝓝 R.γ))
    (hd : Tendsto (fun i => (rates i).δ) F (𝓝 R.δ)) (τ : Configuration N) :
    Tendsto (fun i => (asepMass q (rates i) τ : ℂ)) F (𝓝 (asepMass q R τ : ℂ)) := by
  have hNum := tendsto_atRates_of_rates ha hb hg hd (treeWeightPolynomial (q : ℂ) τ)
  have hDen := tendsto_atRates_of_rates ha hb hg hd (normalizerPolynomial N (q : ℂ))
  have h := hNum.div hDen (normalizerPolynomial_eval_ne_zero hR)
  change Tendsto
    (fun i => atRates (complexRates (rates i)) (treeWeightPolynomial (q : ℂ) τ) /
      atRates (complexRates (rates i)) (normalizerPolynomial N (q : ℂ)))
    F (𝓝 (atRates (complexRates R) (treeWeightPolynomial (q : ℂ) τ) /
      atRates (complexRates R) (normalizerPolynomial N (q : ℂ)))) at h
  simpa only [atRates_treeWeightPolynomial, atRates_normalizerPolynomial,
    ofReal_asepMass] using h

end KPZJT
