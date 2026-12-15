import KPZJT.Defs.FiniteScaling
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import KPZJT.Defs.FiniteSanity
import KPZJT.Proofs.SpectralPairing
import KPZJT.Proofs.FiniteTree

open Set
open scoped BigOperators Topology

namespace KPZJT

@[local fun_prop] private theorem analyticAt_prod_fst
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (z : E × F) :
    AnalyticAt ℂ Prod.fst z := (ContinuousLinearMap.fst ℂ E F).analyticAt z

@[local fun_prop] private theorem analyticAt_prod_snd
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (z : E × F) :
    AnalyticAt ℂ Prod.snd z := (ContinuousLinearMap.snd ℂ E F).analyticAt z

@[local fun_prop] private theorem analyticAt_fin_apply {d : ℕ} (i : Fin d) (z : Fin d → ℂ) :
    AnalyticAt ℂ (fun f : Fin d → ℂ => f i) z :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).analyticAt z

theorem scaledStepTransform_eq_stationaryHeightTransform {L : ℝ} {d : ℕ}
    (p : Partition L d) (N : ℕ) (u v : ℝ) (lam : Fin d → ℂ) :
    scaledStepTransform p N u v lam =
      stationaryHeightTransform (N := N) (qN L N) (scaledRates L N u v 1 1)
        (meshIndex p N) (fun i => -(epsilonN L N / 2 : ℝ) * lam i) := by
  unfold scaledStepTransform stationaryHeightTransform heightObservable
  apply Finset.sum_congr rfl
  intro τ _
  congr 1
  apply congrArg Complex.exp
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [stepHeight, meshIndex, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_intCast]
  ring

theorem scaledStepTransform_eq_scaledTransferRatio {L : ℝ} {d : ℕ}
    (p : Partition L d) (N : ℕ) (u v : ℝ) (lam : Fin d → ℂ) :
    scaledStepTransform p N u v lam = scaledTransferRatio p N u v 1 1 lam := by
  rw [scaledStepTransform_eq_stationaryHeightTransform,
    stationaryHeightTransform_eq_continuedTransferRatio]
  rfl

theorem asepProfileLaw_isProbabilityMeasure {L : ℝ} {N : ℕ} {u v r s : ℝ}
    (hL : 0 < L) (hN : 0 < N) (hr : 0 < r) (hs : 0 < s) :
    MeasureTheory.IsProbabilityMeasure (asepProfileLaw L N u v r s) := by
  have hR : physicalRates (qN L N) (scaledRates L N u v r s) :=
    rootRates_physical (scaledRoots_physical (u := u) (v := v) hL hN hr hs)
  refine ⟨?_⟩
  simp only [asepProfileLaw, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun τ _ => asepMass_nonneg hR τ), sum_asepMass_eq_one hR,
    ENNReal.ofReal_one]

@[local fun_prop] private theorem positiveComplexPow_analyticAt (q : ℝ) (z : ℂ) :
    AnalyticAt ℂ (positiveComplexPow q) z := by
  unfold positiveComplexPow
  fun_prop

theorem regularizedQMellin_analyticAt {q : ℝ}
    (hpoch : AnalyticOnNhd ℂ (qPochhammer q) univ) (hq : qPochhammer q q ≠ 0)
    {m : ℕ} (p : Fin m → ℂ) (z : ℂ) : AnalyticAt ℂ (regularizedQMellin q p) z := by
  unfold regularizedQMellin
  apply AnalyticAt.fun_div
  · apply Finset.analyticAt_fun_sum
    intro j _
    apply AnalyticAt.fun_mul
    · fun_prop
    · exact (hpoch (positiveComplexPow q (z + j + 1)) (mem_univ _)).comp
        (f := fun w : ℂ => positiveComplexPow q (w + j + 1)) (by fun_prop)
  · fun_prop
  · exact mul_ne_zero hq (Complex.exp_ne_zero _)

private theorem asepFiniteNumerator_analyticOnNhd_of_qPochhammer {L : ℝ} {d N : ℕ}
    (p : Partition L d) (hpoch : AnalyticOnNhd ℂ (qPochhammer (qN L N)) univ)
    (hq : qPochhammer (qN L N) (qN L N) ≠ 0) :
    AnalyticOnNhd ℂ (fun z : ℂ × ℂ × (Fin d → ℂ) =>
      asepFiniteNumerator p N z.1 z.2.1 z.2.2) univ := by
  intro z _
  unfold asepFiniteNumerator
  dsimp only
  apply AnalyticAt.fun_div
  · apply AnalyticAt.fun_mul
    · fun_prop
    · apply Finset.analyticAt_fun_sum
      intro ω _
      apply AnalyticAt.fun_mul
      · apply AnalyticAt.fun_mul
        · fun_prop
        · exact (regularizedQMellin_analyticAt hpoch hq (walkPole (qN L N) ω)
              (z.1 + z.2.1)).comp (f := fun w : ℂ × ℂ × (Fin d → ℂ) => w.1 + w.2.1)
              (by fun_prop)
      · fun_prop
  · exact analyticAt_const
  · exact pow_ne_zero _ (by norm_num)

theorem asepFiniteNumerator_analyticOnNhd {L : ℝ} {d N : ℕ}
    (hL : 0 < L) (hN : 0 < N) (p : Partition L d) :
    AnalyticOnNhd ℂ (fun z : ℂ × ℂ × (Fin d → ℂ) =>
      asepFiniteNumerator p N z.1 z.2.1 z.2.2) univ := by
  have hq : 0 < qN L N := Real.exp_pos _
  have hq1 : qN L N < 1 := by
    rw [qN, Real.exp_lt_one_iff]
    have hε : 0 < epsilonN L N := by
      unfold epsilonN
      positivity
    exact neg_lt_zero.mpr hε
  apply asepFiniteNumerator_analyticOnNhd_of_qPochhammer p (qPochhammer_analyticOnNhd hq.le hq1)
  intro hz
  have hc := (qPochhammer_product_and_zeros hq hq1 _).2.mp hz
  rw [qCollision, ite_eq_right hq.ne'] at hc
  obtain ⟨n, hn⟩ := hc
  have hqC : (qN L N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hpow : (qN L N : ℂ) ^ (n + 1) = 1 := by
    rw [pow_succ]
    calc
      _ = (qN L N : ℂ) ^ n * ((qN L N : ℂ) ^ n)⁻¹ := congrArg (_ * ·) hn.symm
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hqC)
  have hpowR : qN L N ^ (n + 1) = 1 := by exact_mod_cast hpow
  exact (pow_lt_one₀ hq.le hq1 n.succ_ne_zero).ne hpowR

end KPZJT
