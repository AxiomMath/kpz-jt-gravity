module

public import KPZJT.Proofs.SpectralBoundaryEdges
public import KPZJT.Proofs.SpectralBoundary
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

public section

open Set Filter Finset
open scoped Topology BigOperators

namespace KPZJT

private theorem realProduct_cast {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (a : ℝ) :
    ((∏' i : ℕ, (1-a*q^i) : ℝ) : ℂ) = qPochhammer q (a : ℂ) := by
  have h : Multipliable (fun i : ℕ => 1-a*q^i) := by
    apply multipliable_one_sub_of_summable
    simpa only [norm_mul, norm_pow, Real.norm_of_nonneg hq.le] using
      (summable_geometric_of_lt_one hq.le hq₁).mul_left ‖a‖
  symm
  apply HasProd.tprod_eq (f := fun i : ℕ => 1-(a : ℂ)*(q : ℂ)^i)
  refine (h.hasProd.map Complex.ofRealHom Complex.continuous_ofReal).congr_fun ?_
  intro j
  change 1-(a : ℂ)*(q : ℂ)^j = ((1-a*q^j : ℝ) : ℂ)
  push_cast
  rfl

private theorem qPow_sub_multipliable {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    {k : ℕ → ℕ} (hk : Function.Injective k) :
    Multipliable (fun j => 1-q^k j) := by
  apply multipliable_one_sub_of_summable
  simpa only [norm_pow, Real.norm_of_nonneg hq.le, Function.comp_def] using
    (summable_geometric_of_lt_one hq.le hq₁).comp_injective hk

private theorem realProduct_q_pos {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    0 < ∏' i : ℕ, (1-q^(i+1)) := by
  have h := qPow_sub_multipliable hq hq₁ Nat.succ_injective
  have hn := ge_of_tendsto h.hasProd.tendsto_prod_nat
    (.of_forall fun n => (qFactorial_pos hq.le hq₁ n).le)
  have hz : (∏' i : ℕ, (1-q^(i+1))) ≠ 0 := by
    apply tprod_one_add_ne_zero_of_summable (f := fun i : ℕ => -q^(i+1))
    · simpa only [← sub_eq_add_neg] using fun i : ℕ =>
        (sub_pos.mpr (pow_lt_one₀ hq.le hq₁ (Nat.succ_ne_zero i))).ne'
    · simpa only [norm_neg, norm_pow, Real.norm_of_nonneg hq.le, Function.comp_def, Nat.succ_eq_add_one] using
        (summable_geometric_of_lt_one hq.le hq₁).comp_injective Nat.succ_injective
  exact hn.lt_of_ne hz.symm

private theorem qPochhammer_q_re_pos {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    0 < (qPochhammer q q).re := by
  rw [← realProduct_cast hq hq₁ q, Complex.ofReal_re]
  simpa only [← pow_succ'] using realProduct_q_pos hq hq₁

private theorem qPochhammer_q_mul_negative_q {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    qPochhammer q q * qPochhammer q (-((q : ℝ) : ℂ)) = qPochhammer (q^2) (q^2 : ℝ) := by
  have h1 := (qPochhammer_product_and_zeros hq hq₁ q).1
  have h2 := (qPochhammer_product_and_zeros hq hq₁ (-((q : ℝ) : ℂ))).1
  unfold qPochhammer
  rw [← h1.tprod_mul h2]
  apply tprod_congr
  intro j
  rw [Complex.ofReal_pow, ← pow_mul, mul_comm 2 j, pow_mul]
  ring

private theorem qPochhammer_neg_one {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    qPochhammer q (-1) = 2 * qPochhammer q (-((q : ℝ) : ℂ)) := by
  let f := fun k : ℕ => 1 - (-1 : ℂ) * (q : ℂ)^k
  have h : Multipliable (fun k : ℕ => f (k+1)) := by
    refine (qPochhammer_product_and_zeros hq hq₁ (-((q : ℝ) : ℂ))).1.congr ?_
    intro j
    dsimp only [f]
    rw [pow_succ']
    ring
  change ∏' j, f j = _
  rw [tprod_eq_zero_mul' h]
  have hf : f 0 = 2 := by simp [f]; norm_num
  rw [hf]
  congr 1
  apply tprod_congr
  intro j
  dsimp only [f]
  rw [pow_succ']
  ring

private theorem qProduct_relation {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    (1-q)*(qPochhammer (q^2) (q^2 : ℝ)).re^2 ≤ (qPochhammer q q).re := by
  let f := fun i : ℕ => 1-q^(i+1)
  let E := ∏' i : ℕ, f (2*i+1)
  let O := ∏' i : ℕ, f (2*i)
  have hP : (qPochhammer q q).re = ∏' i : ℕ, f i := by
    rw [← realProduct_cast hq hq₁ q, Complex.ofReal_re]
    simp only [f, pow_succ']
  have hq2 : 0 < q^2 := pow_pos hq _
  have hq₂ : q^2 < 1 := pow_lt_one₀ hq.le hq₁ (by decide)
  have hE : (qPochhammer (q^2) (q^2 : ℝ)).re = E := by
    rw [← realProduct_cast hq2 hq₂ _, Complex.ofReal_re]
    apply tprod_congr
    intro i
    dsimp only [f]
    rw [← pow_succ', ← pow_mul]
    congr 2
  have hEven : Multipliable (fun i : ℕ => f (2*i)) :=
    qPow_sub_multipliable hq hq₁ (by intro a b h; dsimp at h; omega)
  have hOdd : Multipliable (fun i : ℕ => f (2*i+1)) :=
    qPow_sub_multipliable hq hq₁ (by intro a b h; dsimp at h; omega)
  have hshift : Multipliable (fun i : ℕ => f (2*(i+1))) :=
    qPow_sub_multipliable hq hq₁ (by intro a b h; dsimp at h; omega)
  have hO : O = (1-q)*∏' i : ℕ, f (2*(i+1)) := by
    change (∏' i : ℕ, (fun j : ℕ => f (2*j)) i) = _
    rw [tprod_eq_zero_mul' hshift]
    simp [f]
  have hEO : E ≤ ∏' i : ℕ, f (2*(i+1)) := by
    apply le_of_tendsto_of_tendsto' hOdd.hasProd.tendsto_prod_nat hshift.hasProd.tendsto_prod_nat
    intro n
    refine Finset.prod_le_prod₀ (fun a _ => sub_nonneg.mpr (pow_le_one₀ hq.le hq₁.le)) fun a _ => ?_
    apply sub_le_sub_left
    apply pow_le_pow_of_le_one hq.le hq₁.le
    omega
  have hEpos : 0 < E := hE ▸ qPochhammer_q_re_pos hq2 hq₂
  rw [hP, ← tprod_even_mul_odd hEven hOdd, hE]
  change (1-q)*E^2 ≤ O * E
  rw [hO]
  rw [pow_two, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hEO hEpos.le)
    (sub_nonneg.mpr hq₁.le)

private theorem norm_boundaryBaseProduct_le {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    Real.sqrt (qPochhammer q q).re * ‖qPochhammer q (-1)‖ ≤ 2 / Real.sqrt (1-q) := by
  let P := (qPochhammer q q).re
  let E := (qPochhammer (q^2) (q^2 : ℝ)).re
  have hP : 0 < P := qPochhammer_q_re_pos hq hq₁
  have hE : 0 < E := qPochhammer_q_re_pos (pow_pos hq _) (pow_lt_one₀ hq.le hq₁ (by decide))
  have hQ : qPochhammer q q = (P : ℂ) := by
    rw [← realProduct_cast hq hq₁ q]
    congr 1
    simp only [P, ← realProduct_cast hq hq₁ q, Complex.ofReal_re]
  have hQ₂ : qPochhammer (q^2) (q^2 : ℝ) = (E : ℂ) := by
    have hq2 : 0 < q^2 := pow_pos hq _
    have hq2' : q^2 < 1 := pow_lt_one₀ hq.le hq₁ (by decide)
    rw [← realProduct_cast hq2 hq2' _]
    congr 1
    simp only [E, ← realProduct_cast hq2 hq2' _, Complex.ofReal_re]
  have hProd := qPochhammer_q_mul_negative_q hq hq₁
  rw [hQ, hQ₂] at hProd
  have hNeg : qPochhammer q (-((q : ℝ) : ℂ)) = ((E/P : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.mpr hP.ne'), mul_comm]
    exact hProd
  rw [qPochhammer_neg_one hq hq₁, hNeg, norm_mul, Complex.norm_two, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg hE.le hP.le)]
  change Real.sqrt P * (2*(E/P)) ≤ 2 / Real.sqrt (1-q)
  have hs := Real.sqrt_le_sqrt (qProduct_relation hq hq₁)
  change Real.sqrt ((1-q)*E^2) ≤ Real.sqrt P at hs
  rw [Real.sqrt_mul (sub_nonneg.mpr hq₁.le), Real.sqrt_sq hE.le] at hs
  have hp := Real.sqrt_pos.mpr hP
  have hq' := Real.sqrt_pos.mpr (sub_pos.mpr hq₁)
  have hEq : Real.sqrt P * (2*(E/P)) = 2*E/Real.sqrt P := by
    field_simp [hP.ne', hp.ne']
    rw [Real.sq_sqrt hP.le]
  rw [hEq]
  apply (div_le_div_iff₀ hp hq').mpr
  linarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ (2 : ℝ) by norm_num)]

theorem boundaryOmega_ne_zero {eps : ℝ} (he : 0 < eps) (x y : ℝ) :
    boundaryOmega eps x y ≠ 0 := by
  have hq : 0 < Real.exp (-eps) := Real.exp_pos _
  have hq₁ : Real.exp (-eps) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he)
  apply div_ne_zero _ (boundary_qPochhammer_negative_ne_zero he (y-x))
  apply Complex.ofReal_ne_zero.mpr
  exact div_ne_zero (Real.rpow_pos_of_pos hq _).ne'
    (Real.sqrt_pos.mpr (qPochhammer_q_re_pos hq hq₁)).ne'

private theorem softEdge_q_inv_le {eps : ℝ} (he : 0 < eps) (he₁ : eps ≤ 1) (x : ℝ) :
    ((Real.exp (-eps))^(x*(softEdge eps : ℝ)))⁻¹ ≤ eps ^ (-(2 * |x|)) := by
  let s := 2 * eps⁻¹ * Real.log eps⁻¹
  have hlog : 0 ≤ Real.log eps⁻¹ := Real.log_nonneg
    ((one_le_inv₀ he).mpr he₁)
  have hfloor : (softEdge eps : ℝ) ≤ s := Int.floor_le s
  have hm : 0 ≤ (softEdge eps : ℝ) := by
    exact_mod_cast Int.floor_nonneg.mpr
      (show 0 ≤ 2*eps⁻¹*Real.log eps⁻¹ from by positivity)
  have hs : eps*s = 2 * Real.log eps⁻¹ := by
    dsimp [s]
    field_simp
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_neg,
    Real.rpow_def_of_pos he]
  apply Real.exp_le_exp.mpr
  rw [Real.log_inv] at hs
  calc
    _ = x * (eps*(softEdge eps : ℝ)) := by ring
    _ ≤ |x| * (eps*(softEdge eps : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_abs_self x) (by positivity)
    _ ≤ |x| * (eps*s) := by gcongr
    _ = _ := by rw [hs]; ring

/-- The inverse normalization grows at most polynomially in the inverse mesh. -/
theorem norm_boundaryOmega_inv_growth (x y : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ eps : ℝ, 0 < eps → eps ≤ 1 →
      ‖(boundaryOmega eps x y)⁻¹‖ ≤ C * eps ^ (-(2 * |x|+1)) := by
  obtain ⟨D, hD, hneg⟩ := norm_qPochhammer_negative_le_scaled (y-x)
  refine ⟨4*D, by positivity, fun eps he he₁ => ?_⟩
  let q := Real.exp (-eps)
  let a := q^(x*(softEdge eps : ℝ))
  let P := Real.sqrt (qPochhammer q q).re
  have hq : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he)
  have ha : 0 < a := Real.rpow_pos_of_pos hq _
  have hP : 0 < P := Real.sqrt_pos.mpr (qPochhammer_q_re_pos hq hq₁)
  have hbase := norm_boundaryBaseProduct_le hq hq₁
  have hc : 0 < 1-q := sub_pos.mpr hq₁
  have hs : 1-q ≤ Real.sqrt (1-q) := by
    refine (Real.le_sqrt hc.le hc.le).mpr ?_
    nlinarith [mul_nonneg hc.le hq.le]
  have hmesh : 2 / Real.sqrt (1-q) ≤ 4 / eps := by
    calc
      _ ≤ 2/(1-q) := div_le_div_of_nonneg_left (by norm_num) hc hs
      _ ≤ 2/(eps/(1+eps)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (boundary_one_sub_exp_neg_lower he)
      _ ≤ _ := by
        rw [div_div_eq_mul_div]
        apply (div_le_div_iff_of_pos_right he).mpr
        linarith
  have hN := hneg eps he he₁
  change ‖qPochhammer q (-((q^(y-x) : ℝ) : ℂ))‖ ≤ D * ‖qPochhammer q (-1)‖ at hN
  unfold boundaryOmega
  change ‖((((a/P : ℝ) : ℂ) / qPochhammer q (-((q^(y-x) : ℝ) : ℂ)))⁻¹)‖ ≤ _
  rw [inv_div, norm_div, Complex.norm_real, Real.norm_of_nonneg (div_nonneg ha.le hP.le),
    div_div_eq_mul_div, div_eq_mul_inv]
  calc
    _ ≤ (D * ‖qPochhammer q (-1)‖ * P) * eps ^ (-(2 * |x|)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right hN hP.le)
        (softEdge_q_inv_le he he₁ x) (by positivity) (by positivity)
    _ ≤ (D*(4/eps))*eps ^ (-(2 * |x|)) := by
      rw [mul_assoc D, mul_comm ‖qPochhammer q (-1)‖]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbase.trans hmesh) hD.le)
        (Real.rpow_nonneg he.le _)
    _ = _ := by
      rw [show -(2 * |x|+1) = -1 + -(2 * |x|) by ring, Real.rpow_add he, Real.rpow_neg_one]
      ring

end KPZJT
