import KPZJT.Proofs.NoiseVersion
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Net

theorem series {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ} {f : ℕ → Λ → ℝ}
    (hp : ∀ n x, 0 ≤ f n x) (hi : ∀ n, Integrable (f n) μ)
    (hs : Summable (fun n => ∫ x, f n x ∂μ)) :
    (∀ᵐ x ∂μ, Summable (fun n => f n x)) ∧ Integrable (fun x => ∑' n, f n x) μ ∧
      (∫ x, ∑' n, f n x ∂μ) = ∑' n, ∫ x, f n x ∂μ := by
  let F n x := ENNReal.ofReal (f n x)
  have hm (n) : AEMeasurable (F n) μ := (hi n).aemeasurable.ennreal_ofReal
  have he : ∫⁻ x, ∑' n, F n x ∂μ = ENNReal.ofReal (∑' n, ∫ x, f n x ∂μ) := by
    rw [lintegral_tsum hm,ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (hp n)) hs]
    exact tsum_congr fun n => (ofReal_integral_eq_lintegral_ofReal (hi n)
      (ae_of_all _ (hp n))).symm
  have hl : (∫⁻ x, ∑' n, F n x ∂μ) < ∞ := he.trans_lt ENNReal.ofReal_lt_top
  have ha : ∀ᵐ x ∂μ, Summable (fun n => f n x) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hl.ne] with x hx
    simpa only [F,ENNReal.toReal_ofReal (hp _ _)] using ENNReal.summable_toReal hx.ne
  have hnn (x : Λ) : 0 ≤ ∑' n, f n x := tsum_nonneg (fun n => hp n x)
  have hi' : Integrable (fun x => ∑' n, f n x) μ := by
    refine ⟨(AEMeasurable.tsum (fun n => (hi n).aemeasurable)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)).mpr ?_⟩
    exact lt_of_eq_of_lt (lintegral_congr_ae (ha.mono fun x hx =>
      ENNReal.ofReal_tsum_of_nonneg (fun n => hp n x) hx)) hl
  refine ⟨ha,hi', (integral_tsum_of_summable_integral_norm hi ?_).symm⟩
  simpa only [Real.norm_of_nonneg (hp _ _)] using hs

variable {T A : ℝ} {X : Box → H T}

def Increment (X : Box → H T) (A : ℝ) :=
  ∀ p q, Integrable (fun ω => ‖X p ω - X q ω‖^32) (noiseLaw T) ∧
    (∫ ω, ‖X p ω - X q ω‖^32 ∂noiseLaw T) ≤ A * dist p q ^ 6

theorem term_bound (hA : 0 ≤ A) (h : Increment X A) (n : ℕ) (i : Index n) (j : Index (n+1)) :
    Integrable (fun ω => term (read X ω) n i j) (noiseLaw T) ∧
      (∫ ω, term (read X ω) n i j ∂noiseLaw T) ≤ A * (3 * mesh n)^6 := by
  unfold term read
  split_ifs with hd
  · exact ⟨(h _ _).1,(h _ _).2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ dist_nonneg hd 6) hA)⟩
  exact ⟨integrable_zero ..,by rw [integral_zero];positivity⟩

def factor : ℝ := (2^32:ℝ)^2 * 3^6

theorem count_arith (n : ℕ) (A : ℝ) :
    (count n:ℝ) * (Fintype.card (Index n) *
      (Fintype.card (Index (n+1)) * (A * (3 * mesh n)^6))) = factor * A * mesh n := by
  have h : (count (n+1):ℝ) = (count n:ℝ)*2^32 := by
    simp only [count,pow_succ 2 n,mul_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  simp only [Index,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,h,mesh]
  have hn : (0:ℝ) < count n := by exact_mod_cast count_pos n
  unfold factor
  field_simp

theorem moves_bound (hA : 0 ≤ A) (h : Increment X A) (n : ℕ) :
    Integrable (fun ω => moves (read X ω) n) (noiseLaw T) ∧
    (∫ ω, moves (read X ω) n ∂noiseLaw T) ≤ factor * A * mesh n := by
  have hi i := integrable_finsetSum Finset.univ fun j _ => (term_bound hA h n i j).1
  refine ⟨(integrable_finsetSum Finset.univ fun i _ => hi i).const_mul _,?_⟩
  unfold moves
  rw [integral_const_mul,integral_finsetSum _ fun i _ => hi i,← count_arith]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine le_trans (b := ∑ _i : Index n, ∑ _j : Index (n+1), A*(3*mesh n)^6) ?_ ?_
  · apply Finset.sum_le_sum
    intro i hi
    rw [integral_finsetSum _ fun j _ => (term_bound hA h n i j).1]
    exact Finset.sum_le_sum fun j _ => (term_bound hA h n i j).2
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,le_refl]

end Net
end KPZJT.Robin
