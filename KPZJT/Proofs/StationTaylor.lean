import KPZJT.Proofs.StationSpread
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}


def approxLog (x : ℝ) := x - x^2/2

theorem approx_small {ε x : ℝ} (hx : |x| ≤ min (1/2) (ε/2)) :
    |Real.log (1+x) - approxLog x| ≤ ε*x^2 := by
  obtain ⟨h1,h2⟩ := le_min_iff.mp hx
  have hh := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg];linarith) 2
  norm_num [Finset.sum_range_succ] at hh
  convert hh.trans (show |x|^3 / (1-|x|) ≤ ε*x^2 from ?_) using 2
  · congr 1
    unfold approxLog
    ring
  rw [div_le_iff₀ (by linarith : 0 < 1-|x|),pow_succ,sq_abs]
  have he : 0 ≤ ε := by linarith [abs_nonneg x]
  nlinarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg x),
    mul_le_mul_of_nonneg_left h1 (show 0 ≤ ε*x^2 by positivity)]

theorem approx_large (x : ℝ) : |approxLog x| ≤ 2*(1+x^32) := by
  refine (abs_sub ..).trans ?_
  rw [abs_div,abs_of_nonneg (sq_nonneg x),abs_of_pos (by norm_num : (0:ℝ)<2)]
  rcases le_total |x| 1 with h|h
  · nlinarith [pow_le_one₀ (abs_nonneg x) h (n := 2),sq_abs x,show 0 ≤ x^32 by positivity]
  have h1 := pow_le_pow_right₀ h (show 2 ≤ 32 by decide)
  rw [sq_abs,Even.pow_abs (by decide : Even 32)] at h1
  nlinarith [sq_abs x]

theorem approx_pair {ε D : ℝ} (hε : 0 < ε) (hd : 0 ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y, |Real.log (1+x)-Real.log (1+y)| ≤ D →
      |(Real.log (1+x)-Real.log (1+y)) - (approxLog x - approxLog y)| ≤
        ε*(x^2+y^2) + K*(x^32+y^32) := by
  let δ := min (1/2) (ε/2)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨(D+4)/δ^32+2,by positivity,fun x y hxy => ?_⟩
  have hx : 0 ≤ x^32 := by positivity
  have hy : 0 ≤ y^32 := by positivity
  by_cases h : |x| ≤ δ ∧ |y| ≤ δ
  · rw [sub_sub_sub_comm]
    exact (abs_sub ..).trans ((add_le_add (approx_small h.1) (approx_small h.2)).trans
      (by rw [mul_add];exact le_add_of_nonneg_right (by positivity)))
  have hu : δ^32 ≤ x^32+y^32 := by
    rcases not_and_or.mp h with h|h
    · have ht := pow_le_pow_left₀ hδ.le (le_of_not_ge h) 32
      rw [Even.pow_abs (by decide : Even 32)] at ht
      linarith
    have ht := pow_le_pow_left₀ hδ.le (le_of_not_ge h) 32
    rw [Even.pow_abs (by decide : Even 32)] at ht
    linarith
  have he := mul_le_mul_of_nonneg_left hu (show 0 ≤ (D+4)/δ^32 by positivity)
  rw [div_mul_cancel₀ _ (by positivity)] at he
  refine (abs_sub ..).trans ((add_le_add hxy ((abs_sub ..).trans
    (add_le_add (approx_large x) (approx_large y)))).trans ?_)
  linarith [show 0 ≤ ε*(x^2+y^2) by positivity]

variable {X Y J : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]

theorem approx_int {A : ℝ} (hx : Integrable X P) (hm : ∫ ω, X ω ∂P = 0)
    (h2 : Integrable (fun ω => X ω ^ 2) P) (he : ∫ ω, X ω ^ 2 ∂P = A) :
    Integrable (fun ω => approxLog (X ω)) P ∧ (∫ ω, approxLog (X ω) ∂P) = -(A/2) := by
  refine ⟨hx.sub (h2.div_const 2),?_⟩
  unfold approxLog
  rw [integral_sub hx (h2.div_const 2),hm,integral_div,he,zero_sub]

theorem approx_est {ε K D A B : ℝ} (hε : 0 < ε) (hK : 0 < K)
    (hk : ∀ x y, |Real.log (1+x)-Real.log (1+y)| ≤ D →
      |(Real.log (1+x)-Real.log (1+y)) - (approxLog x - approxLog y)| ≤
        ε*(x^2+y^2) + K*(x^32+y^32))
    (hj : Integrable J P)
    (he : ∀ᵐ ω ∂P, J ω = Real.log (1+X ω)-Real.log (1+Y ω) ∧ |J ω| ≤ D)
    (hx : Integrable X P ∧ ∫ ω, X ω ∂P = 0) (hy : Integrable Y P ∧ ∫ ω, Y ω ∂P = 0)
    (hx2 : Integrable (fun ω => X ω^2) P ∧ ∫ ω, X ω^2 ∂P = A)
    (hy2 : Integrable (fun ω => Y ω^2) P ∧ ∫ ω, Y ω^2 ∂P = B)
    (hx3 : Integrable (fun ω => X ω^32) P ∧ (∫ ω, X ω^32 ∂P) ≤ C)
    (hy3 : Integrable (fun ω => Y ω^32) P ∧ (∫ ω, Y ω^32 ∂P) ≤ C) :
    |(∫ ω, J ω ∂P) - (B/2 - A/2)| ≤ ε*(A+B) + K*(C+C) := by
  obtain ⟨hi,hh⟩ := approx_int hx.1 hx.2 hx2.1 hx2.2
  obtain ⟨hi',hh'⟩ := approx_int hy.1 hy.2 hy2.1 hy2.2
  have ha := (hx2.1.add hy2.1).const_mul ε
  have hb := (hx3.1.add hy3.1).const_mul K
  rw [show B/2-A/2 = -(A/2) - -(B/2) by ring,← hh,← hh',
    ← integral_sub hi hi',← integral_sub (g := fun ω => approxLog (X ω) - approxLog (Y ω)) hj (hi.sub hi'),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (ha.add hb) ?_).trans ?_
  · filter_upwards [he] with ω hω
    rw [Real.norm_eq_abs,hω.1]
    exact hk _ _ (hω.1 ▸ hω.2)
  simp only [Pi.add_apply] at ha hb ⊢
  rw [integral_add ha hb]
  simp only [Pi.add_apply,integral_const_mul,integral_add hx2.1 hy2.1,
    integral_add hx3.1 hy3.1,hx2.2,hy2.2]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hx3.2 hy3.2) hK.le)

end Station
end KPZJT.Robin
