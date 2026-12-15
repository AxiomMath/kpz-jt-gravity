import KPZJT.Proofs.RobinSeries
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KPZJT.Robin

variable {L t T : ℝ}

theorem join_sum (hL : 0 < L) (a b : ℝ) (ht : 0 < t) (x i y : U) :
    HasSum (fun n => join i (N L) (term L a b n) t x y)
      (join i (N L) (K L a b) t x y) := by
  simp_rw [join_eq ht]
  obtain ⟨C,hC,hg⟩ := term_decay hL ht a b
  obtain ⟨A,hA,ha⟩ := (good_N hL).bound t ht
  let D n := A * (C * (1/2)^n * coeffG L)
  have hd : Summable D := ((geom.mul_left C).mul_right (coeffG L)).mul_left A
  refine hasSum_integral_of_dominated_convergence (fun n r => D n * beta r)
    (fun n => node_meas (regular_N hL) (good_term hL a b n).reg ht i x y) ?_
    (ae_of_all _ (fun r => hd.mul_right (beta r))) ?_ ?_
  · intro n
    filter_upwards [aeR] with r hr
    have hs := sub_frac ht hr
    have hu := mul_pos ht hr.1
    have h' := hg n _ hu (by linarith) i y
    replace h' := h'.trans (mul_le_mul_of_nonneg_left (gauss_bound hL hu _) (by positivity))
    rw [← mul_div_assoc] at h'
    rw [node,norm_mul,norm_mul,Real.norm_of_nonneg ht.le]
    unfold D
    rw [← frac_prod ht hr]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (ha _ hs (by linarith) _ _) h'
      (norm_nonneg _) (by positivity)) ht.le
  · simp_rw [tsum_mul_right]
    exact beta_int.const_mul _
  filter_upwards [aeR] with r hr
  exact ((term_sum hL a b (mul_pos ht hr.1) i y).hasSum.mul_left _).mul_left _

theorem duhamel (hL : 0 < L) (a b : ℝ) (ht : 0 < t) (x y : U) :
    K L a b t x y = N L t x y +
      wall (slope L a) (slope L b) (N L) (K L a b) t x y := by
  have hj (i : U) := join_sum hL a b ht x i y
  have hs := ((hj 0).mul_left (slope L a)).add ((hj 1).mul_left (slope L b))
  rw [K,(term_sum hL a b ht x y).tsum_eq_zero_add,term_zero]
  congr 1
  refine Eq.trans (tsum_congr ?_) hs.tsum_eq
  exact fun n => term_step hL a b n (good_term hL a b n) ht x y

theorem K_diff (hL : 0 < L) (hT : 0 < T) (a b : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ t, 0 < t → t ≤ T → ∀ x y : U,
      ‖K L a b t x y - N L t x y‖ ≤ D * Real.sqrt t * gauss L t (x-y) := by
  obtain ⟨C,hC,h⟩ := K_dom hL hT a b
  let D := cost L T (slope L a) (slope L b) * C * (∫ r, beta r ∂dR)
  refine ⟨|D| + 1,by positivity,fun t ht htT x y => ?_⟩
  rw [duhamel hL a b ht,add_sub_cancel_left]
  have hb (r : ℝ) (_ : r ∈ Ioo (0:ℝ) 1) :
      Real.sqrt t * beta r * C ≤ (Real.sqrt t * C) * beta r := le_of_eq (by ring)
  refine (wall_bound hL ht htT h (beta_int.const_mul (Real.sqrt t*C)) hb _ _ x y).trans ?_
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_right _ (gauss_pos hL ht _).le
  apply le_trans _ (mul_le_mul_of_nonneg_right (by linarith [le_abs_self D] : D ≤ |D| + 1)
    (Real.sqrt_nonneg _))
  unfold D
  exact le_of_eq (by ring)

theorem K_small_pos (hL : 0 < L) (a b : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ → ∀ x y, 0 < K L a b t x y := by
  obtain ⟨D,hD,h⟩ := K_diff hL zero_lt_one a b
  refine ⟨min 1 ((1/(2*D))^2),by positivity,fun t ht htδ x y => ?_⟩
  obtain ⟨h1,h2⟩ := le_min_iff.mp htδ
  have hd : D * Real.sqrt t < 1 := by
    have h3 := (Real.sqrt_le_iff.mpr ⟨by positivity,h2⟩ : Real.sqrt t ≤ 1/(2*D))
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h3 hD.le)
    field_simp
    norm_num
  have hp := gauss_pos hL ht ((x:ℝ)-y)
  have h3 := (h t ht h1 x y).trans_lt (mul_lt_of_lt_one_left hp hd)
  rw [Real.norm_eq_abs,abs_lt] at h3
  linarith [(N_compare hL ht h1 x y).1]

end KPZJT.Robin
