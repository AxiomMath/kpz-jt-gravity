import KPZJT.Proofs.NoiseRegular
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


variable {L T R t s M C k : ℝ} {Z Y : Field T}

theorem grow_one (k : ℝ) (ht : 0 ≤ t) : 1 ≤ grow k t :=
  Real.one_le_exp_iff.mpr (by positivity)

theorem grow_cost (hk : 0 < k) (hst : s < t) :
    (grow k s)^2 * (t-s)^(-(1/2):ℝ) ≤
    (grow k t)^2 / k * (t-s)^(-(3/4):ℝ) := by
  have hd := sub_pos.mpr hst
  have hm : root4 (k^4) = k := by
    rw [root4,show k^4 = (k^2)^2 by ring,Real.sqrt_sq (by positivity),Real.sqrt_sq hk.le]
  have h := root4_exp (show 0 ≤ k^4*(t-s) by positivity)
  rw [root4_mul (by positivity),hm] at h
  have h1 : k*root4 (t-s) ≤ (grow k (t-s))^2 :=
    h.trans (le_self_pow₀ (grow_one k hd.le) (by decide))
  have h2 : grow k t = grow k s * grow k (t-s) := by
    rw [grow,grow,grow,← Real.exp_add]
    congr 1
    ring
  rw [Real.rpow_neg hd.le,Real.rpow_neg hd.le,← Real.sqrt_eq_rpow,← root_pow hd,h2]
  have h3 := root4_pos hd
  have h4 := Real.sqrt_pos.mpr hd
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (grow k s))]

def smallCost (R : ℝ) := ∫ t, t^(-(3/4):ℝ) ∂dt R

theorem cost_spent (hT : 0 < T) (hTR : T ≤ R) (r : U) :
    Spent T (back T 0 r (fun t => t^(-(3/4):ℝ))) |smallCost R| := by
  apply back_spent hT r.property.1 (abs_nonneg _)
  intro hp
  refine ⟨pow_int (by norm_num) hp,le_trans ?_ (le_abs_self _)⟩
  have ht : T*((r:ℝ)-0) ≤ R := by
    rw [sub_zero]
    exact (mul_le_of_le_one_right hT.le r.property.2).trans hTR
  exact setIntegral_mono_set (pow_int (by norm_num) (hT.trans_le hTR))
    ((aet R).mono fun t h => Real.rpow_nonneg h.1.le _)
    (ae_of_all _ fun _ h => Ioo_subset_Ioo_right ht h)

def Close (k M : ℝ) (Z Y : Field T) :=
  ∀ s y : U, ‖Z (s,y) - Y (s,y)‖ ≤ M * grow k (T*s)

theorem change_cost (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (hZ : Predict Z)
    (hY : Predict Y) (hk : 0 < k) (hc : Close k M Z Y)
    (hC : 0 < C) (h : ∀ t, 0 < t → t ≤ T → ∀ x, ‖pair L a b 0 x x t‖ ≤ C*t^(-(1/2):ℝ))
    (r x : U) :
    ∀ᵐ t, SquareBound (fun i => (packet hL a b hZ r x).hi.data i t -
      (packet hL a b hY r x).hi.data i t)
      ((((Real.sqrt L)⁻¹ * M)^2 * (grow k (T*r))^2 * C/k) *
        back T 0 r (fun t => t^(-(3/4):ℝ)) t) := by
  filter_upwards [ae_avoid r] with t ht
  by_cases hu : t ∈ Ioo (0:ℝ) r
  · have hh := packet_change hL a b hT hZ hY r x hu (hc (clamp t))
    rw [clamp_val (r := r) ⟨hu.1,hu.2.le⟩] at hh
    rw [back_of_mem _ _ hu]
    apply hh.mono
    have hd := mul_pos hT (sub_pos.mpr hu.2)
    have htT := mul_le_of_le_one_right hT.le (show (r:ℝ)-t ≤ 1 by linarith [hu.1,r.property.2])
    have he := (le_abs_self _).trans (h _ hd htT x)
    refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_
    have hg := grow_cost hk (mul_lt_mul_of_pos_left hu.2 hT)
    rw [← mul_sub] at hg
    convert mul_le_mul_of_nonneg_left hg (show 0 ≤ ((Real.sqrt L)⁻¹*M)^2*C by positivity)
      using 1 <;> ring
  have ho : t ∉ cut r := fun H => hu ⟨H.1,lt_of_le_of_ne H.2 ht⟩
  simp only [packet_off hL a b hZ r x ho,packet_off hL a b hY r x ho,
    sub_zero,back_off _ _ hu,mul_zero]
  exact zero_bound

theorem walsh_weight (hL : 0 < L) (a b : ℝ) (hR : 0 < R) :
    ∃ k, 0 < k ∧ ∀ T, 0 < T → T ≤ R → ∀ {Z Y : Field T} (hZ : Predict Z)
      (hY : Predict Y) {M}, 0 ≤ M → Close k M Z Y → ∀ r x : U,
      ‖walsh hL a b hZ (r,x) - walsh hL a b hY (r,x)‖ ≤ (M/2)*grow k (T*r) := by
  obtain ⟨C,hC,h⟩ := pair_bound hL a b hR
  let k := 1+4*boost^2*((Real.sqrt L)⁻¹)^2*C*|smallCost R|
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k,hk,fun T hT hTR Z Y hZ hY M hM hc r x => ?_⟩
  have h1 := change_cost hL a b hT hZ hY hk hc hC
    (fun t ht htT x => h 0 le_rfl _ ht (by linarith) x x) r x
  have h2 := (cost_spent hT hTR r).mul
    (show 0 ≤ ((Real.sqrt L)⁻¹*M)^2 * (grow k (T*r))^2 * C/k by positivity)
  have hg := grow_pos k (T*r)
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  refine (walsh_diff hL a b hT hZ hY r r x x h2 h1).trans ?_
  have h3 : 4*boost^2*((Real.sqrt L)⁻¹)^2*C*|smallCost R| ≤ k := by unfold k;linarith
  rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ hk]
  nlinarith only [mul_le_mul_of_nonneg_right h3 (sq_nonneg (M*grow k (T*r)))]

end KPZJT.Robin
