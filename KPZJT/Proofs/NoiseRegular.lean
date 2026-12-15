import KPZJT.Proofs.NoiseWalsh
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


variable {L T R : ℝ} {r s : U} {Z : Field T}

theorem step_spent (hL : 0 < L) (a b : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ T, 0 < T → T ≤ R → ∀ r s : U, r ≤ s → ∀ x y,
      Spent T (stepMajor L a b T r s x y)
        (C * (Real.sqrt (T*((s:ℝ)-r)) + Real.sqrt (dist x y))) := by
  obtain ⟨A,hA,ha⟩ := energy_bound hL a b hR
  obtain ⟨B,hB,hb⟩ := pair_short hL a b hR
  refine ⟨A+B,by positivity,fun T hT hTR r s hrs x y => ?_⟩
  let d := T*((s:ℝ)-r)
  have hd : 0 ≤ d := mul_nonneg hT.le (sub_nonneg.mpr hrs)
  have h1 : T*((r:ℝ)-0)+d ≤ R := by
    rw [show T*((r:ℝ)-0)+d=T*s by unfold d;ring]
    exact (mul_le_of_le_one_right hT.le s.property.2).trans hTR
  have h2 : d+0 ≤ R := by nlinarith [r.property.1]
  have hx := back_spent (g := energy L a b d x y) hT r.property.1
    (show 0 ≤ A*(Real.sqrt d+Real.sqrt (dist x y)) by positivity)
    (fun hp => ⟨energy_int hL a b hp hd x y,ha _ hp _ hd h1 x y⟩)
  have hy := back_spent (g := pair L a b 0 y y) hT (show (r:ℝ) ≤ s from hrs)
    (show 0 ≤ B*Real.sqrt d by positivity)
    (fun hp => ⟨pair_int hL a b hp le_rfl y y,(hb _ le_rfl _ hp h2 y y).2⟩)
  refine ⟨(hx.add hy).1,(hx.add hy).2.trans ?_⟩
  change _ ≤ (A+B)*(Real.sqrt d + Real.sqrt (dist x y))
  nlinarith [Real.sqrt_nonneg (dist x y)]

theorem walsh_increment (hL : 0 < L) (a b : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ T, 0 < T → T ≤ R → ∀ {Z : Field T} (hZ : Predict Z) (p q : U × U),
      ‖walsh hL a b hZ p - walsh hL a b hZ q‖^2 ≤
        C * ‖Z‖^2 * (Real.sqrt T * Real.sqrt (dist p.1 q.1) + Real.sqrt (dist p.2 q.2)) := by
  obtain ⟨C,hC,h⟩ := step_spent hL a b hR
  let D := boost^2 * ((Real.sqrt L)⁻¹)^2 * C
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨D+1,by positivity,fun T hT hTR Z hZ p q => ?_⟩
  suffices hh : ∀ r s : U, r ≤ s → ∀ x y : U,
      ‖walsh hL a b hZ (r,x) - walsh hL a b hZ (s,y)‖^2 ≤
        (D+1)*‖Z‖^2*(Real.sqrt T*Real.sqrt (dist r s)+Real.sqrt (dist x y)) by
    rcases le_total p.1 q.1 with h|h
    · exact hh _ _ h _ _
    rw [norm_sub_rev,dist_comm p.1,dist_comm p.2]
    exact hh _ _ h _ _
  intro r s hrs x y
  have he := (h T hT hTR r s hrs x y).mul (sq_nonneg ((Real.sqrt L)⁻¹*‖Z‖))
  refine (walsh_diff hL a b hT hZ hZ r s x y he
    (packet_step_major hL a b hT hZ hrs x y)).trans ?_
  rw [dist_comm r,Subtype.dist_eq s r,Real.dist_eq (s:ℝ),abs_of_nonneg (sub_nonneg.mpr (show (r:ℝ) ≤ s from hrs)),
    Real.sqrt_mul hT.le]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show D ≤ D+1 by linarith) (sq_nonneg _)) (by positivity))
  unfold D
  exact le_of_eq (by ring)

theorem walsh_bounds (hL : 0 < L) (a b : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ T, 0 < T → T ≤ R → ∀ {Z : Field T} (hZ : Predict Z) (p q : U × U),
      ‖walsh hL a b hZ p‖^2 ≤ C * ‖Z‖^2 * Real.sqrt T ∧
      ‖walsh hL a b hZ p - walsh hL a b hZ q‖^2 ≤ C * ‖Z‖^2 * Real.sqrt (dist p q) := by
  obtain ⟨C,hC,h⟩ := walsh_increment hL a b hR
  refine ⟨C*(Real.sqrt R+1),by positivity,fun T hT hTR Z hZ p q => ⟨?_,?_⟩⟩
  · have h' := h T hT hTR hZ p (0,p.2)
    simp only [walsh_zero hL a b hT,sub_zero,dist_self,Real.sqrt_zero,add_zero,
      Subtype.dist_eq,show ((0:U):ℝ)=0 from rfl,dist_zero_right,Real.norm_eq_abs,
      abs_of_nonneg p.1.property.1] at h'
    have hd : Real.sqrt (p.1:ℝ) ≤ Real.sqrt R+1 := by
      linarith [Real.sqrt_le_sqrt p.1.property.2,Real.sqrt_one,Real.sqrt_nonneg R]
    apply h'.trans
    convert mul_le_mul_of_nonneg_left hd (show 0 ≤ C*‖Z‖^2*Real.sqrt T by positivity) using 1 <;> ring
  refine (h _ hT hTR hZ p q).trans ?_
  have h1 := Real.sqrt_le_sqrt (show dist p.1 q.1 ≤ dist p q from le_max_left _ _)
  have h2 := Real.sqrt_le_sqrt (show dist p.2 q.2 ≤ dist p q from le_max_right _ _)
  have h3 := add_le_add (mul_le_mul (Real.sqrt_le_sqrt hTR) h1 (by positivity) (by positivity)) h2
  convert mul_le_mul_of_nonneg_left h3 (show 0 ≤ C*‖Z‖^2 by positivity) using 1
  ring

theorem walsh_cont (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (hZ : Predict Z) :
    Continuous (walsh hL a b hZ) := by
  obtain ⟨C,hC,h⟩ := walsh_bounds hL a b hT
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous (fun q => Real.sqrt (C * ‖Z‖^2 * Real.sqrt (dist q p))) := by fun_prop
  have ht := hc.tendsto p
  simp only [dist_self,Real.sqrt_zero,mul_zero] at ht
  exact squeeze_zero (fun q => norm_nonneg _) (fun q =>
    Real.le_sqrt_of_sq_le (h T hT le_rfl hZ q p).2) ht

end KPZJT.Robin
