import KPZJT.Proofs.MeshConsistency
import KPZJT.Proofs.CellConvergence
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KPZJT.Mesh

variable {e k a : ℝ}

def discount (e k a : ℝ) : H →L[ℂ] H := (1 + a*tick e)⁻¹ • step e k

def resolvent (e k a : ℝ) : H →L[ℂ] H :=
  (tick e / (1 + a*tick e)) • ∑' n : ℕ, discount e k a ^ n

structure Small (e k a : ℝ) : Prop where
  pos : 0 < e
  rate : 2*k^2 < a
  gap : ‖step e k‖ < 1 + ((a+2*k^2)/2)*tick e

theorem eventually_small (ha : 2*k^2 < a) : ∀ᶠ e in 𝓝[>] (0 : ℝ), Small e k a := by
  have h : Tendsto (fun t : ℝ => t⁻¹ * (Real.exp (2*k^2*t)-1)) (𝓝[>] 0) (𝓝 (2*k^2)) := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul (2*k^2)).exp).tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,(h.comp tick_limit).eventually
    (gt_mem_nhds (show 2*k^2 < (a+2*k^2)/2 by linarith))] with e he h1
  refine ⟨he,ha,(step_norm ..).trans_lt ?_⟩
  rw [Function.comp_apply,inv_mul_lt_iff₀ (tick_pos he)] at h1
  linarith

namespace Small
variable (h : Small e k a)
include h

theorem denom : 0 < 1+a*tick e :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ((show 0 ≤ 2*k^2 by positivity).trans h.rate.le)
    (tick_pos h.pos).le)

theorem bound : ‖discount e k a‖ < 1 := by
  rw [discount,norm_smul,Real.norm_of_nonneg (inv_pos.mpr h.denom).le,inv_mul_lt_iff₀ h.denom, mul_one]
  exact h.gap.trans (by nlinarith [mul_pos (sub_pos.mpr h.rate) (tick_pos h.pos)])

theorem neumann (x : H) :
    (1+a*tick e) • (x - discount e k a x) = tick e • (a • x - difference e k x) := by
  rw [difference_apply,discount,smul_apply,smul_sub,smul_sub,
    smul_inv_smul₀ h.denom.ne',smul_inv_smul₀ (tick_pos h.pos).ne']
  module

theorem solve (f : H) : a • resolvent e k a f - difference e k (resolvent e k a f) = f := by
  let U := Units.oneSub _ h.bound
  have hi := DFunLike.congr_fun U.val_inv f
  change ((1 - discount e k a) * (∑' n : ℕ, discount e k a ^ n)) f = (1 : H →L[ℂ] H) f at hi
  rw [mul_apply_eq_comp,sub_apply,one_apply_eq_self,one_apply_eq_self] at hi
  apply (smul_right_injective H (tick_pos h.pos).ne')
  dsimp only
  rw [← h.neumann,resolvent,smul_apply,ContinuousLinearMap.map_smul_of_tower,← smul_sub,hi,smul_smul,
    mul_div_cancel₀ _ h.denom.ne']

theorem recover (x : H) : resolvent e k a (a • x - difference e k x) = x := by
  let U := Units.oneSub _ h.bound
  have hi := DFunLike.congr_fun U.inv_val x
  change ((∑' n : ℕ, discount e k a ^ n) * (1 - discount e k a)) x = (1 : H →L[ℂ] H) x at hi
  rw [mul_apply_eq_comp,sub_apply,one_apply_eq_self] at hi
  rw [resolvent,smul_apply,div_eq_inv_mul,mul_smul,← ContinuousLinearMap.map_smul_of_tower,← h.neumann,
    ContinuousLinearMap.map_smul_of_tower,hi,inv_smul_smul₀ h.denom.ne']

theorem resolvent_bound : ‖resolvent e k a‖ ≤ ((a-2*k^2)/2)⁻¹ := by
  have hp : 0 < (a-2*k^2)/2 := half_pos (sub_pos.mpr h.rate)
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_pos.mpr hp).le
  intro f
  let x := resolvent e k a f
  have hh : (1+a*tick e) • x - step e k x = tick e • f := by
    have he := h.neumann x
    rw [discount,smul_apply,smul_sub,smul_inv_smul₀ h.denom.ne'] at he
    exact he.trans (congrArg (fun y : H => tick e • y) (h.solve f))
  have h1 := norm_sub_norm_le ((1+a*tick e) • x) (step e k x)
  rw [hh,norm_smul,norm_smul,Real.norm_of_nonneg h.denom.le,
    Real.norm_of_nonneg (tick_pos h.pos).le] at h1
  have h2 := ((step e k).le_opNorm x).trans (mul_le_mul_of_nonneg_right h.gap.le (norm_nonneg _))
  change ‖x‖ ≤ _
  rw [le_inv_mul_iff₀ hp]
  apply le_of_mul_le_mul_left _ (tick_pos h.pos)
  linarith

theorem preserve (f : H) (hf : project e f = f) :
    project e (resolvent e k a f) = resolvent e k a f := by
  have hh (x : H) (hx : project e x = x) : project e (discount e k a x) = discount e k a x := by
    have he := project_ae h.pos x
    rw [hx] at he
    rw [discount,smul_apply,ContinuousLinearMap.map_smul_of_tower,project_eq h.pos (step_embed h.pos k he)]
  have hp (n : ℕ) : project e ((discount e k a ^ n) f) = (discount e k a ^ n) f := by
    induction n with
    | zero => simpa using hf
    | succ n ih => rw [pow_succ',mul_apply_eq_comp]; exact hh _ ih
  let A := ContinuousLinearMap.apply ℂ H f
  have hs := summable_geometric_of_norm_lt_one h.bound
  rw [resolvent,smul_apply,ContinuousLinearMap.map_smul_of_tower]
  congr 1
  change project e (A (∑' n : ℕ, discount e k a ^ n)) = A _
  rw [A.map_tsum hs,(project e).map_tsum (hs.mapL A)]
  exact tsum_congr hp

end Small
end KPZJT.Mesh
