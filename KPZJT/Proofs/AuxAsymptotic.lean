import KPZJT.Proofs.AuxMixture
import KPZJT.Proofs.FiniteWalkMass
noncomputable section
open Filter Set
open scoped Topology BigOperators
namespace KPZJT.Aux

variable {q : ℝ} {R : BoundaryRoots} {w : List Bool → ℝ}


variable {L u v r s : ℝ}

theorem scaled_fan (hL : 0 < L) (hu : 0 < u+v) (hr : 0 < r) (hs : 0 < s)
    {N : ℕ} (hN : 0 < N) : Fan (qN L N) (scaledRoots L N u v r s) := by
  have h := scaledRoots_physical (u := u) (v := v) hL hN hr hs
  refine ⟨h,?_⟩
  have hq : 0 < qN L N := Real.exp_pos _
  change (qN L N)^v * (qN L N)^u < 1
  rw [← Real.rpow_add hq,add_comm]
  exact Real.rpow_lt_one hq.le h.2.1 hu

theorem mesh_error (hL : 0 < L) (N : ℕ) :
    1 / (((N:ℝ)+1)*(1-qN L (N+1))) ≤
      epsilonN L (N+1) * (1+epsilonN L (N+1))/(2*L) := by
  let e := epsilonN L (N+1)
  have he : 0 < e := by unfold e epsilonN; positivity
  have hq : 0 < 1-qN L (N+1) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos he))
  have hE : e ≤ (1+e)*(1-qN L (N+1)) := by
    have H : (1+e)*qN L (N+1) ≤ 1 := by
      change (1+e)*Real.exp (-e) ≤ 1
      rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos e),add_comm]
      exact Real.add_one_le_exp e
    linarith
  have hsq : e^2*((N:ℝ)+1) = 4*L := by
    unfold e epsilonN
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    push_cast
    field_simp
    <;> ring
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  change 1*(2*L) ≤ e*(1+e)*(((N:ℝ)+1)*(1-qN L (N+1)))
  calc
    _ ≤ e^2*((N:ℝ)+1) := by nlinarith [mul_nonneg (sq_nonneg e) (Nat.cast_nonneg (α:=ℝ) N)]
    _ = (e*((N:ℝ)+1))*e := by ring
    _ ≤ (e*((N:ℝ)+1))*((1+e)*(1-qN L (N+1))) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by ring

theorem ratio_tendsto (hL : 0 < L) {R : ℕ → BoundaryRoots} {W : ℕ → List Bool → ℝ}
    (hW : ∀ N, Word (qN L (N+1)) (R N) (W N))
    (ha : Tendsto (fun N => avg01 (qN L (N+1)) (R N) N) atTop (𝓝 (1/4))) :
    Tendsto (fun N => Z (W N) (N+2) / Z (W N) (N+1)) atTop (𝓝 4) := by
  have he : Tendsto (fun N => epsilonN L (N+1)) atTop (𝓝 0) :=
    (epsilonN_tendsto_zero L).comp (tendsto_add_atTop_nat 1)
  have hd : Tendsto (fun N => Z (W N) (N+1) / Z (W N) (N+2) - avg01 (qN L (N+1)) (R N) N)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have ht := (he.mul (he.const_add 1)).div_const (2*L)
    rw [zero_mul,zero_div] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => abs_nonneg _) (fun N => ?_)
    simp only [Function.comp_apply,(hW N).avg]
    refine le_trans ?_ (mesh_error hL N)
    have hq := sub_pos.mpr (hW N).fan.phys.2.1
    rw [abs_div,abs_of_pos (by positivity : 0 < ((N:ℝ)+1)*(1-qN L (N+1)))]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1 := site_range (hW N).fan (0 : Fin (N+2))
    have h2 := site_range (hW N).fan (Fin.last (N+1))
    exact abs_sub_le_iff.mpr ⟨by linarith [h1.2,h2.1],by linarith [h1.1,h2.2]⟩
  have ht := (hd.add ha).inv₀ (by norm_num)
  norm_num only [sub_add_cancel,zero_add,inv_div,one_div,inv_inv] at ht
  exact ht

theorem tv_bound_tendsto {F : ℕ → ℝ} {x : ℝ} {R : ℕ → BoundaryRoots}
    {W : ℕ → List Bool → ℝ}
    (hL : 0 < L) (hW : ∀ N, Word (qN L (N+1)) (R N) (W N))
    (ha : Tendsto (fun N => avg01 (qN L (N+1)) (R N) N) atTop (𝓝 (1/4)))
    (h0 : ∀ N, 0 ≤ F N)
    (hb : ∀ N, F N ≤ 2*((1+(qN L (N+1))^x)^2 - (qN L (N+1))^x *
      (Z (W N) (N+2) / Z (W N) (N+1)))) :
    Tendsto F atTop (𝓝 0) := by
  have hx := ((qN_tendsto_one L).comp (tendsto_add_atTop_nat 1)).rpow_const (p:=x) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hx
  have ht := ((((hx.const_add 1).pow 2).sub (hx.mul (ratio_tendsto hL hW ha))).const_mul 2)
  norm_num only [show (2:ℝ)*((1+1)^2-1*4) = 0 by norm_num] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht h0 hb

end KPZJT.Aux

