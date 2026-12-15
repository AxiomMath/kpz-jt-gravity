import KPZJT.Proofs.GeometryHartmanWatson
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section

open MeasureTheory Set Filter Asymptotics
open scoped Topology

namespace KPZJT.Geometry

theorem integrable_lengthF {t : ℝ} (ht : 0 < t) (v : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    IntegrableOn (fun r => r^(2*v-1)*Real.exp (-z*r^2)*hartmanWatson r t) (Ioi 0) := by
  refine (integrable_hartmanWatson_rpow ht (2*v-1)).norm.mono' ?_ (ae_of_all _ fun r => ?_)
  · have hm : Measurable (fun r : ℝ => r^(2*v-1)*Real.exp (-z*r^2)) := by fun_prop
    exact (hm.mul (measurable_hartmanWatson t)).aestronglyMeasurable
  · change ‖r^(2*v-1)*Real.exp (-z*r^2)*hartmanWatson r t‖ ≤ ‖r^(2*v-1)*hartmanWatson r t‖
    rw [show r^(2*v-1)*Real.exp (-z*r^2)*hartmanWatson r t =
      Real.exp (-z*r^2) * (r^(2*v-1)*hartmanWatson r t) by ring,
      norm_mul,Real.norm_eq_abs (Real.exp _),abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (by nlinarith [mul_nonneg hz (sq_nonneg r)]))

set_option maxHeartbeats 900000 in
theorem lengthF_expansion_bound {t : ℝ} (ht : 0 < t) (v : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ≥ 0,
      |lengthF v z t - ∑ j ∈ Finset.range (n+1), (-z)^j / (j.factorial : ℝ) * hwMellin (v+j) t|
        ≤ C*z^(n+1) := by
  let M := ∫ r in Ioi (0 : ℝ), ‖r^(2*(v+(n+1:ℕ))-1) * hartmanWatson r t‖
  let C := M / ((n+1).factorial : ℝ)
  have hM : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨C,div_nonneg hM (Nat.cast_nonneg _),?_⟩
  intro z hz
  let c := fun j : ℕ => (-z)^j / (j.factorial : ℝ)
  let p := fun r : ℝ => ∑ j ∈ Finset.range (n+1), c j * (r^(2*(v+j)-1)*hartmanWatson r t)
  let f := fun r : ℝ => r^(2*v-1)*Real.exp (-z*r^2)*hartmanWatson r t
  have hTerm (j : ℕ) : IntegrableOn (fun r => r^(2*(v+j)-1)*hartmanWatson r t) (Ioi 0) :=
    integrable_hartmanWatson_rpow ht (2*(v+j)-1)
  have hp : IntegrableOn p (Ioi 0) := integrable_finsetSum _ (fun j _ => (hTerm j).const_mul (c j))
  have hf : IntegrableOn f (Ioi 0) := integrable_lengthF ht v hz
  have hIntegralPoly : (∫ r in Ioi (0 : ℝ), p r) =
      ∑ j ∈ Finset.range (n+1), c j * hwMellin (v+j) t := by
    dsimp only [p]
    rw [integral_finsetSum _ (fun j _ => (hTerm j).const_mul (c j))]
    apply Finset.sum_congr rfl
    intro j hj
    exact integral_const_mul (c j) _
  have hPow (j : ℕ) {r : ℝ} (hr : 0 < r) :
      r^(2*(v+j)-1) = (r^2)^j * r^(2*v-1) := by
    rw [← Real.rpow_natCast (r^2),← Real.rpow_two,← Real.rpow_mul hr.le,← Real.rpow_add hr]
    congr 1
    ring
  have hPoly {r : ℝ} (hr : 0 < r) : p r =
      (r^(2*v-1) * hartmanWatson r t) *
        ∑ j ∈ Finset.range (n+1), (-(z*r^2))^j / (j.factorial : ℝ) := by
    dsimp only [p]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hPow j hr]
    simp only [c,neg_mul,mul_pow]
    ring
  have hBound : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖f r-p r‖ ≤ (z^(n+1)/((n+1).factorial : ℝ))*‖r^(2*(v+(n+1:ℕ))-1)*hartmanWatson r t‖ := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun r hr => by
      have hr₀ : 0 < r := hr
      have hT := exp_neg_taylor_bound (z*r^2) (mul_nonneg hz (sq_nonneg _)) n
      rw [show f r = (r^(2*v-1)*hartmanWatson r t)*Real.exp (-(z*r^2)) by
        dsimp only [f]; rw [neg_mul]; ring,
        hPoly hr₀,← mul_sub,norm_mul,Real.norm_eq_abs (_ - _)]
      calc
        _ ≤ ‖r^(2*v-1)*hartmanWatson r t‖ * ((z*r^2)^(n+1)/((n+1).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hT (norm_nonneg _)
        _ = _ := by
          rw [hPow (n+1) hr₀,mul_assoc]
          simp only [norm_mul]
          rw [Real.norm_eq_abs ((r^2)^(n+1)),
            abs_of_nonneg (pow_nonneg (sq_nonneg _) _),mul_pow]
          ring
  change |(∫ r in Ioi (0 : ℝ), f r)-∑ j ∈ Finset.range (n+1), c j * hwMellin (v+j) t| ≤ _
  rw [← hIntegralPoly,← integral_sub hf hp,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hI := integral_mono_ae (hf.sub hp).norm ((hTerm (n+1)).norm.const_mul _) hBound
  refine hI.trans_eq ?_
  rw [integral_const_mul]
  dsimp only [C,M]
  ring

theorem lengthDStar_pos {variance : ℝ} (hvar : 0 < variance) : 0 < lengthDStar variance :=
  div_pos (mul_pos (mul_pos hvar (Real.sinh_pos_iff.mpr Real.pi_pos)) (Real.cosh_pos _)) (by positivity)

theorem lengthBStar_pos {variance : ℝ} (hvar : 0 < variance) : 0 < lengthBStar variance :=
  div_pos (by positivity) (mul_pos hvar (Real.sinh_pos_iff.mpr Real.pi_pos))

theorem length_all_orders {L variance : ℝ} (hL : 0 < L) (hvar : 0 < variance) (v : ℝ) (J : ℕ) :
    IsBigO (𝓝[>] 0)
      (fun ℓ => lengthF v (lengthDStar variance * ℓ / Real.pi) (lengthTau L variance) -
        lengthExpansionPolynomial L variance v J ℓ)
      (fun ℓ => ℓ^(J+1)) := by
  have ht : 0 < lengthTau L variance := div_pos (mul_pos hvar hL) (by norm_num)
  obtain ⟨C,hC,hBound⟩ := lengthF_expansion_bound ht v J
  let a := lengthDStar variance / Real.pi
  have ha : 0 < a := div_pos (lengthDStar_pos hvar) Real.pi_pos
  refine Asymptotics.IsBigO.of_bound (C*a^(J+1)) ?_
  filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
  have h₀ : 0 < ℓ := hℓ
  have h := hBound (a*ℓ) (mul_nonneg ha.le h₀.le)
  change ‖lengthF v (lengthDStar variance * ℓ / Real.pi) (lengthTau L variance) -
    lengthExpansionPolynomial L variance v J ℓ‖ ≤ C*a^(J+1)*‖ℓ^(J+1)‖
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg h₀.le _)]
  have hz : lengthDStar variance * ℓ / Real.pi = a*ℓ := by dsimp only [a]; ring
  have hp : lengthExpansionPolynomial L variance v J ℓ =
    ∑ j ∈ Finset.range (J+1), (-(a*ℓ))^j/(j.factorial : ℝ) * hwMellin (v+j) (lengthTau L variance) := by
    unfold lengthExpansionPolynomial
    simp only [neg_mul,neg_div,hz]
  rw [hz,hp]
  rwa [mul_pow,← mul_assoc] at h

theorem tendsto_lengthF_at_zero {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (v : ℝ) :
    Tendsto (fun ℓ => lengthF v (a*ℓ) t) (𝓝[>] 0) (𝓝 (hwMellin v t)) := by
  obtain ⟨C,hC,hBound⟩ := lengthF_expansion_bound ht v 0
  have hT : Tendsto (fun ℓ : ℝ => C*(a*ℓ)) (𝓝[>] 0) (𝓝 0) := by
    have hId : Tendsto (fun ℓ : ℝ => ℓ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero] using (hId.const_mul a).const_mul C
  refine Metric.tendsto_nhds.2 (fun ε hε => ?_)
  filter_upwards [self_mem_nhdsWithin,hT.eventually (gt_mem_nhds hε)] with ℓ hℓ hlt
  have h₀ : 0 < ℓ := hℓ
  have h := hBound (a*ℓ) (mul_nonneg ha h₀.le)
  simp only [Nat.zero_add,Finset.sum_range_one,pow_zero,pow_one,Nat.factorial_zero,
    Nat.cast_one,div_one,one_mul,Nat.cast_zero,add_zero] at h
  exact (show dist (lengthF v (a*ℓ) t) (hwMellin v t) ≤ C*(a*ℓ) by simpa only [Real.dist_eq] using h).trans_lt hlt

set_option maxHeartbeats 900000 in
theorem lengthExpansion_of_pos {L variance : ℝ} (hL : 0 < L) (hvar : 0 < variance)
    (u v : ℝ) (hI : 0 < lengthI u v (lengthTau L variance))
    (hM : 0 < hwMellin v (lengthTau L variance)) : LengthExpansion L variance u v := by
  let t := lengthTau L variance
  let a := lengthDStar variance / Real.pi
  let c := (Real.pi * lengthBStar variance)^(u-v)/(2*lengthI u v t)
  let m := hwMellin v t
  let d := lengthExponentConstant
  let R := fun ℓ => lengthF v (a*ℓ) t
  let P := fun ℓ : ℝ => ℓ^(v-u-1)
  let E := fun ℓ : ℝ => Real.exp (-d/(variance*ℓ))
  have hc : 0 < c := div_pos (Real.rpow_pos_of_pos (mul_pos Real.pi_pos (lengthBStar_pos hvar)) _)
    (mul_pos two_pos hI)
  have ha : 0 ≤ a := div_nonneg (lengthDStar_pos hvar).le Real.pi_pos.le
  have hT : 0 < t := div_pos (mul_pos hvar hL) (by norm_num)
  have hR : Tendsto R (𝓝[>] 0) (𝓝 m) := tendsto_lengthF_at_zero hT ha v
  have hAsym : lengthAsymptoticConstant L variance u v = c*m := by
    unfold lengthAsymptoticConstant
    dsimp only [c,m,t]
    ring
  have hDensity (ℓ : ℝ) (hℓ : 0 < ℓ) : lengthDensity L variance u v ℓ = c*P ℓ*E ℓ*R ℓ := by
    unfold lengthDensity lengthPrefactor
    rw [if_pos hℓ]
    have ha' : lengthDStar variance * ℓ / Real.pi = a*ℓ := by dsimp only [a]; ring
    rw [ha']
  refine ⟨hAsym.symm ▸ mul_pos hc hM,?_,length_all_orders hL hvar v,?_⟩
  · apply isEquivalent_of_tendsto_one
    have hRat : Tendsto (fun ℓ => R ℓ/m) (𝓝[>] 0) (𝓝 1) := by
      simpa only [div_self (show m ≠ 0 from hM.ne')] using hR.div_const m
    apply hRat.congr'
    filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
    change R ℓ/m = lengthDensity L variance u v ℓ /
      (lengthAsymptoticConstant L variance u v * P ℓ * E ℓ)
    rw [hDensity ℓ hℓ,hAsym]
    have h₁ : P ℓ ≠ 0 := (Real.rpow_pos_of_pos hℓ _).ne'
    have h₂ : E ℓ ≠ 0 := (Real.exp_pos _).ne'
    have h₃ : m ≠ 0 := hM.ne'
    field_simp [hc.ne',h₁,h₂,h₃]
  have hId : Tendsto (fun ℓ : ℝ => ℓ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hRLog : Tendsto (fun ℓ => Real.log (R ℓ)) (𝓝[>] 0) (𝓝 (Real.log m)) :=
    (Real.continuousAt_log hM.ne').tendsto.comp hR
  have hMulLog : Tendsto (fun ℓ => ℓ*Real.log ℓ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one,mul_comm] using
      (tendsto_log_mul_rpow_nhdsGT_zero (r := 1) one_pos)
  have hA : Tendsto (fun ℓ => variance*(Real.log c)*ℓ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hId.const_mul (variance * Real.log c)
  have hB : Tendsto (fun ℓ => variance*(v-u-1)*(ℓ*Real.log ℓ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hMulLog.const_mul (variance*(v-u-1))
  have hC : Tendsto (fun ℓ => variance*(ℓ*Real.log (R ℓ))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul,mul_zero] using (hId.mul hRLog).const_mul variance
  have hSum : Tendsto (fun ℓ => variance*(Real.log c)*ℓ + variance*(v-u-1)*(ℓ*Real.log ℓ) +
      variance*(ℓ*Real.log (R ℓ)) - d) (𝓝[>] 0) (𝓝 (-d)) := by
    simpa only [add_zero,zero_sub] using ((hA.add hB).add hC).sub tendsto_const_nhds
  apply hSum.congr'
  filter_upwards [self_mem_nhdsWithin,hR.eventually (lt_mem_nhds hM)] with ℓ hℓ hRℓ
  have h₀ : 0 < ℓ := hℓ
  have hP : 0 < P ℓ := Real.rpow_pos_of_pos h₀ _
  have hE : 0 < E ℓ := Real.exp_pos _
  rw [hDensity ℓ h₀,Real.log_mul (mul_ne_zero (mul_ne_zero hc.ne' hP.ne') hE.ne') hRℓ.ne',
    Real.log_mul (mul_ne_zero hc.ne' hP.ne') hE.ne',Real.log_mul hc.ne' hP.ne']
  simp only [P,E,Real.log_rpow h₀,Real.log_exp]
  have hv : variance*ℓ ≠ 0 := mul_ne_zero hvar.ne' h₀.ne'
  field_simp
  ring

end KPZJT.Geometry
