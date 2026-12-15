import KPZJT.Proofs.FiniteAWContour
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
import TauCeti.Analysis.Contour.Winding.Number.Reparam

open Set Filter MeasureTheory
open scoped Topology Interval BigOperators

namespace KPZJT

noncomputable def awUnitParam (x : ℝ) : ℂ := circleMap 0 1 (2 * Real.pi * x)

noncomputable def awUnitCircleFamily (r : ℕ) : AWFamily r where
  γ _ _ := awUnitParam
  pieces _ := 1
  knots _ := ![0,1]
  knot_first _ := rfl
  knot_last _ := rfl
  knot_order _ := by
    rw [Fin.strictMono_iff_lt_succ]
    intro j
    fin_cases j
    exact zero_lt_one

theorem awUnitParam_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n awUnitParam :=
  (contDiff_circleMap 0 1).comp (contDiff_const.mul contDiff_id)

theorem awUnitParam_norm (x : ℝ) : ‖awUnitParam x‖ = 1 := by
  simp [awUnitParam, norm_circleMap_zero]

theorem awUnitParam_closed : awUnitParam 0 = awUnitParam 1 := by
  simpa [awUnitParam] using ((periodic_circleMap 0 1) 0).symm

theorem awTrace_unitCircleFamily {r : ℕ} (i : Fin r) (p : Fin i.val → ℝ) :
    awTrace (awUnitCircleFamily r) i p = Metric.sphere (0 : ℂ) 1 := by
  ext z
  constructor
  · rintro ⟨θ, _, rfl⟩
    simpa only [Metric.mem_sphere, dist_zero_right, awUnitCircleFamily] using awUnitParam_norm θ
  · intro h
    have hnorm : ‖z‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using h
    let a := if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi
    have ha : a ∈ Icc (0 : ℝ) (2 * Real.pi) := by
      have hu := Complex.arg_le_pi z
      have hl := Complex.neg_pi_lt_arg z
      unfold a
      split_ifs with hnon
      · exact ⟨hnon, by linarith [Real.pi_pos]⟩
      · exact ⟨by linarith [Real.pi_pos], by linarith⟩
    have haz : circleMap 0 1 a = z := by
      unfold a
      split_ifs
      · simpa only [hnorm] using circleMap_zero_norm_arg z
      · rw [(periodic_circleMap 0 1) z.arg]
        simpa only [hnorm] using circleMap_zero_norm_arg z
    have hp := Real.two_pi_pos
    refine ⟨a / (2 * Real.pi), ⟨div_nonneg ha.1 hp.le, (div_le_one₀ hp).mpr ha.2⟩, ?_⟩
    change awUnitParam _ = z
    simpa only [awUnitParam, ← mul_div_assoc, mul_div_cancel_left₀ a hp.ne'] using haz

theorem awUnitParam_injOn : InjOn awUnitParam (Ico (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hp := Real.two_pi_pos
  have hmaps (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) : 2 * Real.pi * x ∈ Ico (0 : ℝ) (2 * Real.pi) :=
    ⟨mul_nonneg hp.le hx.1, by simpa only [mul_one] using mul_lt_mul_of_pos_left hx.2 hp⟩
  have hi := injOn_circleMap_of_abs_sub_le' (c := 0) (R := 1) one_ne_zero
    (show 2 * Real.pi - 0 ≤ 2 * Real.pi by simp)
  exact (mul_left_cancel₀ hp.ne') (hi (hmaps x hx) (hmaps y hy) hxy)

private theorem awUnitParam_deriv (x : ℝ) :
    deriv awUnitParam x =
      (2 * Real.pi) • (circleMap 0 1 (2 * Real.pi * x) * Complex.I) := by
  unfold awUnitParam
  have h := (hasDerivAt_circleMap 0 1 (2 * Real.pi * x)).scomp x
    ((hasDerivAt_id x).const_mul (2 * Real.pi))
  simpa only [Function.comp_def, zero_sub, sub_zero, one_mul, mul_one,
    mul_comm (circleMap 0 1 _) Complex.I]
    using h.deriv

private theorem awUnitParam_deriv_norm (x : ℝ) : ‖deriv awUnitParam x‖ = 2 * Real.pi := by
  simp [awUnitParam_deriv, norm_circleMap_zero, Real.norm_of_nonneg Real.pi_pos.le]

theorem awUnitCircleFamily_sliceIntegral {r : ℕ} (i : Fin r) (p : Fin i.val → ℝ)
    (f : ℂ → ℂ) :
    (∫ θ in Icc (0 : ℝ) 1, awDerivative (awUnitCircleFamily r) i p θ *
      f ((awUnitCircleFamily r).γ i p θ)) = circleIntegral f 0 1 := by
  rw [aw_sliceIntegral_eq_intervalIntegral, circleIntegral]
  change (∫ θ in (0 : ℝ)..1, deriv awUnitParam θ • f (awUnitParam θ)) = _
  let g (x : ℝ) := deriv (circleMap 0 1) x • f (circleMap 0 1 x)
  have he (θ : ℝ) : deriv awUnitParam θ • f (awUnitParam θ) = (2 * Real.pi) • g (2 * Real.pi * θ) := by
    simp only [awUnitParam_deriv, g, deriv_circleMap, awUnitParam]
    rw [← smul_assoc]
  simp_rw [he, intervalIntegral.integral_smul]
  simpa only [mul_zero, mul_one] using
    intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) g (2 * Real.pi)

private theorem awDerivative_unitCircleFamily {r : ℕ} (i : Fin r) (p : Fin i.val → ℝ) (θ : ℝ) :
    awDerivative (awUnitCircleFamily r) i p θ =
      if θ ∈ Ioo (0 : ℝ) 1 then deriv awUnitParam θ else 0 := by
  classical
  change (∑ j : Fin 1, _) = _
  rw [Fin.sum_univ_one]
  change (if θ ∈ Ioo (0 : ℝ) 1 then derivWithin awUnitParam (Icc 0 1) θ else 0) =
    if θ ∈ Ioo (0 : ℝ) 1 then deriv awUnitParam θ else 0
  by_cases hθ : θ ∈ Ioo (0 : ℝ) 1
  · simp only [ite_eq_left hθ]
    exact derivWithin_of_mem_nhds (Filter.mem_of_superset (Ioo_mem_nhds hθ.1 hθ.2) Ioo_subset_Icc_self)
  · simp only [ite_eq_right hθ]

theorem awUnit_trace_winding {r : ℕ} (i : Fin r) (p : Fin i.val → ℝ) {z : ℂ}
    (hz : ‖z‖ ≠ 1) :
    awWinding (awUnitCircleFamily r) i p z = if ‖z‖ < 1 then 1 else 0 := by
  have hoff : z ∉ awTrace (awUnitCircleFamily r) i p := by
    simpa only [awTrace_unitCircleFamily, Metric.mem_sphere, dist_zero_right] using hz
  have hpw : TauCeti.IsPiecewiseC1On awUnitParam 0 1 :=
    .of_contDiffOn awUnitParam_contDiff.contDiffOn
  rw [awWinding_eq_tauCeti_of_piecewise (awUnitCircleFamily r) i p hpw hoff]
  have hc : Continuous (deriv (circleMap (0 : ℂ) 1)) :=
    (contDiff_circleMap 0 1 (n := 1)).continuous_deriv le_rfl
  have hwind := TauCeti.Contour.windingNumber_comp_mul_add
    (γ := circleMap 0 1) (a := 0) (b := 1) (r := 2 * Real.pi) (s := 0) (z₀ := z)
    (fun u _ => differentiable_circleMap _ _ u) hc.continuousOn
    (fun u _ he => hz (by simp [← he, norm_circleMap_zero]))
  simp only [mul_zero, add_zero, mul_one, Function.comp_def] at hwind
  change TauCeti.Contour.windingNumber awUnitParam 0 1 z = _
  rw [show awUnitParam = fun u => circleMap 0 1 (2 * Real.pi * u) from rfl, hwind]
  by_cases h : ‖z‖ < 1
  · rw [ite_eq_left h]
    apply TauCeti.Contour.windingNumber_circleMap_eq_one_of_dist_lt
    simpa only [dist_zero_right] using h
  · rw [ite_eq_right h]
    apply TauCeti.Contour.windingNumber_circleMap_eq_zero_of_lt_dist zero_le_one
    simpa only [dist_zero_right] using (not_lt.mp h).lt_of_ne hz.symm

theorem norm_le_of_mem_qPoleString {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {a z : ℂ} (hz : z ∈ qPoleString q a) : ‖z‖ ≤ ‖a‖ := by
  by_cases h : q = 0
  · have hza : z = a := by simpa [qPoleString, h] using hz
    simp [hza]
  · rw [qPoleString, ite_eq_right h] at hz
    obtain ⟨k, rfl⟩ := hz
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (by
      simpa [Real.norm_of_nonneg hq] using hq₁.le))

theorem awUnitCircleFamily_admissible {d : ℕ} {q : ℝ} {R : BoundaryRoots}
    {t : Fin (d+1) → ℂ} (hq : 0 ≤ q) (hq₁ : q < 1) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hQ : ∀ i p, inUnitCube p → ∀ j,
      ‖awQuartet R t (awUnitCircleFamily (d+1)) i p j‖ ≤ ρ)
    (hAvoid : ∀ i w, w ∈ awAvoidance q t i → ‖w‖ ≤ ρ ∨ ρ⁻¹ ≤ ‖w‖) :
    AWAdmissible q R t (awUnitCircleFamily (d+1)) := by
  have hInside (i : Fin (d+1)) (p : Fin i.val → ℝ) (hp : inUnitCube p)
      (w : ℂ) (hw : w ∈ awInteriorStrings q (awQuartet R t (awUnitCircleFamily (d+1)) i p)) :
      ‖w‖ ≤ ρ := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp hw
    exact (norm_le_of_mem_qPoleString hq hq₁ hj).trans (hQ i p hp j)
  have hOutside (i : Fin (d+1)) (p : Fin i.val → ℝ) (hp : inUnitCube p)
      (w : ℂ) (hw : w ∈ awExteriorStrings q (awQuartet R t (awUnitCircleFamily (d+1)) i p)) :
      ρ⁻¹ ≤ ‖w‖ := by
    obtain ⟨j,b,⟨hb,hb0⟩,rfl⟩ := mem_iUnion.mp hw
    rw [norm_inv]
    exact inv_anti₀ (norm_pos_iff.mpr hb0) ((norm_le_of_mem_qPoleString hq hq₁ hb).trans (hQ i p hp j))
  have hinv : 1 < ρ⁻¹ := (one_lt_inv₀ hρ₀).mpr hρ₁
  have hDMeas : Measurable (deriv awUnitParam) :=
    (awUnitParam_contDiff (n := 1)).continuous_deriv le_rfl |>.measurable
  refine ⟨?_, ?_, ⟨2 * Real.pi, ?_⟩,
    ⟨Metric.sphere (0 : ℂ) 1, isCompact_sphere _ _, by simp, ?_⟩, ?_, ?_⟩
  · intro i
    exact (awUnitParam_contDiff (n := 1)).continuous.measurable.comp
      (measurable_snd.comp measurable_subtype_coe)
  · intro i
    simp only [awDerivative_unitCircleFamily]
    exact (hDMeas.piecewise measurableSet_Ioo measurable_const).comp
      (measurable_snd.comp measurable_subtype_coe)
  · intro i p hp
    have hbound (θ : ℝ) :
        ‖awDerivative (awUnitCircleFamily (d+1)) i p θ‖ ≤ 2 * Real.pi := by
      rw [awDerivative_unitCircleFamily]
      split_ifs <;> simp [awUnitParam_deriv_norm, Real.two_pi_pos.le]
    calc
      _ ≤ ∫ _ in Icc (0 : ℝ) 1, 2 * Real.pi :=
        integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (integrable_const _)
          (.of_forall hbound)
      _ = _ := by simp
  · intro i p hp
    rw [awTrace_unitCircleFamily]
  · intro i p hp
    refine ⟨(awUnitParam_contDiff (n := 1)).continuous.continuousOn, awUnitParam_closed, awUnitParam_injOn,
      fun _ => awUnitParam_contDiff.contDiffOn, ?_, ?_, ?_, ?_⟩
    · intro z hz
      have hz' : ‖z‖ ≠ 1 := by simpa [awTrace_unitCircleFamily, Metric.mem_sphere, dist_zero_right] using hz
      rw [awUnit_trace_winding i p hz']
      split <;> simp
    · rw [awUnit_trace_winding i p (by simp), ite_eq_left (by simp)]
    · intro z hz
      have hlt := (hInside i p hp z hz).trans_lt hρ₁
      rw [awUnit_trace_winding i p hlt.ne, ite_eq_left hlt]
    · intro z hz
      have hlt := hinv.trans_le (hOutside i p hp z hz)
      rw [awUnit_trace_winding i p hlt.ne', ite_eq_right hlt.not_gt]
  · refine ⟨min (1-ρ) (ρ⁻¹-1), lt_min (sub_pos.mpr hρ₁) (sub_pos.mpr hinv), ?_⟩
    intro i p hp z hz w hw
    have hz' : ‖z‖ = 1 := by
      simpa only [awTrace_unitCircleFamily, Metric.mem_sphere, dist_zero_right] using hz
    have hwr : ‖w‖ ≤ ρ ∨ ρ⁻¹ ≤ ‖w‖ := by
      rcases hw with (hw | hw) | hw
      · exact Or.inl (hInside i p hp w hw)
      · exact Or.inr (hOutside i p hp w hw)
      · exact hAvoid i w hw
    rcases hwr with hsmall | hlarge
    · rw [dist_eq_norm]
      exact (min_le_left _ _).trans ((sub_le_sub_left hsmall 1).trans
        (hz' ▸ norm_sub_norm_le z w))
    · rw [dist_comm, dist_eq_norm]
      exact (min_le_right _ _).trans ((sub_le_sub_right hlarge 1).trans
        (hz' ▸ norm_sub_norm_le w z))

theorem awUnitCircleFamily_admissible_of_chamber {d : ℕ} {q : ℝ}
    {R : BoundaryRoots} {t : Fin (d+1) → ℂ}
    (hq : 0 ≤ q) (hq₁ : q < 1) (ht : ∀ i, t i ≠ 0)
    {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hA : ∀ i, ‖(R.A : ℂ) * t i‖ ≤ ρ) (hB : ∀ i, ‖(R.B : ℂ) * t i‖ ≤ ρ)
    (hC : ‖(R.C : ℂ) / t 0‖ ≤ ρ) (hD : ‖(R.D : ℂ) / t 0‖ ≤ ρ)
    (hκ : ∀ i : Fin d, ‖t i.castSucc / t i.succ‖ ≤ ρ) :
    AWAdmissible q R t (awUnitCircleFamily (d+1)) := by
  apply awUnitCircleFamily_admissible hq hq₁ hρ₀ hρ₁
  · intro i p hp j
    unfold awQuartet
    split_ifs with hi
    · have hi0 : i = 0 := Fin.ext hi
      subst i
      fin_cases j
      exacts [hA 0, hB 0, hC, hD]
    · let k : Fin d := ⟨i.val - 1, by have H := i.isLt; omega⟩
      have hsucc : k.succ = i := Fin.ext (by dsimp [k]; omega)
      have hratio : ‖t k.castSucc / t i‖ ≤ ρ := hsucc ▸ hκ k
      fin_cases j
      · exact hA i
      · exact hB i
      · change ‖t k.castSucc * awUnitParam (p _) / t i‖ ≤ ρ
        rw [← div_mul_eq_mul_div, norm_mul, awUnitParam_norm, mul_one]
        exact hratio
      · change ‖t k.castSucc / (t i * awUnitParam (p _))‖ ≤ ρ
        rw [← div_div, norm_div, awUnitParam_norm, div_one]
        exact hratio
  · intro i w hw
    by_cases hi : i.val < d
    · let j : Fin d := ⟨i.val, hi⟩
      have he : i = j.castSucc := Fin.ext rfl
      rw [he] at hw
      have hi' : (j.castSucc : Fin (d+1)).val < d := j.isLt
      rw [awAvoidance, dite_eq_left hi'] at hw
      let κ := t j.castSucc / t j.succ
      have hκ₀ : κ ≠ 0 := div_ne_zero (ht _) (ht _)
      have hsmall : ‖κ‖ ≤ ρ := hκ j
      have hlarge : ρ⁻¹ ≤ ‖t j.succ / t j.castSucc‖ := by
        rw [← inv_div, norm_inv]
        exact inv_anti₀ (norm_pos_iff.mpr hκ₀) hsmall
      by_cases hzero : q = 0
      · rw [ite_eq_left hzero] at hw
        change w ∈ ({t j.succ / t j.castSucc, -(t j.succ / t j.castSucc), κ, -κ} : Set ℂ) at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact Or.inr hlarge
        · simpa only [norm_neg] using Or.inr hlarge
        · exact Or.inl hsmall
        · simpa only [norm_neg] using Or.inl hsmall
      · rw [ite_eq_right hzero] at hw
        have hrq : 0 < Real.sqrt q := Real.sqrt_pos.2 (hq.lt_of_ne fun he => hzero he.symm)
        have hrq₁ : ‖(Real.sqrt q : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_of_nonneg hrq.le]
          exact (Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using hq₁.le⟩)
        have hpow (n : ℕ) : ‖(Real.sqrt q : ℂ)^n‖ ≤ 1 := by
          rw [norm_pow]
          exact pow_le_one₀ (norm_nonneg _) hrq₁
        have hpowInv (n : ℕ) : 1 ≤ ‖((Real.sqrt q : ℂ)^n)⁻¹‖ := by
          rw [norm_inv]
          have hne : (Real.sqrt q : ℂ)^n ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hrq.ne')
          exact (one_le_inv₀ (norm_pos_iff.mpr hne)).mpr (hpow n)
        have hs (n : ℕ) : ‖κ * (Real.sqrt q : ℂ)^n‖ ≤ ρ := by
          rw [norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (hpow n)).trans hsmall
        have hl (n : ℕ) : ρ⁻¹ ≤ ‖(t j.succ / t j.castSucc) * ((Real.sqrt q : ℂ)^n)⁻¹‖ := by
          rw [norm_mul]
          exact hlarge.trans (le_mul_of_one_le_right (norm_nonneg _) (hpowInv n))
        rcases hw with ((⟨n, rfl⟩ | ⟨w, ⟨n, rfl⟩, rfl⟩) | ⟨n, rfl⟩) | ⟨w, ⟨n, rfl⟩, rfl⟩
        · exact Or.inr (hl n)
        · rw [norm_neg]
          exact Or.inr (hl n)
        · exact Or.inl (hs n)
        · rw [norm_neg]
          exact Or.inl (hs n)
    · simp [awAvoidance, hi] at hw

end KPZJT
