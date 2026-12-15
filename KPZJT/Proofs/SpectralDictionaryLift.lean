module

public import KPZJT.Defs.SpectralDictionary
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

public section

open Set Function Topology
open scoped Topology

namespace KPZJT

private theorem exists_exp_lift (f : C(ℂ, ℂ)) (hf : ∀ z, f z ≠ 0)
    (z w : ℂ) (hw : Complex.exp w = f z) :
    ∃ F : C(ℂ, ℂ), F z = w ∧ ∀ y, Complex.exp (F y) = f y := by
  let _ : SimplyConnectedSpace ℂ := SimplyConnectedSpace.ofContractible ℂ
  let f₀ : C(ℂ, {z : ℂ // z ≠ 0}) := ⟨fun z => ⟨f z, hf z⟩,
    f.continuous.subtype_mk _⟩
  obtain ⟨F, ⟨hFz, hF⟩, _⟩ :=
    Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f₀ z w (Subtype.ext hw)
  exact ⟨F, hFz, fun y => congrArg Subtype.val (congrFun hF y)⟩

private theorem exp_lifts_unique (F G : C(ℂ, ℂ)) (z : ℂ) (hz : F z = G z)
    (h : ∀ y, Complex.exp (F y) = Complex.exp (G y)) : F = G := by
  let _ : SimplyConnectedSpace ℂ := SimplyConnectedSpace.ofContractible ℂ
  let f₀ : C(ℂ, {z : ℂ // z ≠ 0}) := ⟨fun y => ⟨Complex.exp (F y), Complex.exp_ne_zero _⟩,
    (Complex.continuous_exp.comp F.continuous).subtype_mk _⟩
  obtain ⟨H, _, hH⟩ :=
    Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f₀ z (F z) rfl
  exact (hH F ⟨rfl, rfl⟩).trans (hH G ⟨hz.symm, funext fun y => Subtype.ext (h y).symm⟩).symm

theorem exists_homeomorph_exp_lift (e : ℂ ≃ₜ ℂ) (he : e 0 = 0) :
    ∃ E : ℂ ≃ₜ ℂ, ∀ z, Complex.exp (E z) = e (Complex.exp z) := by
  have h₁ (z : ℂ) : e (Complex.exp z) ≠ 0 :=
    fun h => Complex.exp_ne_zero z (e.injective (h.trans he.symm))
  let f : C(ℂ, ℂ) := ⟨fun z => e (Complex.exp z), e.continuous.comp Complex.continuous_exp⟩
  let g : C(ℂ, ℂ) := ⟨fun z => e.symm (Complex.exp z), e.symm.continuous.comp Complex.continuous_exp⟩
  have h₂ (z : ℂ) : g z ≠ 0 := by
    intro hz
    have h := congrArg e hz
    simp [g, he] at h
  let w := Complex.log (f 0)
  have hw : Complex.exp w = f 0 := Complex.exp_log (h₁ 0)
  obtain ⟨F, hF0, hF⟩ := exists_exp_lift f h₁ 0 w hw
  have hg : Complex.exp 0 = g w := by
    change Complex.exp 0 = e.symm (Complex.exp w)
    rw [hw]
    exact (e.symm_apply_apply _).symm
  obtain ⟨G, hGw, hG⟩ := exists_exp_lift g h₂ w 0 hg
  have hGF : G.comp F = ContinuousMap.id ℂ := by
    apply exp_lifts_unique _ _ 0
    · simp [hF0, hGw]
    · intro z
      change Complex.exp (G (F z)) = Complex.exp z
      rw [hG]
      change e.symm (Complex.exp (F z)) = Complex.exp z
      rw [hF]
      exact e.symm_apply_apply _
  have hFG : F.comp G = ContinuousMap.id ℂ := by
    apply exp_lifts_unique _ _ w
    · simp [hF0, hGw]
    · intro z
      change Complex.exp (F (G z)) = Complex.exp z
      rw [hF]
      change e (Complex.exp (G z)) = Complex.exp z
      rw [hG]
      exact e.apply_symm_apply _
  let E : ℂ ≃ₜ ℂ :=
    { toFun := F
      invFun := G
      left_inv := fun z => congrArg (fun H : C(ℂ, ℂ) => H z) hGF
      right_inv := fun z => congrArg (fun H : C(ℂ, ℂ) => H z) hFG
      continuous_toFun := F.continuous
      continuous_invFun := G.continuous }
  exact ⟨E, hF⟩

private noncomputable def expPeriod : ℂ := (2 : ℂ)*(Real.pi : ℂ)*Complex.I

private theorem expPeriod_ne_zero : expPeriod ≠ 0 := by
  unfold expPeriod
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private theorem exp_add_intPeriod (z : ℂ) (k : ℤ) :
    Complex.exp (z + (k : ℂ)*expPeriod) = Complex.exp z :=
  Complex.exp_eq_exp_iff_exists_int.mpr ⟨k, rfl⟩

private theorem exp_lift_period (e E : ℂ ≃ₜ ℂ) (hE : ∀ z, Complex.exp (E z) = e (Complex.exp z)) :
    (∀ z, E (z+expPeriod) = E z+expPeriod) ∨ (∀ z, E (z+expPeriod) = E z-expPeriod) := by
  have hl : Complex.exp (E expPeriod) = Complex.exp (E 0) := by
    rw [hE, hE]
    exact congrArg e (by simpa using exp_add_intPeriod 0 1)
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hl
  change E expPeriod = E 0+(k : ℂ)*expPeriod at hk
  let F : C(ℂ, ℂ) := ⟨fun z => E (z+expPeriod),
    E.continuous.comp (continuous_id.add continuous_const)⟩
  let G : C(ℂ, ℂ) := ⟨fun z => E z+(k : ℂ)*expPeriod,
    E.continuous.add continuous_const⟩
  have hStep (z : ℂ) : E (z+expPeriod) = E z+(k : ℂ)*expPeriod := by
    have heq : F = G := by
      apply exp_lifts_unique _ _ 0
      · simpa [F, G] using hk
      · intro y
        change Complex.exp (E (y+expPeriod)) = Complex.exp (E y+(k : ℂ)*expPeriod)
        rw [exp_add_intPeriod, hE, hE]
        exact congrArg e (by simpa using exp_add_intPeriod y 1)
    exact congrArg (fun H : C(ℂ, ℂ) => H z) heq
  have hAll (j : ℤ) : E ((j : ℂ)*expPeriod) = E 0+((j*k : ℤ) : ℂ)*expPeriod := by
    induction j using Int.induction_on with
    | zero => simp
    | succ j hj =>
      push_cast at hj ⊢
      rw [add_mul, one_mul, hStep, hj]
      ring
    | pred j hj =>
      push_cast at hj ⊢
      have hs := hStep (-(j : ℂ)*expPeriod-expPeriod)
      rw [sub_add_cancel, hj] at hs
      rw [sub_mul, one_mul]
      linear_combination -hs
  let z := E.symm (E 0+expPeriod)
  have hz : E z = E 0+expPeriod := E.apply_symm_apply _
  have hzExp : Complex.exp z = Complex.exp 0 := by
    apply e.injective
    rw [← hE, ← hE, hz]
    simpa using exp_add_intPeriod (E 0) 1
  obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.mp hzExp
  have hj' : z = (j : ℂ)*expPeriod := by simpa [expPeriod] using hj
  have hjk : ((j*k : ℤ) : ℂ) * expPeriod = 1 * expPeriod := by
    simpa only [one_mul] using add_left_cancel ((hAll j).symm.trans (hj' ▸ hz))
  have hjk' : j*k = 1 := by
    exact_mod_cast (mul_right_cancel₀ expPeriod_ne_zero hjk)
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (by simpa only [mul_comm] using hjk') with h | h
  · exact Or.inl fun z => by simpa [h] using hStep z
  · exact Or.inr fun z => by simpa [h, sub_eq_add_neg] using hStep z

private theorem norm_dictionaryExp (eps : ℝ) (w : ℂ) :
    ‖dictionaryExp eps w‖ = Real.exp (eps * w.re / 2) := by
  rw [dictionaryExp, Complex.norm_exp, Complex.div_ofNat_re, Complex.mul_re]
  simp

set_option maxHeartbeats 800000 in
theorem liftedJordanSides_of_homeomorph {eps : ℝ} (he : 0 < eps) (e : ℂ ≃ₜ ℂ)
    (h₀ : e 0 = 0) :
    LiftedJordanSides eps (e '' Metric.sphere 0 1) (e '' Metric.ball 0 1)
      ((e '' Metric.sphere 0 1) ∪ (e '' Metric.ball 0 1))ᶜ := by
  obtain ⟨E, hE⟩ := exists_homeomorph_exp_lift e h₀
  let a : ℂ := (eps : ℂ)/2
  have ha : a ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr he.ne') two_ne_zero
  let S : ℂ ≃ₜ ℂ :=
    { toFun := fun z => a*z
      invFun := fun z => a⁻¹*z
      left_inv := fun z => by simp [ha]
      right_inv := fun z => by simp [ha]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  let T := S.trans (E.trans S.symm)
  have hT (z : ℂ) : S (T z) = E (S z) := by simp [T]
  have hChart (z : ℂ) : dictionaryExp eps z = Complex.exp (S z) := by
    change Complex.exp ((eps : ℂ)*z/2) = Complex.exp (((eps : ℂ)/2)*z)
    congr 1
    ring
  have hComm (z : ℂ) : dictionaryExp eps (T z) = e (dictionaryExp eps z) := by
    rw [hChart, hT, hE, hChart]
  have hpre (Z : Set ℂ) :
      dictionaryExp eps ⁻¹' (e '' Z) = T '' (dictionaryExp eps ⁻¹' Z) := by
    ext z
    constructor
    · rintro ⟨a, ha, heq⟩
      refine ⟨T.symm z, ?_, T.apply_symm_apply z⟩
      have h := (hComm (T.symm z)).symm
      rw [T.apply_symm_apply, ← heq] at h
      change dictionaryExp eps (T.symm z) ∈ Z
      rwa [e.injective h]
    · rintro ⟨a, ha, rfl⟩
      exact ⟨dictionaryExp eps a, ha, (hComm a).symm⟩
  have hball : dictionaryExp eps ⁻¹' Metric.ball 0 1 = {z : ℂ | z.re < 0} := by
    ext z
    simp only [mem_preimage, Metric.mem_ball, dist_zero_right, norm_dictionaryExp,
      Real.exp_lt_one_iff, mem_ofPred_eq]
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), zero_mul, ← mul_zero eps,
      mul_lt_mul_iff_right₀ he]
    simp
  have hsphere : dictionaryExp eps ⁻¹' Metric.sphere 0 1 = {z : ℂ | z.re = 0} := by
    ext z
    simp [norm_dictionaryExp, Real.exp_eq_one_iff, he.ne']
  have hext : ((e '' Metric.sphere 0 1) ∪ (e '' Metric.ball 0 1))ᶜ =
      e '' {z : ℂ | 1 < ‖z‖} := by
    rw [← image_union, ← e.image_compl]
    congr 1
    ext z
    simp [dist_zero_right]
  have hExterior : dictionaryExp eps ⁻¹' {z : ℂ | 1 < ‖z‖} = {z : ℂ | 0 < z.re} := by
    ext z
    simp only [mem_preimage, mem_ofPred_eq, norm_dictionaryExp, Real.one_lt_exp_iff]
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), zero_mul, ← mul_zero eps,
      mul_lt_mul_iff_right₀ he]
    simp
  let c : ℝ := 4*Real.pi/eps
  let P : ℂ := (c : ℂ)*Complex.I
  have hc : 0 < c := by dsimp [c]; positivity
  have hP : P = (4*(Real.pi : ℂ)/eps)*Complex.I := by
    dsimp [c, P]
    push_cast
    rfl
  have hSp (z : ℂ) : S (z+P) = S z+expPeriod := by
    change a*(z+P) = a*z+expPeriod
    rw [mul_add, hP]
    congr 1
    dsimp [a, expPeriod]
    field_simp [Complex.ofReal_ne_zero.mpr he.ne']
    ring
  have hSp' (z : ℂ) : S (z-P) = S z-expPeriod := by
    have h := hSp (z-P)
    rw [sub_add_cancel] at h
    exact eq_sub_of_add_eq h.symm
  let A := fun t : ℝ => P * (t : ℂ)
  have hAc : Continuous A := Complex.continuous_ofReal.const_mul P
  have hAi : Injective A := fun x y hxy =>
    Complex.ofReal_inj.mp (mul_left_cancel₀
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') Complex.I_ne_zero) hxy)
  have hArange : range A = {z : ℂ | z.re = 0} := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      simp [A, P, Complex.mul_re, Complex.mul_im]
    · intro hz
      refine ⟨z.im/c, ?_⟩
      apply Complex.ext
      · simpa [A, P, Complex.mul_re, Complex.mul_im] using hz.symm
      · simp [A, P, Complex.mul_re, Complex.mul_im, mul_div_cancel₀ _ hc.ne']
  have hAplus (t : ℝ) : A (t+1) = A t+P := by simp [A, mul_add]
  have hAminus (t : ℝ) : A (-(t+1)) = A (-t)-P := by
    simp [A]
    ring
  have hTimage : range (T ∘ A) = dictionaryExp eps ⁻¹' (e '' Metric.sphere 0 1) := by
    rw [range_comp, hArange, hpre, hsphere]
  have hDis : Disjoint (e '' Metric.ball (0 : ℂ) 1) (e '' Metric.sphere 0 1) := by
    refine Set.disjoint_left.mpr fun z ⟨x, hx, hxe⟩ ⟨y, hy, hye⟩ => ?_
    have hxy := e.injective (hxe.trans hye.symm)
    exact not_lt_of_ge ((mem_sphere_zero_iff_norm.mp hy).symm.le) (by simpa [hxy] using hx)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases exp_lift_period e E hE with hp | hn
    · refine ⟨T ∘ A, T.continuous.comp hAc, T.injective.comp hAi, hTimage, ?_⟩
      intro t
      rw [← hP]
      change T (A (t+1)) = T (A t)+P
      apply S.injective
      rw [hAplus, hT, hSp, hp, hSp, hT]
    · refine ⟨fun t => T (A (-t)), T.continuous.comp (hAc.comp continuous_neg), ?_, ?_, ?_⟩
      · intro x y hxy
        have := hAi (T.injective hxy)
        linarith
      · rw [← hTimage]
        ext z
        exact ⟨fun ⟨t, ht⟩ => ⟨-t, ht⟩, fun ⟨t, ht⟩ => ⟨-t, by simpa using ht⟩⟩
      · intro t
        rw [← hP]
        change T (A (-(t+1))) = T (A (-t))+P
        rw [hAminus]
        apply S.injective
        rw [hT, hSp', hSp, hT]
        have h := hn (S (A (-t))-expPeriod)
        rw [sub_add_cancel] at h
        exact eq_add_of_sub_eq h.symm
  · rw [← preimage_union]
    ext z
    simp only [mem_union, mem_preimage, mem_compl_iff]
    by_cases hz : dictionaryExp eps z ∈ e '' Metric.ball 0 1
    · simp [hz, Set.disjoint_left.mp hDis hz]
    · simp [hz]
  · exact Set.disjoint_left.mpr fun z hz hz' => hz' (Or.inr hz)
  · rw [hpre, hball]
    exact ((convex_halfSpace_re_lt 0).isConnected ⟨-1, by simp⟩).image T T.continuous.continuousOn
  · rw [hext, hpre, hExterior]
    exact ((convex_halfSpace_re_gt 0).isConnected ⟨1, by simp⟩).image T T.continuous.continuousOn
  · have hOpen : IsOpen (e '' Metric.ball (0 : ℂ) 1) := e.isOpenMap _ Metric.isOpen_ball
    have hZero : 0 ∈ e '' Metric.ball (0 : ℂ) 1 := ⟨0, Metric.mem_ball_self (by norm_num), h₀⟩
    obtain ⟨ρ, hρ, hρS⟩ := Metric.isOpen_iff.mp hOpen 0 hZero
    refine ⟨2 * Real.log ρ / eps, fun z hz => hρS ?_⟩
    rw [Metric.mem_ball, dist_zero_right, norm_dictionaryExp, ← Real.exp_log hρ, Real.exp_lt_exp]
    have h := (lt_div_iff₀ he).mp (show z.re < 2*Real.log ρ/eps from hz)
    linarith
  · have hBounded := ((isCompact_closedBall (0 : ℂ) 1).image e.continuous).isBounded
    obtain ⟨M, hM⟩ := hBounded.exists_norm_le
    let R := max M 0+1
    have hR : 0 < R := by dsimp [R]; positivity
    refine ⟨2 * Real.log R / eps, fun z hz hz' => ?_⟩
    obtain ⟨y, hy', hyz⟩ : dictionaryExp eps z ∈ e '' Metric.closedBall (0 : ℂ) 1 := by
      rcases hz' with ⟨y, hy, hyz⟩ | ⟨y, hy, hyz⟩
      · exact ⟨y, Metric.sphere_subset_closedBall hy, hyz⟩
      · exact ⟨y, Metric.ball_subset_closedBall hy, hyz⟩
    have hNorm : R < ‖dictionaryExp eps z‖ := by
      rw [norm_dictionaryExp, ← Real.exp_log hR, Real.exp_lt_exp]
      have h := (div_lt_iff₀ he).mp (show 2*Real.log R/eps < z.re from hz)
      linarith
    have hle := hM (e y) ⟨y, hy', rfl⟩
    rw [hyz] at hle
    exact (not_lt_of_ge (le_max_left M 0)) (by dsimp [R] at hNorm; linarith)

end KPZJT
