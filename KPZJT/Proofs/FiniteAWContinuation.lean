import KPZJT.Proofs.FiniteAWParameterIntegral
import KPZJT.Proofs.FiniteAWJointPochhammer
import KPZJT.Proofs.FiniteAWCircleValue
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open Set Filter
open scoped Topology Interval BigOperators

namespace KPZJT

def awSeparatedQuartet (q : ℝ) (a : Fin 4 → ℂ) : Prop :=
  ∀ j k, a j * a k ∉ qCollision q

theorem exists_aw_loop_of_quartet {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) (a : Fin 4 → ℂ)
    (ha : awSeparatedQuartet q a) :
    ∃ L : AWSmoothLoop, L.separates (insert 0 (awInteriorStrings q a))
      (awExteriorStrings q a) ∅ := by
  obtain ⟨L,hL⟩ := exists_aw_quartet_loop (d := 0) hq hq₁ (t := fun _ => 1) (fun _ => one_ne_zero) 0 a ha
  exact ⟨L,by simpa only [awAvoidance, dite_eq_right (not_lt_of_ge (Nat.zero_le _))] using hL⟩

theorem separates_disjoint_strings {q : ℝ} {a : Fin 4 → ℂ} {L : AWSmoothLoop} {V : Set ℂ}
    (hL : L.separates (insert 0 (awInteriorStrings q a)) (awExteriorStrings q a) V) :
    Disjoint L.trace (insert 0 (awInteriorStrings q a ∪ awExteriorStrings q a)) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  apply Set.disjoint_left.mp hL.1 hz
  rcases hz' with h | h | h
  · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)

noncomputable def awContinuedMoment (q : ℝ) (a : Fin 4 → ℂ) (g : ℂ → ℂ) : ℂ := by
  classical
  exact if h : ∃ L : AWSmoothLoop, L.separates (insert 0 (awInteriorStrings q a)) (awExteriorStrings q a) ∅
  then ∫ θ in (0 : ℝ)..1, deriv h.choose.param θ •
    awMomentWeight (qPochhammer q) a g (h.choose.param θ)
  else 0

theorem awContinuedMoment_eq_curveIntegral {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {a : Fin 4 → ℂ} (ha : awSeparatedQuartet q a)
    {g : ℂ → ℂ} (hg : ∀ z : ℂ, z ≠ 0 → AnalyticAt ℂ g z) (hgM : MeromorphicAt g 0)
    {γ : ℝ → ℂ} (hγ : TauCeti.IsPiecewiseC1On γ 0 1) (hclosed : γ 0 = γ 1)
    (hdisj : Disjoint (γ '' Icc 0 1) (insert 0 (awInteriorStrings q a ∪ awExteriorStrings q a)))
    (hIn : ∀ z ∈ insert 0 (awInteriorStrings q a), TauCeti.Contour.windingNumber γ 0 1 z = 1)
    (hOut : ∀ z ∈ awExteriorStrings q a, TauCeti.Contour.windingNumber γ 0 1 z = 0) :
    awContinuedMoment q a g =
      ∫ θ in (0 : ℝ)..1, deriv γ θ • awMomentWeight (qPochhammer q) a g (γ θ) := by
  let hL := exists_aw_loop_of_quartet hq hq₁ a ha
  rw [awContinuedMoment, dite_eq_left hL]
  refine curveIntegrals_awMomentWeight_eq hq hq₁ (.of_contDiffOn hL.choose.smooth.contDiffOn)
    hγ hL.choose.closed hclosed (separates_disjoint_strings hL.choose_spec) hdisj ?_ hg hgM
  intro z hz
  rcases hz with he | hi | he
  · exact (hL.choose_spec.2.1 z (Or.inl he)).trans (hIn z (Or.inl he)).symm
  · exact (hL.choose_spec.2.1 z (Or.inr hi)).trans (hIn z (Or.inr hi)).symm
  · exact (hL.choose_spec.2.2 z he).trans (hOut z he).symm

private def awScaledQuartet (a : Fin 4 → ℂ) (w : ℂ) : Fin 4 → ℂ := fun j => w * a j

private def awScaledRegular (q : ℝ) (a : Fin 4 → ℂ) : Set ℂ :=
  {w | awSeparatedQuartet q (awScaledQuartet a w)}

private theorem awScaledQuartet_continuous (a : Fin 4 → ℂ) : Continuous (awScaledQuartet a) :=
  continuous_pi (fun _ => continuous_id.mul continuous_const)

private theorem isOpen_awScaledRegular {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) (a : Fin 4 → ℂ) :
    IsOpen (awScaledRegular q a) := by
  have hP : Continuous (qPochhammer q) :=
    continuousOn_univ.mp (qPochhammer_analyticOnNhd hq hq₁).continuousOn
  have he : awScaledRegular q a =
      ⋂ j : Fin 4, ⋂ k : Fin 4, (fun w => qPochhammer q ((w*a j)*(w*a k))) ⁻¹' {0}ᶜ := by
    ext w
    simp only [awScaledRegular, awSeparatedQuartet, mem_ofPred_eq, mem_iInter, mem_preimage,
      mem_compl_iff, mem_singleton_iff, awScaledQuartet, qPochhammer_eq_zero_iff_mem_qCollision hq hq₁]
  rw [he]
  exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun k =>
    isOpen_compl_singleton.preimage (hP.comp ((continuous_id.mul continuous_const).mul
      (continuous_id.mul continuous_const)))

private theorem isPreconnected_awScaledRegular {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) (a : Fin 4 → ℂ) :
    IsPreconnected (awScaledRegular q a) := by
  have hcnt : (qCollision q).Countable := by
    unfold qCollision
    split_ifs
    · exact countable_singleton _
    · exact countable_range _
  have he : (awScaledRegular q a)ᶜ =
      ⋃ j : Fin 4, ⋃ k : Fin 4, ⋃ c ∈ qCollision q, {w : ℂ | (w*a j)*(w*a k) = c} := by
    ext w
    simp only [awScaledRegular, awSeparatedQuartet,awScaledQuartet, mem_compl_iff, mem_ofPred_eq,
      mem_iUnion, not_forall, not_not]
    constructor
    · rintro ⟨j,k,h⟩
      exact ⟨j,k,(w*a j)*(w*a k),h,rfl⟩
    · rintro ⟨j,k,c,h,he⟩
      exact ⟨j,k,he ▸ h⟩
  have hcount : (awScaledRegular q a)ᶜ.Countable := by
    rw [he]
    refine countable_iUnion (fun j => countable_iUnion fun k => hcnt.biUnion (fun c hc => ?_))
    have hc₀ : c ≠ 0 := by
      intro hzero
      have h := one_le_re_of_mem_qCollision hq hq₁ hc
      rw [hzero,Complex.zero_re] at h
      exact zero_lt_one.not_ge h
    let S := {w : ℂ | (w*a j)*(w*a k) = c}
    change S.Countable
    by_cases hs : S.Nonempty
    · obtain ⟨x,hx⟩ := hs
      have he (w : ℂ) : (w*a j)*(w*a k) = (w^2)*(a j*a k) := by ring
      have hcoef : a j*a k ≠ 0 := by
        intro h
        exact hc₀ (by simpa [he,h] using hx.symm)
      refine ((finite_singleton (-x)).insert x).countable.mono (fun w hw => ?_)
      have hsq : w^2 = x^2 := by
        apply mul_right_cancel₀ hcoef
        rw [← he, ← he]
        exact hw.trans hx.symm
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    · rw [not_nonempty_iff_eq_empty.mp hs]
      exact countable_empty
  simpa only [compl_compl] using
    (hcount.isConnected_compl_of_one_lt_rank (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)).isPreconnected

private theorem analyticOnNhd_scaled_awContinuedMoment {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (a : Fin 4 → ℂ) {g : ℂ → ℂ} (hg : ∀ z, z ≠ 0 → AnalyticAt ℂ g z)
    (hgM : MeromorphicAt g 0) :
    AnalyticOnNhd ℂ (fun w => awContinuedMoment q (awScaledQuartet a w) g) (awScaledRegular q a) := by
  intro w hw
  obtain ⟨L,hL⟩ := exists_aw_loop_of_quartet hq hq₁ (awScaledQuartet a w) hw
  obtain ⟨W,hW,hwW,δ,hδ,hsep⟩ := L.separates_open_quartets (d := 0) hq hq₁
    (t := fun _ => 1) (fun _ => one_ne_zero) 0 (by
      simpa only [awAvoidance, dite_eq_right (not_lt_of_ge (Nat.zero_le _))] using hL)
  let U := (awScaledQuartet a) ⁻¹' W ∩ awScaledRegular q a
  have hU : IsOpen U := (hW.preimage (awScaledQuartet_continuous a)).inter
    (isOpen_awScaledRegular hq hq₁ a)
  have hwU : w ∈ U := ⟨hwW,hw⟩
  have hsafe (v : ℂ) (hv : v ∈ U) := (hsep _ hv.1).1
  have hdiff := differentiableOn_awScaled_curveIntegral hq hq₁ a L hU hg
    (fun v hv => separates_disjoint_strings (hsafe v hv))
  refine ((hdiff.analyticOnNhd hU) w hwU).congr ?_
  filter_upwards [hU.mem_nhds hwU] with v hv
  have hs := hsafe v hv
  exact (awContinuedMoment_eq_curveIntegral hq hq₁ hv.2 hg hgM
    (.of_contDiffOn L.smooth.contDiffOn) L.closed
    (separates_disjoint_strings hs) hs.2.1 hs.2.2).symm

private theorem awSeparatedQuartet_of_small {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (a : Fin 4 → ℂ) (ha : ∀ j, ‖a j‖ < 1) : awSeparatedQuartet q a := by
  intro j k
  apply (qPochhammer_eq_zero_iff_mem_qCollision hq hq₁ _).not.mp
  apply qPochhammer_ne_zero_small hq hq₁
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (ha k).le).trans_lt (ha j)

private theorem awContinuedMoment_eq_circleIntegral {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (a : Fin 4 → ℂ) (ha : ∀ j, ‖a j‖ < 1) {g : ℂ → ℂ}
    (hg : ∀ z : ℂ, z ≠ 0 → AnalyticAt ℂ g z) (hgM : MeromorphicAt g 0) :
    awContinuedMoment q a g = circleIntegral (awMomentWeight (qPochhammer q) a g) 0 1 := by
  let p : Fin 0 → ℝ := fun j => Fin.elim0 j
  have htrace : awUnitParam '' Icc 0 1 = Metric.sphere (0 : ℂ) 1 :=
    awTrace_unitCircleFamily (r := 1) 0 p
  have hIn (z : ℂ) (hz : z ∈ insert 0 (awInteriorStrings q a)) : ‖z‖ < 1 := by
    rcases hz with rfl | hz
    · simp
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      exact (norm_le_of_mem_qPoleString hq hq₁ hj).trans_lt (ha j)
  have hOut (z : ℂ) (hz : z ∈ awExteriorStrings q a) : 1 < ‖z‖ := by
    obtain ⟨j,w,⟨hw,hw₀⟩,rfl⟩ := mem_iUnion.mp hz
    rw [norm_inv, one_lt_inv₀ (norm_pos_iff.mpr hw₀)]
    exact (norm_le_of_mem_qPoleString hq hq₁ hw).trans_lt (ha j)
  have hpw : TauCeti.IsPiecewiseC1On awUnitParam 0 1 := .of_contDiffOn awUnitParam_contDiff.contDiffOn
  have hwind (z : ℂ) (hz : ‖z‖ ≠ 1) : TauCeti.Contour.windingNumber awUnitParam 0 1 z =
      if ‖z‖ < 1 then 1 else 0 := by
    have hz' : z ∉ awTrace (awUnitCircleFamily 1) 0 p := by
      simpa only [awTrace_unitCircleFamily, Metric.mem_sphere, dist_zero_right] using hz
    exact (awWinding_eq_tauCeti_of_piecewise (awUnitCircleFamily 1) 0 p hpw hz').symm.trans
      (awUnit_trace_winding 0 p hz)
  have hdisj : Disjoint (awUnitParam '' Icc 0 1)
      (insert 0 (awInteriorStrings q a ∪ awExteriorStrings q a)) := by
    rw [htrace]
    apply Set.disjoint_left.mpr
    intro z hz hz'
    rw [Metric.mem_sphere,dist_zero_right] at hz
    rcases hz' with h | h | h
    · exact (hIn z (Or.inl h)).ne hz
    · exact (hIn z (Or.inr h)).ne hz
    · exact (hOut z h).ne' hz
  rw [awContinuedMoment_eq_curveIntegral hq hq₁ (awSeparatedQuartet_of_small hq hq₁ a ha) hg hgM
    hpw awUnitParam_closed hdisj
    (fun z hz => (hwind z (hIn z hz).ne).trans (ite_eq_left (hIn z hz)))
    (fun z hz => (hwind z (hOut z hz).ne').trans (ite_eq_right (hOut z hz).not_gt))]
  rw [← awUnitCircleFamily_sliceIntegral (r := 1) 0 p, aw_sliceIntegral_eq_intervalIntegral]
  rfl

noncomputable def awPairFactors (q : ℝ) (a : Fin 4 → ℂ) : ℂ :=
  qPochhammer q q * (qPochhammer q (a 0*a 1) * qPochhammer q (a 0*a 2) *
    qPochhammer q (a 0*a 3) * qPochhammer q (a 1*a 2) *
    qPochhammer q (a 1*a 3) * qPochhammer q (a 2*a 3))

private theorem awContinuedMoment_one_small {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (a : Fin 4 → ℂ) (ha : ∀ j, ‖a j‖ < 1) :
    awPairFactors q a * awContinuedMoment q a (fun _ => 1) =
      (4 * (Real.pi : ℂ) * Complex.I) * qPochhammer q (a 0*a 1*a 2*a 3) := by
  classical
  have ha4 : ![a 0,a 1,a 2,a 3] = a := by ext j; fin_cases j <;> rfl
  have hcircle := circleIntegral_awMomentWeight_eq_pairing hq.le hq₁ (ha 0) (ha 1) (ha 2) (ha 3)
    (1 : Polynomial ℂ)
  simp only [Polynomial.eval_one,ha4] at hcircle
  rw [awContinuedMoment_eq_circleIntegral hq.le hq₁ a ha
    (fun _ _ => analyticAt_const) (analyticAt_const.meromorphicAt), hcircle,
    askeyWilsonPairing_one_value hq hq₁ (ha 0) (ha 1) (ha 2) (ha 3)]
  unfold awPairFactors
  have hsmall (i j : Fin 4) : ‖a i*a j‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (ha j).le).trans_lt (ha i)
  have hn (i j : Fin 4) := qPochhammer_ne_zero_small hq.le hq₁ (hsmall i j)
  have hqP := qPochhammer_ne_zero_small hq.le hq₁
    (w := (q : ℂ)) (by simpa [Real.norm_of_nonneg hq.le] using hq₁)
  field_simp [hqP,hn 0 1,hn 0 2,hn 0 3,hn 1 2,hn 1 3,hn 2 3]

private theorem awScaledRegular_identity {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (a : Fin 4 → ℂ) (ha : awSeparatedQuartet q a) {L R : ℂ → ℂ}
    (hL : AnalyticOnNhd ℂ L (awScaledRegular q a)) (hR : AnalyticOnNhd ℂ R (awScaledRegular q a))
    (hsmall : ∀ w, (∀ j, ‖awScaledQuartet a w j‖ < 1) → L w = R w) : L 1 = R 1 := by
  have h₀ : (0 : ℂ) ∈ awScaledRegular q a := awSeparatedQuartet_of_small hq hq₁ _
    (by intro j; simp [awScaledQuartet])
  have hs : ∀ᶠ w : ℂ in 𝓝 (0 : ℂ), ∀ j, ‖(awScaledQuartet a w) j‖ < 1 := by
    let V := ⋂ j : Fin 4, {w : ℂ | ‖w*a j‖ < 1}
    have hV : IsOpen V := isOpen_iInter_of_finite fun j =>
      isOpen_lt (continuous_id.mul continuous_const).norm continuous_const
    have hV₀ : (0 : ℂ) ∈ V := mem_iInter.mpr (fun j => by simp)
    filter_upwards [hV.mem_nhds hV₀] with w hw j
    exact mem_iInter.mp hw j
  have he : L =ᶠ[𝓝 (0 : ℂ)] R := hs.mono hsmall
  have h₁ : (1 : ℂ) ∈ awScaledRegular q a := by
    simpa only [awScaledRegular,mem_ofPred_eq,awSeparatedQuartet,awScaledQuartet,one_mul] using ha
  exact (hL.eqOn_of_preconnected_of_eventuallyEq hR (isPreconnected_awScaledRegular hq hq₁ a) h₀ he) h₁

private theorem awContinuedMoment_one_of_small {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (a : Fin 4 → ℂ) (ha : awSeparatedQuartet q a)
    (hsmall : ∀ b : Fin 4 → ℂ, (∀ j, ‖b j‖ < 1) →
      awPairFactors q b * awContinuedMoment q b (fun _ => 1) =
        (4 * (Real.pi : ℂ) * Complex.I) * qPochhammer q (b 0*b 1*b 2*b 3)) :
    awPairFactors q a * awContinuedMoment q a (fun _ => 1) =
      (4 * (Real.pi : ℂ) * Complex.I) * qPochhammer q (a 0*a 1*a 2*a 3) := by
  let L (w : ℂ) := awPairFactors q (awScaledQuartet a w) *
    awContinuedMoment q (awScaledQuartet a w) (fun _ => 1)
  let R (w : ℂ) := (4 * (Real.pi : ℂ) * Complex.I) *
    qPochhammer q ((awScaledQuartet a w) 0*(awScaledQuartet a w) 1*
      (awScaledQuartet a w) 2*(awScaledQuartet a w) 3)
  have hQ (w : ℂ) : AnalyticAt ℂ (qPochhammer q) w :=
    qPochhammer_analyticOnNhd hq hq₁ w (mem_univ _)
  have ht (w : ℂ) (j : Fin 4) : AnalyticAt ℂ (fun v => (awScaledQuartet a v) j) w :=
    analyticAt_id.mul analyticAt_const
  have hpair (w : ℂ) (j k : Fin 4) :
      AnalyticAt ℂ (fun v => qPochhammer q ((awScaledQuartet a v) j*(awScaledQuartet a v) k)) w :=
    (hQ _).comp ((ht w j).mul (ht w k))
  have hL : AnalyticOnNhd ℂ L (awScaledRegular q a) := by
    refine AnalyticOnNhd.mul ?_ (analyticOnNhd_scaled_awContinuedMoment hq hq₁ a
      (fun _ _ => analyticAt_const) (analyticAt_const.meromorphicAt))
    intro w hw
    exact analyticAt_const.mul (((((hpair w 0 1).mul (hpair w 0 2)).mul (hpair w 0 3)).mul
      (hpair w 1 2)).mul (hpair w 1 3) |>.mul (hpair w 2 3))
  have hR : AnalyticOnNhd ℂ R (awScaledRegular q a) := fun w _ => analyticAt_const.mul
    ((hQ _).comp ((((ht w 0).mul (ht w 1)).mul (ht w 2)).mul (ht w 3)))
  have he : L 1 = R 1 := awScaledRegular_identity hq hq₁ a ha hL hR
    (fun w hw => hsmall (awScaledQuartet a w) hw)
  have hone : awScaledQuartet a 1 = a := funext fun j => one_mul _
  simpa only [L,R,hone] using he

theorem awContinuedMoment_one {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (a : Fin 4 → ℂ) (ha : awSeparatedQuartet q a) :
    awPairFactors q a * awContinuedMoment q a (fun _ => 1) =
      (4 * (Real.pi : ℂ) * Complex.I) * qPochhammer q (a 0*a 1*a 2*a 3) :=
  awContinuedMoment_one_of_small hq.le hq₁ a ha (awContinuedMoment_one_small hq hq₁)

set_option maxHeartbeats 650000 in
private theorem awContinuedMoment_one_small_zero (a : Fin 4 → ℂ) (ha : ∀ j, ‖a j‖ < 1) :
    awPairFactors 0 a * awContinuedMoment 0 a (fun _ => 1) =
      (4 * (Real.pi : ℂ) * Complex.I) * qPochhammer 0 (a 0*a 1*a 2*a 3) := by
  let H : Set ℝ := Icc 0 (1/2)
  let U : Set ℝ := Ioc 0 (1/2)
  have hUH : U ⊆ H := Ioc_subset_Icc_self
  have h₀ : (0 : ℝ) ∈ H := left_mem_Icc.mpr (by norm_num)
  have hne : (𝓝[U] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
    change (0 : ℝ) ∈ closure (Ioc 0 (1/2))
    rw [closure_Ioc (by norm_num : (0 : ℝ) ≠ 1/2)]
    exact h₀)
  let L (q : ℝ) := awPairFactors q a * circleIntegral (awMomentWeight (qPochhammer q) a (fun _ => 1)) 0 1
  let R (q : ℝ) := (4 * (Real.pi : ℂ) * Complex.I) * qPochhammer q (a 0*a 1*a 2*a 3)
  have hP {f : ℝ → ℂ} (hf : Continuous f) :
      ContinuousOn (fun q => qPochhammer q (f q)) H := by
    have hmaps : MapsTo (fun q : ℝ => (q,f q)) H {p | |p.1| < 1} := by
      intro q hq
      have hq' : 0 ≤ q ∧ q ≤ 1/2 := hq
      change |q| < 1
      rw [abs_of_nonneg hq'.1]
      linarith [hq'.2]
    change ContinuousOn ((fun p : ℝ × ℂ => qPochhammer p.1 p.2) ∘ (fun q : ℝ => (q,f q))) H
    exact continuousOn_qPochhammer_joint.comp (continuous_id.prodMk hf).continuousOn hmaps
  have hf (j k : Fin 4) : ContinuousOn (fun q => qPochhammer q (a j*a k)) H := hP continuous_const
  have hpair : ContinuousOn (fun q => awPairFactors q a) H :=
    (hP Complex.continuous_ofReal).mul
      ((((((hf 0 1).mul (hf 0 2)).mul (hf 0 3)).mul (hf 1 2)).mul (hf 1 3)).mul (hf 2 3))
  have hL : ContinuousOn L H := hpair.mul (continuousOn_awCircleIntegral_q_parameter (by norm_num) a ha)
  have hR : ContinuousOn R H := continuousOn_const.mul (hP continuous_const)
  have he : L =ᶠ[𝓝[U] (0 : ℝ)] R := by
    filter_upwards [self_mem_nhdsWithin (s := U) (a := (0 : ℝ))] with q hq
    have hq' : 0 < q ∧ q ≤ 1/2 := hq
    have hq₁ : q < 1 := by linarith [hq'.2]
    change awPairFactors q a * circleIntegral (awMomentWeight (qPochhammer q) a (fun _ => 1)) 0 1 = R q
    rw [← awContinuedMoment_eq_circleIntegral hq'.1.le hq₁ a ha
      (fun _ _ => analyticAt_const) (analyticAt_const.meromorphicAt)]
    exact awContinuedMoment_one_small hq'.1 hq₁ a ha
  have h0eq : L 0 = R 0 := tendsto_nhds_unique
    ((hL 0 h₀).mono hUH).tendsto (((hR 0 h₀).mono hUH).tendsto.congr' he.symm)
  rw [awContinuedMoment_eq_circleIntegral le_rfl zero_lt_one a ha
    (fun _ _ => analyticAt_const) (analyticAt_const.meromorphicAt)]
  exact h0eq

theorem awContinuedMoment_one_nonnegative {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (a : Fin 4 → ℂ) (ha : awSeparatedQuartet q a) :
    awPairFactors q a * awContinuedMoment q a (fun _ => 1) =
      (4 * (Real.pi : ℂ) * Complex.I) * qPochhammer q (a 0*a 1*a 2*a 3) := by
  rcases hq.eq_or_lt with rfl | hq
  · exact awContinuedMoment_one_of_small le_rfl zero_lt_one a ha awContinuedMoment_one_small_zero
  · exact awContinuedMoment_one hq hq₁ a ha

end KPZJT
