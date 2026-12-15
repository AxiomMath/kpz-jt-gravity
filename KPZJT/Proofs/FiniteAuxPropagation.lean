import KPZJT.Proofs.AuxLimit
import KPZJT.Proofs.FiniteAuxOrder
import KPZJT.Proofs.FiniteAuxMoments
import Mathlib.MeasureTheory.Measure.Portmanteau

open Set Filter MeasureTheory
open scoped Topology BigOperators BoundedContinuousFunction ENNReal

namespace KPZJT

private noncomputable def auxMass {L u v r s : ℝ} (N : ℕ) (τ : Configuration N) : ℝ :=
  asepMass (qN L N) (scaledRates L N u v r s) τ

private noncomputable def auxTV (L u v r s r' s' : ℝ) (N : ℕ) : ℝ :=
  ∑ τ : Configuration N, |auxMass (L := L) (u := u) (v := v) (r := r) (s := s) N τ -
    auxMass (L := L) (u := u) (v := v) (r := r') (s := s') N τ|

private theorem auxTV_triangle {L u v r s r' s' r'' s'' : ℝ} (N : ℕ) :
    auxTV L u v r s r'' s'' N ≤ auxTV L u v r s r' s' N + auxTV L u v r' s' r'' s'' N := by
  unfold auxTV
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun τ _ => abs_sub_le _ _ _

private theorem auxTV_nonneg (L u v r s r' s' : ℝ) (N : ℕ) : 0 ≤ auxTV L u v r s r' s' N :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem auxTV_shift {L u v r s : ℝ} (hL : 0 < L) (hu : 0 < u+v) (hr : 0 < r) (hs : 0 < s)
    (a b : ℕ) : Tendsto (fun N => auxTV L u v r s (r+a) (s+b) (N+1)) atTop (𝓝 0) := by
  have combine (r₁ s₁ r₂ s₂ r₃ s₃ : ℝ)
      (h₁ : Tendsto (fun N => auxTV L u v r₁ s₁ r₂ s₂ (N+1)) atTop (𝓝 0))
      (h₂ : Tendsto (fun N => auxTV L u v r₂ s₂ r₃ s₃ (N+1)) atTop (𝓝 0)) :
      Tendsto (fun N => auxTV L u v r₁ s₁ r₃ s₃ (N+1)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ => auxTV_nonneg ..) (fun _ => auxTV_triangle (r' := r₂) (s' := s₂) _)
    simpa only [zero_add] using h₁.add h₂
  have hleft (a : ℕ) : Tendsto (fun N => auxTV L u v r s (r+a) s (N+1)) atTop (𝓝 0) := by
    induction a with
    | zero => simp [auxTV]
    | succ a ih =>
      have ht := aux_tv_left (r := r+a) hL hu (by positivity) hs
      simpa only [Nat.cast_succ,← add_assoc] using combine r s (r+a) s (r+a+1) s ih ht
  have hright (b : ℕ) : Tendsto (fun N => auxTV L u v (r+a) s (r+a) (s+b) (N+1)) atTop (𝓝 0) := by
    induction b with
    | zero => simp [auxTV]
    | succ b ih =>
      have ht := aux_tv_right (r := r+a) (s := s+b) hL hu (by positivity) (by positivity)
      simpa only [Nat.cast_succ,← add_assoc] using combine (r+a) s (r+a) (s+b) (r+a) (s+b+1) ih ht
  exact combine r s (r+a) s (r+a) (s+b) (hleft a) (hright b)

private theorem auxTV_exp_expectation {L u v r s r' s' : ℝ} (hL : 0 < L) (hu : 0 < u+v)
    (hr : 0 < r) (hs : 0 < s) (hr' : 0 < r') (hs' : 0 < s')
    (ht : Tendsto (fun N => auxTV L u v r s r' s' (N+1)) atTop (𝓝 0))
    (F : (n : ℕ) → Configuration (n+1) → ℝ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : ∀ n τ, |F n τ| ≤ A*Real.exp (B*‖interpolatedHeight L τ‖)) :
    Tendsto (fun n => asepExpectation (qN L (n+1)) (scaledRates L (n+1) u v r s) (F n) -
      asepExpectation (qN L (n+1)) (scaledRates L (n+1) u v r' s') (F n)) atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := aux_exp_norm_bound hL hu hr hs (B+1) (by positivity)
  obtain ⟨M',hM'⟩ := aux_exp_norm_bound hL hu hr' hs' (B+1) (by positivity)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htR : Tendsto (fun R : ℝ => A*Real.exp (-R)*(M+M')) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul A).mul_const (M+M')
  obtain ⟨R,hR⟩ := (htR.eventually_lt_const (show 0 < ε/2 by positivity)).exists
  have hT := (ht.const_mul (A*Real.exp (B*R)))
  simp only [mul_zero] at hT
  filter_upwards [hT.eventually_lt_const (show 0 < ε/2 by positivity)] with n hn
  let P := auxMass (L := L) (u := u) (v := v) (r := r) (s := s) (n+1)
  let Q := auxMass (L := L) (u := u) (v := v) (r := r') (s := s') (n+1)
  let U (τ : Configuration (n+1)) := ‖interpolatedHeight L τ‖
  have hP : ∀ τ, 0 ≤ P τ := asepMass_nonneg
    (rootRates_physical (scaledRoots_physical hL (Nat.succ_pos n) hr hs))
  have hQ : ∀ τ, 0 ≤ Q τ := asepMass_nonneg
    (rootRates_physical (scaledRoots_physical hL (Nat.succ_pos n) hr' hs'))
  rw [Real.dist_eq,sub_zero]
  change |(∑ τ, P τ*F n τ) - ∑ τ, Q τ*F n τ| < ε
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  have hp (τ : Configuration (n+1)) : |(P τ-Q τ)*F n τ| ≤
      (A*Real.exp (B*R))*|P τ-Q τ| +
        (A*Real.exp (-R))*((P τ+Q τ)*Real.exp ((B+1)*U τ)) := by
    rw [abs_mul]
    by_cases h : U τ ≤ R
    · have hb := (hF n τ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left h hB)) hA)
      exact ((mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans_eq (mul_comm _ _)).trans
        (le_add_of_nonneg_right (by positivity [hP τ,hQ τ]))
    · have H : |F n τ| ≤ A*Real.exp (-R)*Real.exp ((B+1)*U τ) := by
        rw [mul_assoc,← Real.exp_add]
        exact (hF n τ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [lt_of_not_ge h])) hA)
      have hab := (abs_sub (P τ) (Q τ)).trans_eq (by rw [abs_of_nonneg (hP τ),abs_of_nonneg (hQ τ)])
      exact (mul_le_mul hab H (abs_nonneg _) (add_nonneg (hP τ) (hQ τ))).trans_eq
        (show (P τ+Q τ)*(A*Real.exp (-R)*Real.exp ((B+1)*U τ)) =
           A*Real.exp (-R)*((P τ+Q τ)*Real.exp ((B+1)*U τ)) by ring) |>.trans
          (le_add_of_nonneg_left (by positivity))
  refine (Finset.sum_le_sum fun τ _ => hp τ).trans_lt ?_
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,add_mul]
  simp only [← add_mul]
  have hm : (∑ τ, P τ * Real.exp ((B+1)*U τ)) + ∑ τ, Q τ * Real.exp ((B+1)*U τ) ≤ M+M' :=
    add_le_add (hM (n+1) (Nat.succ_pos _)) (hM' (n+1) (Nat.succ_pos _))
  have h := mul_le_mul_of_nonneg_left hm (show 0 ≤ A*Real.exp (-R) by positivity)
  change (A*Real.exp (B*R))*auxTV L u v r s r' s' (n+1) < ε/2 at hn
  change _ * auxTV L u v r s r' s' (n+1) + _ < ε
  linarith only [h,hR,hn]

theorem interpolatedHeight_dist_of_le {L : ℝ} {N : ℕ} (hN : 0 < N) {τ η : Configuration N} (h : τ ≤ η) :
    dist (interpolatedHeight L τ) (interpolatedHeight L η) =
      pathEnd (interpolatedHeight L η)-pathEnd (interpolatedHeight L τ) := by
  let g := interpolatedHeight L η-interpolatedHeight L τ
  let e := epsilonN L N/2
  have he : 0 ≤ e := by unfold e epsilonN; positivity
  have hi (i : Fin N) : spin (τ i) ≤ spin (η i) := by
    have hh := h i
    cases ht : τ i <;> cases hy : η i <;> simp_all [spin]
    exact ((by decide : ¬ true ≤ false) hh).elim
  have hdiff (t : unitInterval) : g t = e*∑ i : Fin N, (spin (η i)-spin (τ i))*
      min 1 (max 0 ((N:ℝ)*(t:ℝ)-i.val)) := by
    change e*(∑ i, spin (η i)*_) - e*(∑ i, spin (τ i)*_) = _
    rw [← mul_sub,← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have h₀ (t : unitInterval) : 0 ≤ g t := by
    rw [hdiff]
    exact mul_nonneg he (Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hi i))
      (le_min zero_le_one (le_max_left _ _)))
  have h₁ (t : unitInterval) : g t ≤ g 1 := by
    rw [hdiff,hdiff]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (hi i))) he
    gcongr
    exact t.2.2
  rw [dist_comm,dist_eq_norm]
  change ‖g‖ = g 1
  refine le_antisymm ((ContinuousMap.norm_le g (h₀ 1)).mpr fun t => ?_) ?_
  · simpa only [Real.norm_of_nonneg (h₀ t)] using h₁ t
  · simpa only [Real.norm_of_nonneg (h₀ 1)] using g.norm_coe_le_norm 1

theorem asepExpectation_lipschitz_sandwich {L q : ℝ} {N : ℕ} {R S : BoundaryRates ℝ} (hN : 0 < N)
    (h : ∀ f : Configuration N → ℝ, Monotone f → asepExpectation q R f ≤ asepExpectation q S f)
    {f : Profile → ℝ} {C : NNReal} (hf : LipschitzWith C f) :
    |asepExpectation (N := N) q S (fun τ => f (interpolatedHeight L τ)) -
      asepExpectation (N := N) q R (fun τ => f (interpolatedHeight L τ))| ≤ (C:ℝ)*
        (asepExpectation (N := N) q S (fun τ => pathEnd (interpolatedHeight L τ)) -
          asepExpectation (N := N) q R (fun τ => pathEnd (interpolatedHeight L τ))) := by
  let E (τ : Configuration N) := pathEnd (interpolatedHeight L τ)
  let F (τ : Configuration N) := f (interpolatedHeight L τ)
  have hh {τ η : Configuration N} (h : τ ≤ η) : |F η-F τ| ≤ (C:ℝ)*(E η-E τ) := by
    have h' := hf.dist_le_mul (interpolatedHeight L τ) (interpolatedHeight L η)
    rw [interpolatedHeight_dist_of_le (L := L) hN h,Real.dist_eq,abs_sub_comm] at h'
    exact h'
  have hplus : Monotone (fun τ => (C:ℝ)*E τ+F τ) := fun τ η h => by linarith only [(abs_le.mp (hh h)).1]
  have hminus : Monotone (fun τ => (C:ℝ)*E τ-F τ) := fun τ η h => by linarith only [(abs_le.mp (hh h)).2]
  have hp := h _ hplus
  have hm := h _ hminus
  simp only [asepExpectation,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib] at *
  have hs (T : BoundaryRates ℝ) : (∑ τ, asepMass q T τ * ((C:ℝ)*E τ)) =
      (C:ℝ) * ∑ τ, asepMass q T τ*E τ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => by ring
  rw [hs,hs] at hp hm
  exact abs_le.mpr ⟨by linarith only [hp],by linarith only [hm]⟩

private theorem aux_expectation_diff_of_lipschitz {L u v r s : ℝ} (hL : 0 < L) (hu : 0 < u+v)
    (hr : 0 < r) (hs : 0 < s) (F : ℕ → Profile → ℝ) (C : NNReal) (hF : ∀ n, LipschitzWith C (F n))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hgrowth : ∀ n f, |F n f| ≤ A*Real.exp (B*‖f‖)) :
    Tendsto (fun n => asepExpectation (qN L (n+1)) (scaledRates L (n+1) u v r s)
        (fun τ : Configuration (n+1) => F n (interpolatedHeight L τ)) -
      asepExpectation (qN L (n+1)) (scaledRates L (n+1) u v 1 1)
        (fun τ : Configuration (n+1) => F n (interpolatedHeight L τ))) atTop (𝓝 0) := by
  let EX (a b : ℝ) (n : ℕ) (f : Profile → ℝ) := asepExpectation (qN L (n+1))
    (scaledRates L (n+1) u v a b) (fun τ : Configuration (n+1) => f (interpolatedHeight L τ))
  obtain ⟨a,ha⟩ := exists_nat_gt r
  obtain ⟨b,hb⟩ := exists_nat_gt s
  let lo := (1:ℝ)+a
  let hi := (1:ℝ)+b
  have hlo : 0 < lo := by unfold lo; positivity
  have hhi : 0 < hi := by unfold hi; positivity
  have hr₁ : 0 < r+1 := by positivity
  have hs₁ : 0 < s+1 := by positivity
  have hrlo : r+1 ≤ lo := by dsimp [lo]; linarith
  have hshi : s+1 ≤ hi := by dsimp [hi]; linarith
  have hb₁ : Tendsto (fun n => auxTV L u v 1 1 lo 1 (n+1)) atTop (𝓝 0) := by
    simpa [lo] using auxTV_shift hL hu zero_lt_one zero_lt_one a 0
  have hb₂ : Tendsto (fun n => auxTV L u v 1 1 1 hi (n+1)) atTop (𝓝 0) := by
    simpa [hi] using auxTV_shift hL hu zero_lt_one zero_lt_one 0 b
  have hshift := auxTV_exp_expectation hL hu hr hs hr₁ hs₁ (by simpa using auxTV_shift hL hu hr hs 1 1)
    (fun n τ => F n (interpolatedHeight L τ)) hA hB (fun n τ => hgrowth _ _)
  have hlow := auxTV_exp_expectation hL hu zero_lt_one zero_lt_one hlo zero_lt_one hb₁
    (fun n τ => F n (interpolatedHeight L τ)) hA hB (fun n τ => hgrowth _ _)
  have hg (f : Profile) : |pathEnd f| ≤ 1*Real.exp (1*‖f‖) := by
    rw [one_mul,one_mul,pathEnd,← Real.norm_eq_abs]
    exact (f.norm_coe_le_norm (1:unitInterval)).trans (by linarith [Real.add_one_le_exp ‖f‖])
  have hEnd₁ := auxTV_exp_expectation hL hu zero_lt_one zero_lt_one hlo zero_lt_one hb₁
    (fun n τ => pathEnd (interpolatedHeight L τ)) zero_le_one zero_le_one (fun n τ => hg _)
  have hEnd₂ := auxTV_exp_expectation hL hu zero_lt_one zero_lt_one zero_lt_one hhi hb₂
    (fun n τ => pathEnd (interpolatedHeight L τ)) zero_le_one zero_le_one (fun n τ => hg _)
  have hEnd : Tendsto (fun n => EX 1 hi n pathEnd - EX lo 1 n pathEnd) atTop (𝓝 0) := by
    have h := hEnd₁.sub hEnd₂
    rw [sub_self] at h
    exact h.congr fun _ => by dsimp [EX]; ring
  have hmid : Tendsto (fun n => EX (r+1) (s+1) n (F n) - EX lo 1 n (F n)) atTop (𝓝 0) := by
    have hb : Tendsto (fun n => (C:ℝ)*(EX 1 hi n pathEnd - EX lo 1 n pathEnd)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hEnd.const_mul (C:ℝ)
    apply squeeze_zero_norm (fun n => ?_) hb
    rw [Real.norm_eq_abs]
    have hleft (g : Configuration (n+1) → ℝ) (hg : Monotone g) :=
      asepExpectation_scaled_aux_mono (s₂ := s+1) hL hu hr₁ zero_lt_one hrlo (by linarith) hg
    have hright (g : Configuration (n+1) → ℝ) (hg : Monotone g) :=
      asepExpectation_scaled_aux_mono (r₁ := r+1) hL hu zero_lt_one hs₁ (by linarith) hshi hg
    have hEndM : Monotone (fun τ : Configuration (n+1) => pathEnd (interpolatedHeight L τ)) :=
      fun τ η h => interpolatedHeight_mono (L := L) h 1
    have hclose := asepExpectation_lipschitz_sandwich (L := L) (Nat.succ_pos n) hleft (hF n)
    exact hclose.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (hright _ hEndM) _) (NNReal.coe_nonneg _))
  have h := (hshift.add hmid).sub hlow
  simp only [zero_add,sub_zero] at h
  exact h.congr fun _ => by dsimp [EX]; ring

private theorem integral_auxProfileLaw_expectation {L u v r s : ℝ} {N : ℕ} (hL : 0 < L) (hN : 0 < N)
    (hr : 0 < r) (hs : 0 < s) (f : Profile → ℝ) :
    (∫ b, f b ∂asepProfileLaw L N u v r s) =
      asepExpectation (qN L N) (scaledRates L N u v r s) (fun τ : Configuration N => f (interpolatedHeight L τ)) := by
  rw [asepProfileLaw,integral_finsetSum_measure (fun _ _ => (integrable_dirac (by finiteness)).smul_measure
    (by finiteness)),asepExpectation]
  have hR : physicalRates (qN L N) (scaledRates L N u v r s) :=
    rootRates_physical (scaledRoots_physical hL hN hr hs)
  simp only [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (asepMass_nonneg hR _),smul_eq_mul]

set_option maxHeartbeats 1600000 in
theorem weakProfileLimit_auxiliary {L u v r s : ℝ} (hL : 0 < L) (hu : 0 < u+v) (hr : 0 < r) (hs : 0 < s) :
    WeakProfileLimit (fun N => asepProfileLaw L N u v r s) (profileLaw L u v) := by
  let μ (n : ℕ) : ProbabilityMeasure Profile := ⟨asepProfileLaw L (n+1) u v r s,
    asepProfileLaw_isProbabilityMeasure hL (Nat.succ_pos n) hr hs⟩
  let P : ProbabilityMeasure Profile := ⟨profileLaw L u v,profileLaw_probability hL u v⟩
  have h : Tendsto μ atTop (𝓝 P) := by
    rw [tendsto_iff_forall_lipschitz_integral_tendsto]
    intro f hf hLip
    obtain ⟨C,hfLip⟩ := hLip
    obtain ⟨M,hM⟩ := hf
    let G : Profile →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨f,hfLip.continuous⟩ M hM
    have hg : Tendsto (fun n : ℕ => ∫ x, f x ∂asepProfileLaw L (n+1) u v 1 1) atTop
        (𝓝 (∫ x, f x ∂profileLaw L u v)) :=
      (weakProfileLimit_liggett hL u v).2.2 G
    have hf' (x : Profile) : |f x| ≤ M+|f 0| := by
      have h := hM x 0
      rw [Real.dist_eq] at h
      calc
        _ = |f x-f 0+f 0| := by rw [sub_add_cancel]
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add h le_rfl)
    have ha : 0 ≤ M+|f 0| := (abs_nonneg _).trans (hf' 0)
    have hdiff := aux_expectation_diff_of_lipschitz hL hu hr hs (fun _ => f) C (fun _ => hfLip) ha
      (B := 0) (by norm_num) (fun _ x => by simpa using hf' x)
    have hdiff' : Tendsto (fun n : ℕ => (∫ x, f x ∂asepProfileLaw L (n+1) u v r s) -
        (∫ x, f x ∂asepProfileLaw L (n+1) u v 1 1)) atTop (𝓝 0) := by
      refine hdiff.congr fun n => ?_
      rw [integral_auxProfileLaw_expectation hL (Nat.succ_pos n) hr hs,
        integral_auxProfileLaw_expectation hL (Nat.succ_pos n) zero_lt_one zero_lt_one]
    have hsum := hdiff'.add hg
    rw [zero_add] at hsum
    change Tendsto (fun n : ℕ => ∫ x, f x ∂asepProfileLaw L (n+1) u v r s) atTop
      (𝓝 (∫ x, f x ∂profileLaw L u v))
    simpa only [sub_add_cancel] using hsum
  refine ⟨P.property,fun n hn => asepProfileLaw_isProbabilityMeasure hL hn hr hs,?_⟩
  intro f
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h) f

private noncomputable def clipProfile (R : ℝ) (f : Profile) : Profile :=
  ⟨fun t => min R (max (-R) (f t)), by fun_prop⟩

private theorem clipProfile_lipschitz (R : ℝ) : LipschitzWith 1 (clipProfile R) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro f g
  simp only [NNReal.coe_one,one_mul]
  apply (ContinuousMap.dist_le dist_nonneg).mpr
  intro t
  have h := (((LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)).max_const (-R)).min_const R).dist_le_mul (f t) (g t)
  rw [dist_comm (clipProfile R f t)]
  exact (by simpa only [clipProfile,ContinuousMap.coe_mk,id_eq,NNReal.coe_one,one_mul,min_comm, max_comm,dist_comm] using h :
    dist (clipProfile R g t) (clipProfile R f t) ≤ dist (f t) (g t)).trans (ContinuousMap.dist_apply_le_dist t)

private theorem clipProfile_eq {R : ℝ} (f : Profile) (h : ‖f‖ ≤ R) : clipProfile R f = f := by
  ext t
  have hh := abs_le.mp ((f.norm_coe_le_norm t).trans h)
  change min R (max (-R) (f t)) = f t
  rw [max_eq_right hh.1,min_eq_right hh.2]

private theorem clipProfile_norm_le {R : ℝ} (hR : 0 ≤ R) (f : Profile) : ‖clipProfile R f‖ ≤ R := by
  apply (ContinuousMap.norm_le _ hR).mpr
  intro t
  change |min R (max (-R) (f t))| ≤ R
  exact abs_le.mpr ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩

private theorem clipProfile_norm_shrinks {R : ℝ} (hR : 0 ≤ R) (f : Profile) : ‖clipProfile R f‖ ≤ ‖f‖ := by
  rcases le_total ‖f‖ R with h|h
  · rw [clipProfile_eq f h]
  · exact (clipProfile_norm_le hR f).trans h

private noncomputable def auxMeshExponent {L : ℝ} {d : ℕ} (p : Partition L d) (N : ℕ)
    (lam : Fin d → ℂ) (f : Profile) : ℂ :=
  ∑ i, lam i * ((f (walkGridPoint N (meshIndex p N i.succ)) -
    f (walkGridPoint N (meshIndex p N i.castSucc)) : ℝ):ℂ)

private theorem auxMeshExponent_sub {L : ℝ} {d : ℕ} (p : Partition L d) (N : ℕ) (lam : Fin d → ℂ)
    (f g : Profile) : auxMeshExponent p N lam f-auxMeshExponent p N lam g = auxMeshExponent p N lam (f-g) := by
  simp only [auxMeshExponent,← Finset.sum_sub_distrib,ContinuousMap.sub_apply]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

private theorem auxMeshExponent_norm_le {L : ℝ} {d N : ℕ} (p : Partition L d) (lam : Fin d → ℂ)
    {T : ℝ} (hT : ‖lam‖ ≤ T) (f : Profile) : ‖auxMeshExponent p N lam f‖ ≤ (2*(d:ℝ)*T)*‖f‖ := by
  have ht : 0 ≤ T := (norm_nonneg lam).trans hT
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin d, T*(2*‖f‖) := Finset.sum_le_sum fun i _ => by
      rw [norm_mul,Complex.norm_real]
      apply mul_le_mul ((norm_le_pi_norm lam i).trans hT) _ (norm_nonneg _) ht
      exact (norm_sub_le _ _).trans ((add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)).trans_eq (by ring))
    _ = _ := by simp [nsmul_eq_mul]; ring

private theorem scaledTransferRatio_eq_meshExpectation {L u v r s : ℝ} {N d : ℕ} (hL : 0 < L) (hN : 0 < N)
    (p : Partition L d) (lam : Fin d → ℂ) :
    scaledTransferRatio p N u v r s lam =
      ∑ τ : Configuration N, (asepMass (qN L N) (scaledRates L N u v r s) τ:ℂ) *
        Complex.exp (auxMeshExponent p N lam (interpolatedHeight L τ)) := by
  rw [scaledTransferRatio,← stationaryHeightTransform_eq_continuedTransferRatio]
  unfold stationaryHeightTransform heightObservable auxMeshExponent
  refine Finset.sum_congr rfl fun τ _ => ?_
  congr 2
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [interpolatedHeight_at_grid hN (meshIndex_le hL p _),interpolatedHeight_at_grid hN (meshIndex_le hL p _)]
  push_cast
  ring

private theorem aux_mesh_diff_tendsto {L u v r s : ℝ} {d : ℕ} (hL : 0 < L) (hu : 0 < u+v)
    (hr : 0 < r) (hs : 0 < s) (p : Partition L d) (lam : ℕ → Fin d → ℂ) {T : ℝ} (hT : ∀ n, ‖lam n‖ ≤ T) :
    Tendsto (fun n => scaledTransferRatio p (n+1) u v r s (lam n) -
      scaledTransferRatio p (n+1) u v 1 1 (lam n)) atTop (𝓝 0) := by
  let B := 2*(d:ℝ)*T
  have ht : 0 ≤ T := (norm_nonneg _).trans (hT 0)
  have hB : 0 ≤ B := by unfold B; positivity
  let F (n : ℕ) (f : Profile) := Complex.exp (auxMeshExponent p (n+1) (lam n) f)
  have hF (n : ℕ) (f : Profile) : ‖F n f‖ ≤ Real.exp (B*‖f‖) :=
    (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (auxMeshExponent_norm_le p _ (hT n) f))
  obtain ⟨M,hM⟩ := aux_exp_norm_bound hL hu hr hs (B+1) (by positivity)
  obtain ⟨M',hM'⟩ := aux_exp_norm_bound hL hu zero_lt_one zero_lt_one (B+1) (by positivity)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htR : Tendsto (fun R : ℝ => (2*Real.exp (-R))*(M+M')) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 2).mul_const (M+M')
  obtain ⟨R,hR,hsmall⟩ := ((eventually_ge_atTop (0:ℝ)).and (htR.eventually_lt_const (show 0 < ε/2 by positivity))).exists
  let G (n : ℕ) (f : Profile) := F n (clipProfile R f)
  let c : NNReal := ⟨B*Real.exp (3*B*R),by positivity⟩
  have hG (n : ℕ) : LipschitzWith c (G n) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro f g
    let x := auxMeshExponent p (n+1) (lam n) (clipProfile R f)
    let y := auxMeshExponent p (n+1) (lam n) (clipProfile R g)
    have hxy : ‖x-y‖ ≤ B*dist f g := by
      dsimp only [x,y]
      rw [auxMeshExponent_sub]
      refine (auxMeshExponent_norm_le p _ (hT n) _).trans ?_
      apply mul_le_mul_of_nonneg_left _ hB
      rw [← dist_eq_norm]
      simpa only [NNReal.coe_one,one_mul] using (clipProfile_lipschitz R).dist_le_mul f g
    have hnorm (f : Profile) : ‖auxMeshExponent p (n+1) (lam n) (clipProfile R f)‖ ≤ B*R :=
      (auxMeshExponent_norm_le p _ (hT n) _).trans (mul_le_mul_of_nonneg_left (clipProfile_norm_le hR f) hB)
    have hb : ‖x-y‖+‖y‖ ≤ 3*B*R := by
      have h := (norm_sub_le x y).trans (add_le_add (hnorm f) (hnorm g))
      linarith only [h,hnorm g]
    change dist (Complex.exp x) (Complex.exp y) ≤ _
    rw [dist_eq_norm]
    exact ((norm_sub_exp_le x y).trans (mul_le_mul hxy (Real.exp_le_exp.mpr hb) (Real.exp_pos _).le
      (by positivity))).trans_eq (by change _ = B*Real.exp (3*B*R)*dist f g; ring)
  have hRe (n : ℕ) : LipschitzWith c (fun f => (G n f).re) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro f g
    rw [Real.dist_eq, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (by simpa only [dist_eq_norm] using (hG n).dist_le_mul f g)
  have hIm (n : ℕ) : LipschitzWith c (fun f => (G n f).im) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro f g
    rw [Real.dist_eq, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (by simpa only [dist_eq_norm] using (hG n).dist_le_mul f g)
  have hh (n : ℕ) (f : Profile) : ‖G n f‖ ≤ 1*Real.exp (B*‖f‖) := by
    rw [one_mul]
    exact (hF n _).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (clipProfile_norm_shrinks hR f) hB))
  have hre := aux_expectation_diff_of_lipschitz hL hu hr hs (fun n f => (G n f).re) c hRe zero_le_one hB
    (fun n f => (Complex.abs_re_le_norm _).trans (hh n f))
  have him := aux_expectation_diff_of_lipschitz hL hu hr hs (fun n f => (G n f).im) c hIm zero_le_one hB
    (fun n f => (Complex.abs_im_le_norm _).trans (hh n f))
  let E (r s : ℝ) (n : ℕ) (J : ℕ → Profile → ℂ) :=
    ∑ τ : Configuration (n+1), (asepMass (qN L (n+1)) (scaledRates L (n+1) u v r s) τ:ℂ) *
      J n (interpolatedHeight L τ)
  have hEG : Tendsto (fun n => E r s n G-E 1 1 n G) atTop (𝓝 0) := by
    have hb := hre.abs.add him.abs
    simp only [abs_zero,add_zero] at hb
    apply squeeze_zero_norm (fun n => ?_) hb
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_eq ?_
    simp only [E,asepExpectation,Complex.sub_re,Complex.sub_im,Complex.re_sum,Complex.im_sum,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  have hpoint (n : ℕ) (f : Profile) : ‖F n f-G n f‖ ≤ 2*Real.exp (-R)*Real.exp ((B+1)*‖f‖) := by
    by_cases h : ‖f‖ ≤ R
    · rw [show G n f = F n f by simp [G,clipProfile_eq f h],sub_self,norm_zero]
      positivity
    · rw [mul_assoc,← Real.exp_add]
      refine (norm_sub_le _ _).trans ((add_le_add (hF n f) (by simpa only [one_mul] using hh n f)).trans ?_)
      rw [← two_mul]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [lt_of_not_ge h])) (by norm_num)
  have hEF {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {M : ℝ} (hM : ∀ N : ℕ, 0 < N →
      asepExpectation (N := N) (qN L N) (scaledRates L N u v r s)
        (fun τ => Real.exp ((B+1)*‖interpolatedHeight L τ‖)) ≤ M) (n : ℕ) :
      ‖E r s n F-E r s n G‖ ≤ 2*Real.exp (-R)*M := by
    have hphysical : physicalRates (qN L (n+1)) (scaledRates L (n+1) u v r s) :=
      rootRates_physical (scaledRoots_physical hL (Nat.succ_pos n) hr hs)
    simp only [E,← Finset.sum_sub_distrib,← mul_sub]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ τ : Configuration (n+1), (asepMass (qN L (n+1)) (scaledRates L (n+1) u v r s) τ)*
          (2*Real.exp (-R)*Real.exp ((B+1)*‖interpolatedHeight L τ‖)) := Finset.sum_le_sum fun τ _ => by
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (asepMass_nonneg hphysical τ)]
        exact mul_le_mul_of_nonneg_left (hpoint n _) (asepMass_nonneg hphysical τ)
      _ = (2*Real.exp (-R))*asepExpectation (qN L (n+1)) (scaledRates L (n+1) u v r s)
          (fun τ : Configuration (n+1) => Real.exp ((B+1)*‖interpolatedHeight L τ‖)) := by
        rw [asepExpectation,Finset.mul_sum]
        exact Finset.sum_congr rfl fun τ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hM _ (Nat.succ_pos n)) (by positivity)
  filter_upwards [(Metric.tendsto_nhds.mp hEG) (ε/2) (by positivity)] with n hn
  simp only [dist_zero_right] at hn ⊢
  simp only [scaledTransferRatio_eq_meshExpectation hL (Nat.succ_pos n)]
  change ‖E r s n F-E 1 1 n F‖ < ε
  have h := dist_triangle4 (E r s n F) (E r s n G) (E 1 1 n G) (E 1 1 n F)
  simp only [dist_eq_norm] at h
  rw [norm_sub_rev (E 1 1 n G) (E 1 1 n F)] at h
  linarith only [h,hn,hEF hr hs hM n,hEF zero_lt_one zero_lt_one hM' n,hsmall]

theorem scaledTransferRatio_tendstoUniformlyOn_auxiliary {L u v r s : ℝ} {d : ℕ} (hL : 0 < L)
    (hu : 0 < u+v) (hr : 0 < r) (hs : 0 < s) (p : Partition L d) {K : Set (Fin d → ℂ)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n lam => scaledTransferRatio p (n+1) u v r s lam)
      (fun lam => brownianNumerator p u v lam / (brownianZ L u v:ℂ)) atTop K := by
  have h : TendstoUniformlyOn (fun n lam => scaledTransferRatio p (n+1) u v r s lam -
      scaledTransferRatio p (n+1) u v 1 1 lam) (fun _ => 0) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    by_contra! hf
    obtain ⟨ε,hε,hbad⟩ := hf
    have hab (n : ℕ) := frequently_atTop.mp hbad n
    obtain ⟨_,_,w,hw,_⟩ := hab 0
    obtain ⟨T,hT⟩ := hK.isBounded.exists_norm_le
    classical
    let P (n : ℕ) (lam : Fin d → ℂ) := lam ∈ K ∧ ε ≤ dist (0:ℂ)
      (scaledTransferRatio p (n+1) u v r s lam-scaledTransferRatio p (n+1) u v 1 1 lam)
    let z (n : ℕ) := if h : ∃ lam, P n lam then Classical.choose h else w
    have hz (n : ℕ) : z n ∈ K := by
      by_cases h : ∃ lam, P n lam
      · simpa only [z,dite_eq_left h] using (show P n (Classical.choose h) from Classical.choose_spec h).1
      · simpa [z,h] using hw
    have ht := aux_mesh_diff_tendsto hL hu hr hs p z (fun n => hT _ (hz n))
    have he := (Metric.tendsto_nhds.mp ht) ε hε
    obtain ⟨m,hm⟩ := eventually_atTop.mp he
    obtain ⟨n,hn,lam,hlam,hbad'⟩ := hab m
    have ha : ∃ lam, P n lam := ⟨lam,hlam,hbad'⟩
    have hb := (show P n (Classical.choose ha) from Classical.choose_spec ha).2
    have hc := hm n hn
    simp only [z,dite_eq_left ha] at hc
    exact (not_lt.mpr hb) (by simpa only [dist_comm] using hc)
  have ht := scaledTransferRatio_tendstoUniformlyOn_liggett hL p u v hK
  rw [Metric.tendstoUniformlyOn_iff] at h ht ⊢
  intro ε hε
  filter_upwards [h (ε/2) (by positivity),ht (ε/2) (by positivity)] with n hn hm lam hlam
  have h₁ := hn lam hlam
  have h₂ := hm lam hlam
  rw [dist_comm,dist_zero_right,← dist_eq_norm] at h₁
  refine (dist_triangle _ (scaledTransferRatio p (n+1) u v 1 1 lam) _).trans_lt ?_
  rw [dist_comm (scaledTransferRatio p (n+1) u v 1 1 lam)
    (scaledTransferRatio p (n+1) u v r s lam)]
  linarith only [h₁,h₂]

theorem asepLimit : ASEPLimitClaim :=
  asepLimit_of_auxiliary finiteTransfer (fun _ _ _ _ hu hr hs =>
    ⟨weakProfileLimit_auxiliary zero_lt_one hu hr hs, fun p _ hK =>
      scaledTransferRatio_tendstoUniformlyOn_auxiliary zero_lt_one hu hr hs p hK⟩)

end KPZJT
