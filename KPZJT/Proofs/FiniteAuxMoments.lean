import KPZJT.Proofs.FiniteReservoir

open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace KPZJT

private theorem coinWeight_logistic {x : ℝ} (b : Bool) :
    coinWeight (reservoirDensity (Real.exp (-2*x))) b = Real.exp (x*spin b)/(2*Real.cosh x) := by
  rw [Real.cosh_eq,show 2*((Real.exp x+Real.exp (-x))/2) = Real.exp x+Real.exp (-x) by ring]
  have h₀ : 0 < 1+Real.exp (-2*x) := by positivity
  have h₁ : 0 < Real.exp x+Real.exp (-x) := by positivity
  have h₂ : Real.exp x*Real.exp (-2*x) = Real.exp (-x) := by rw [← Real.exp_add]; congr 1; ring
  rw [neg_mul] at h₂
  cases b
  · simp only [coinWeight,reservoirDensity,spin,Bool.false_eq_true,ite_false,mul_neg_one]
    field_simp
    linear_combination (norm := ring) h₂
  · simp only [coinWeight,reservoirDensity,spin,ite_true,mul_one]
    field_simp
    linear_combination (norm := ring) -h₂

theorem reservoirMass_le_fair_exp {L : ℝ} {N : ℕ} (hN : 0 < N) (a : ℝ) (τ : Configuration N) :
    reservoirMass (reservoirDensity ((qN L N)^a)) τ ≤
      ((2:ℝ)^N)⁻¹ * Real.exp (|a| * ‖interpolatedHeight L τ‖) := by
  let x := epsilonN L N/2*a
  have hq : (qN L N)^a = Real.exp (-2*x) := by
    rw [qN,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    congr 1
    unfold x
    ring
  have hX : x*(∑ i : Fin N, spin (τ i)) = a*pathEnd (interpolatedHeight L τ) := by
    have he : (1:unitInterval) = walkGridPoint N N := by
      apply Subtype.ext
      rw [walkGridPoint_val hN le_rfl,div_self (Nat.cast_ne_zero.mpr hN.ne')]
      rfl
    rw [pathEnd,he,interpolatedHeight_at_grid hN le_rfl,discreteHeight_real_eq_spinSum τ le_rfl,spinSum_end]
    unfold x
    ring
  simp only [reservoirMass,hq,coinWeight_logistic,Finset.prod_div_distrib,← Real.exp_sum,← Finset.mul_sum,
    Finset.prod_const,hX]
  rw [div_eq_inv_mul]
  apply mul_le_mul
  · apply inv_anti₀ (pow_pos (show 0 < (2:ℝ) by norm_num) N)
    rw [Finset.card_univ,Fintype.card_fin]
    exact pow_le_pow_left₀ (show 0 ≤ (2:ℝ) by norm_num) (show (2:ℝ) ≤ 2*Real.cosh x by
      linarith [Real.one_le_cosh x]) N
  · exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((interpolatedHeight L τ).norm_coe_le_norm 1) (abs_nonneg _)))
  · exact (Real.exp_pos _).le
  · positivity

theorem reservoir_exp_norm_bound {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) (u : ℝ)
    {a : ℝ} (ha : 0 ≤ a) :
    (∑ τ : Configuration N, reservoirMass (reservoirDensity ((qN L N)^u)) τ *
      Real.exp (a*‖interpolatedHeight L τ‖)) ≤
      Real.exp ((|u|+a)*Real.sqrt L) * (1+2*Real.exp (2*(|u|+a)^2*L)) := by
  refine (Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_right
    (reservoirMass_le_fair_exp hN u τ) (Real.exp_pos _).le).trans ?_
  have h := fairWords_exp_norm_interpolatedHeight_le hL hN (by positivity : 0 ≤ |u|+a)
  rw [fairWords,integral_uniform_fintype] at h
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,smul_eq_mul] at h
  simp_rw [mul_assoc,← Real.exp_add,← add_mul,← Finset.mul_sum]
  simpa only [mul_assoc] using h

theorem interpolatedHeight_mono {L : ℝ} {N : ℕ} : Monotone (interpolatedHeight L : Configuration N → Profile) := by
  intro τ η h t
  change (epsilonN L N/2)*∑ i : Fin N, spin (τ i)*min 1 (max 0 ((N:ℝ)*(t:ℝ)-i.val)) ≤ _
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by unfold epsilonN; positivity)
  have hi := h i
  change _ ≤ spin (η i)*min 1 (max 0 ((N:ℝ)*(t:ℝ)-i.val))
  apply mul_le_mul_of_nonneg_right _ (le_min zero_le_one (le_max_left _ _))
  cases ht : τ i <;> cases he : η i <;> simp_all [spin]
  exact ((by decide : ¬ true ≤ false) hi).elim

noncomputable def profileMaximum (f : Profile) : ℝ := sSup (range f)

private theorem profile_le_maximum (f : Profile) (t : unitInterval) : f t ≤ profileMaximum f :=
  le_csSup (isCompact_range f.continuous).bddAbove (mem_range_self t)

private theorem profileMaximum_mono : Monotone profileMaximum := by
  intro f g h
  apply csSup_le (range_nonempty f)
  rintro _ ⟨t,rfl⟩
  exact (h t).trans (profile_le_maximum g t)

private theorem profileMaximum_le_norm (f : Profile) : profileMaximum f ≤ ‖f‖ := by
  apply csSup_le (range_nonempty f)
  rintro _ ⟨t,rfl⟩
  exact f.apply_le_norm t

private theorem norm_le_maximum (f : Profile) : ‖f‖ ≤ max (profileMaximum f) (profileMaximum (-f)) := by
  apply (ContinuousMap.norm_le_of_nonempty _).mpr
  intro t
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨neg_le.mp ((profile_le_maximum (-f) t).trans (le_max_right _ _)),
    (profile_le_maximum f t).trans (le_max_left _ _)⟩

theorem aux_exp_norm_bound {L u v r s : ℝ} (hL : 0 < L) (hu : 0 < u+v) (hr : 0 < r) (hs : 0 < s)
    (a : ℝ) (ha : 0 ≤ a) : ∃ M : ℝ, ∀ N : ℕ, 0 < N →
    asepExpectation (N := N) (qN L N) (scaledRates L N u v r s)
      (fun τ => Real.exp (a*‖interpolatedHeight L τ‖)) ≤ M := by
  let M (b : ℝ) := Real.exp ((|b|+a)*Real.sqrt L) * (1+2*Real.exp (2*(|b|+a)^2*L))
  refine ⟨M u + M (-v),?_⟩
  intro N hN
  let U (τ : Configuration N) := Real.exp (a*profileMaximum (interpolatedHeight L τ))
  let D (τ : Configuration N) := Real.exp (a*profileMaximum (-interpolatedHeight L τ))
  have hU : Monotone U := fun τ η h => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (profileMaximum_mono (interpolatedHeight_mono h)) ha)
  have hD : Monotone (-D) := by
    intro τ η h
    exact neg_le_neg (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (profileMaximum_mono (neg_le_neg (interpolatedHeight_mono h))) ha))
  obtain ⟨_,huB⟩ := scaledExpectation_reservoir_bounds hL hN hu hr hs hU
  obtain ⟨hdB,_⟩ := scaledExpectation_reservoir_bounds hL hN hu hr hs hD
  have hp : physicalRates (qN L N) (scaledRates L N u v r s) :=
    rootRates_physical (scaledRoots_physical (u := u) (v := v) hL hN hr hs)
  have hpoint (τ : Configuration N) : Real.exp (a*‖interpolatedHeight L τ‖) ≤ U τ + D τ := by
    have hh := norm_le_maximum (interpolatedHeight L τ)
    rcases le_total (profileMaximum (interpolatedHeight L τ)) (profileMaximum (-interpolatedHeight L τ)) with h|h
    · rw [max_eq_right h] at hh
      exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh ha)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    · rw [max_eq_left h] at hh
      exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh ha)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  have hU' (τ : Configuration N) : U τ ≤ Real.exp (a*‖interpolatedHeight L τ‖) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (profileMaximum_le_norm _) ha)
  have hD' (τ : Configuration N) : D τ ≤ Real.exp (a*‖interpolatedHeight L τ‖) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((profileMaximum_le_norm _).trans_eq (norm_neg _)) ha)
  unfold asepExpectation at huB hdB ⊢
  simp only [Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,neg_le_neg_iff] at hdB
  refine (Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hpoint τ) (asepMass_nonneg hp τ)).trans ?_
  simp only [mul_add,Finset.sum_add_distrib]
  have hρ (x : ℝ) : 0 ≤ reservoirDensity ((qN L N)^x) ∧ reservoirDensity ((qN L N)^x) ≤ 1 := by
    have hh : 0 < (qN L N)^x := Real.rpow_pos_of_pos (Real.exp_pos _) x
    exact ⟨inv_nonneg.mpr (by positivity),inv_le_one_of_one_le₀ (by linarith)⟩
  apply add_le_add
  · exact huB.trans ((Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hU' τ)
        (reservoirMass_nonneg (hρ u).1 (hρ u).2 τ)).trans
      (reservoir_exp_norm_bound hL hN u ha))
  · exact hdB.trans ((Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hD' τ)
        (reservoirMass_nonneg (hρ (-v)).1 (hρ (-v)).2 τ)).trans
      (reservoir_exp_norm_bound hL hN (-v) ha))

end KPZJT
