import KPZJT.Proofs.BarnesReflectedPart
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Real
namespace KPZJT

private theorem signed_transition_strip (x w z : ℂ) (a b : Bool) :
    |(barnesSignedTransition x w z a b).re| ≤ (‖x‖+|w.re|+|z.re|)/2 ∧
    |(barnesSignedTransition x w z a b).im| ≤ (‖x‖+|w.im|+|z.im|)/2 := by
  have hsign (a : Bool) (x : ℂ) :
      |(barnesSign a*x).re| = |x.re| ∧ |(barnesSign a*x).im| = |x.im| := by
    cases a <;> simp [barnesSign]
  simp only [barnesSignedTransition,Complex.div_ofNat_re,Complex.div_ofNat_im,
    Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,abs_div,abs_of_pos (two_pos : (0:ℝ) < 2)]
  constructor
  · gcongr
    refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add ?_ (hsign a w).1.le))
      (hsign b z).1.le)
    rw [abs_neg]; exact Complex.abs_re_le_norm _
  gcongr
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add ?_ (hsign a w).2.le))
    (hsign b z).2.le)
  rw [abs_neg]; exact Complex.abs_im_le_norm _

theorem reflected_transition_bound {D B η : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B) (hη : 0 < η) :
    ∃ C ≥ (0:ℝ), ∀ (x w z : ℂ) (b : Bool), ‖x‖ ≤ D → |w.re| ≤ B → |z.re| ≤ B →
      (∀ a (n : ℕ), η ≤ dist (barnesSignedTransition x w z a (!b)) (-(n : ℂ))) →
      ‖barnesReflectedTransition x w z b‖ ≤ C * Real.exp (π * (|w.im| + |z.im|)) := by
  obtain ⟨M,hM,hm⟩ := norm_Gamma_bdd_on_strip (B := D+2*B+1) (by positivity) hη
  obtain ⟨K,hK,hk⟩ := reciprocalGamma_exp_bound (D+2*B+1) (by positivity)
  refine ⟨π^2*K^2*M^2*Real.exp (π*D),by positivity,?_⟩
  intro x w z b hx hw hz hgap
  have hr (a c) : |(barnesSignedTransition x w z a c).re| ≤ D+2*B := by
    linarith [(signed_transition_strip x w z a c).1]
  have hg (a) : ‖Complex.Gamma (barnesSignedTransition x w z a (!b))‖ ≤ M :=
    hm _ (by linarith [hr a (!b)]) (hgap a)
  let T := π * ((D + |w.im| + |z.im|)/2)
  have hi (a) : ‖reciprocalGamma (1-barnesSignedTransition x w z a b)‖ ≤ K*Real.exp T := by
    refine (hk _ ?_).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK)
    · rw [Complex.sub_re,Complex.one_re]
      exact (abs_sub ..).trans (by rw [abs_one,add_comm]; linarith [hr a b])
    rw [Complex.sub_im,Complex.one_im,zero_sub,abs_neg]
    exact mul_le_mul_of_nonneg_left ((signed_transition_strip x w z a b).2.trans
      (by linarith)) Real.pi_pos.le
  simp only [barnesReflectedTransition,barnesHalfTransition,Fintype.prod_bool,norm_mul,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  refine le_trans (b := π^2*(K*Real.exp T*(K*Real.exp T))*(M*M)) ?_ ?_
  · exact mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul (hi true) (hi false) (norm_nonneg _) (by positivity)) (by positivity))
      (mul_le_mul (hg true) (hg false) (norm_nonneg _) hM) (by positivity) (by positivity)
  rw [mul_mul_mul_comm K _ K _,← Real.exp_add,show T + T = π*D + π*(|w.im|+|z.im|) by unfold T;ring,
    Real.exp_add]
  exact le_of_eq (by ring)

theorem barnes_transition_stable {x δ w z : ℂ} {η : ℝ} (hx : x ∈ Metric.closedBall δ η)
    {a b : Bool} {n : ℕ} (hg : η ≤ dist (barnesSignedTransition δ w z a b) (-(n : ℂ))) :
    η / 2 ≤ dist (barnesSignedTransition x w z a b) (-(n : ℂ)) := by
  have ht : dist (barnesSignedTransition δ w z a b) (barnesSignedTransition x w z a b) ≤ η/2 := by
    rw [dist_eq_norm,show barnesSignedTransition δ w z a b - barnesSignedTransition x w z a b =
      (x-δ)/2 by unfold barnesSignedTransition; ring,norm_div,Complex.norm_ofNat,← dist_eq_norm]
    exact div_le_div_of_nonneg_right (Metric.mem_closedBall.mp hx) zero_le_two
  linarith [dist_triangle (barnesSignedTransition δ w z a b) (barnesSignedTransition x w z a b)
    (-(n : ℂ))]

end KPZJT
