import KPZJT.Proofs.BarnesReflectedStrip
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Real
namespace KPZJT

theorem barnesReflectedPart_bound (δ : ℂ) {B η : ℝ} (hB : 0 ≤ B) (hη : 0 < η) :
    ∃ C ≥ (0 : ℝ), ∀ (w z : ℂ) (b : Bool), |w.re| ≤ B → |z.re| ≤ B →
    (∀ a (n : ℕ), η ≤ dist (barnesSignedTransition δ w z a (!b)) (-(n : ℂ))) →
    ‖barnesReflectedPart δ w z b‖ ≤ C * Real.exp (Real.pi * (|w.im| + |z.im|)) := by
  obtain ⟨M,hM,hm⟩ := reflected_transition_bound (D:=‖δ‖+η) (by positivity) hB (half_pos hη)
  have he (w z : ℂ) (b : Bool) (hw : |w.re| ≤ B) (hz : |z.re| ≤ B)
      (hg : ∀ a (n : ℕ), η ≤ dist (barnesSignedTransition δ w z a (!b)) (-(n : ℂ)))
      (x : ℂ) (hx : x ∈ Metric.closedBall δ η) :
      HasDerivAt (fun y => barnesReflectedTransition y w z b) (reflectedDiff x w z b) x ∧
      ‖barnesReflectedTransition x w z b‖ ≤ M * Real.exp (π * (|w.im| + |z.im|)) := by
    have hs (a) (n : ℕ) := barnes_transition_stable hx (hg a n)
    constructor
    · apply reflectedDiff_hasDerivAt
      rintro a ⟨n,hn⟩
      have h := hs a n
      change -(n:ℂ) = _ at hn
      rw [hn,dist_self] at h
      exact (half_pos hη).not_ge h
    apply hm x w z b _ hw hz hs
    have hl := Metric.mem_closedBall.mp hx
    rw [dist_eq_norm] at hl
    simpa [add_comm] using (norm_add_le (x-δ) δ).trans (add_le_add_left hl ‖δ‖)
  have hc := Metric.mem_closedBall_self (x:=δ) hη.le
  by_cases hδ : Complex.sin ((π:ℂ)*δ) = 0
  · refine ⟨(M/η) / ‖Complex.cos ((π:ℂ)*δ)*(π:ℂ)‖, by positivity, ?_⟩
    intro w z b hw hz hg
    have H := he w z b hw hz hg
    have hd : DifferentiableOn ℂ (fun x => barnesReflectedTransition x w z b)
        (Metric.closedBall δ η) := fun x hx => (H x hx).1.differentiableAt.differentiableWithinAt
    have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hη
      (hd.diffContOnCl_ball subset_rfl) (fun x hx => (H x (Metric.sphere_subset_closedBall hx)).2)
    rw [(H δ hc).1.deriv] at hb
    simp only [barnesReflectedPart,hδ,ite_true,norm_div]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hb (norm_nonneg _)
  refine ⟨M / ‖Complex.sin ((π:ℂ)*δ)‖,by positivity,?_⟩
  intro w z b hw hz hg
  simp only [barnesReflectedPart,hδ,ite_false,norm_div]
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (he w z b hw hz hg δ hc).2 (norm_nonneg _)

end KPZJT
