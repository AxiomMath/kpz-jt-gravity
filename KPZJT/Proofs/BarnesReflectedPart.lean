import KPZJT.Proofs.BarnesReflectedAnalytic
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Real
namespace KPZJT

theorem barnes_transition_part_split (δ w z : ℂ)
    (hG : ∀ a b : Bool, barnesSignedTransition δ w z a b ∉ nonpositiveIntegers) :
    reciprocalGamma z * reciprocalGamma (-z) *
      (∏ a : Bool, ∏ b : Bool, Complex.Gamma (barnesSignedTransition δ w z a b)) =
    (-z) / (π : ℂ) * (barnesReflectedPart δ w z false - barnesReflectedPart δ w z true) := by
  by_cases hδ : Complex.sin ((π:ℂ)*δ) = 0
  · let T := fun x => reciprocalGamma z * reciprocalGamma (-z) *
      (∏ a : Bool, ∏ b : Bool, Complex.Gamma (barnesSignedTransition x w z a b))
    have ht : DifferentiableAt ℂ T δ := by
      have hg (a b : Bool) : DifferentiableAt ℂ
          (fun x => Complex.Gamma (barnesSignedTransition x w z a b)) δ :=
        (gamma_analytic_regular (hG a b)).differentiableAt.comp δ
          (f := fun x => barnesSignedTransition x w z a b) (by unfold barnesSignedTransition;fun_prop)
      unfold T
      simp only [Fintype.prod_bool]
      apply DifferentiableAt.fun_mul (differentiableAt_const _)
      exact ((hg true true).fun_mul (hg true false)).fun_mul ((hg false true).fun_mul (hg false false))
    have he : (fun x : ℂ => Complex.sin ((π:ℂ)*x)*T x) =ᶠ[𝓝 δ]
        fun x => -z/(π:ℂ)*(barnesReflectedTransition x w z false - barnesReflectedTransition x w z true) := by
      have hev : ∀ᶠ x in 𝓝 δ, ∀ a b, barnesSignedTransition x w z a b ∉ nonpositiveIntegers := by
        simp only [eventually_all]
        intro a b
        have hc : Continuous (fun x => barnesSignedTransition x w z a b) := by
          unfold barnesSignedTransition;fun_prop
        exact hc.continuousAt.preimage_mem_nhds (gamma_regular_open.mem_nhds (hG a b))
      exact hev.mono fun x hx => barnes_transition_reflection_cross x w z hx
    have h1 : HasDerivAt (fun x : ℂ => Complex.sin ((π:ℂ)*x)) (Complex.cos ((π:ℂ)*δ)*(π:ℂ)) δ := by
      simpa using ((hasDerivAt_id' δ).const_mul (π:ℂ)).csin
    have h2 := ((reflectedDiff_hasDerivAt δ w z false (fun a => hG a _)).sub
      (reflectedDiff_hasDerivAt δ w z true (fun a => hG a _))).const_mul (-z/(π:ℂ))
    have hh := (h1.mul ht.hasDerivAt).unique (h2.congr_of_eventuallyEq he)
    simp only [hδ,zero_mul,add_zero] at hh
    have hn : Complex.cos ((π:ℂ)*δ)*(π:ℂ) ≠ 0 := by
      refine mul_ne_zero ?_ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      rcases Complex.sin_eq_zero_iff_cos_eq.mp hδ with h|h <;> rw [h] <;> norm_num
    simp only [barnesReflectedPart,hδ,ite_true,← sub_div,← mul_div_assoc]
    exact (eq_div_iff hn).mpr ((mul_comm ..).trans hh)
  simp only [barnesReflectedPart,hδ,ite_false,← sub_div]
  rw [barnes_transition_reflection_split δ w z hδ hG,div_mul_eq_div_div]
  ring

end KPZJT
