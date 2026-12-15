import KPZJT.Proofs.CircleSine
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Real
namespace KPZJT.Geometry.PartitionMass

variable {σ a r t : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {c y M : ℝ} {F : ℂ → ℂ}

theorem coefficient (hc : c ∈ interior (integrableExpSet X μ))
    (h : F =ᶠ[𝓝 (c:ℂ)] complexMGF X μ) (n : ℕ) :
    iteratedDeriv n F (c:ℂ) =
      ((∫ ω, X ω ^ n * Real.exp (c * X ω) ∂μ : ℝ) : ℂ) := by
  rw [h.iteratedDeriv_eq n,iteratedDeriv_complexMGF (by simpa using hc),← integral_complex_ofReal]
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_exp]

def summand (X : Ω → ℝ) (c y : ℝ) (n : ℕ) (ω : Ω) :=
  ((y-c)^n / (n.factorial:ℝ)) * (X ω^n * Real.exp (c*X ω))

theorem summand_eq (X : Ω → ℝ) (c y : ℝ) (ω : Ω) :
    (∑' n, summand X c y n ω) = Real.exp (y*X ω) := by
  rw [show y*X ω = (y-c)*X ω + c*X ω by ring,Real.exp_add]
  conv => rhs;lhs;rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  rw [← tsum_mul_right]
  apply tsum_congr
  intro n
  unfold summand
  rw [mul_pow]
  ring

theorem positive_taylor (hc : c ∈ interior (integrableExpSet X μ))
    (hn : ∀ ω, 0 ≤ X ω) (hy : c ≤ y)
    (h : F =ᶠ[𝓝 (c:ℂ)] complexMGF X μ)
    (hd : DifferentiableOn ℂ F (Metric.ball (c:ℂ) r)) (hr : (y:ℂ) ∈ Metric.ball (c:ℂ) r)
    (he : F y = M) : (∫ ω, Real.exp (y * X ω) ∂μ) = M := by
  have ht := Complex.hasSum_re (Complex.hasSum_taylorSeries_on_ball hd hr)
  rw [he,Complex.ofReal_re] at ht
  have hh : HasSum (fun n => ∫ ω, summand X c y n ω ∂μ) M := by
    convert ht using 1
    funext n
    dsimp only [summand]
    rw [integral_const_mul,coefficient hc h,smul_eq_mul,smul_eq_mul]
    conv => lhs;rw [← Complex.ofReal_re ((y-c)^n / (n.factorial:ℝ) * _)]
    apply congrArg Complex.re
    push_cast
    ring
  have hi (n) : Integrable (summand X c y n) μ :=
    (integrable_pow_mul_exp_of_mem_interior_integrableExpSet hc n).const_mul _
  have hs : Summable (fun n => ∫ ω, ‖summand X c y n ω‖ ∂μ) := by
    have hp (n ω) : 0 ≤ summand X c y n ω := by
      have := hn ω
      have := sub_nonneg.mpr hy
      unfold summand
      positivity
    simp_rw [Real.norm_of_nonneg (hp ..)]
    exact hh.summable
  rw [← hh.tsum_eq,integral_tsum_of_summable_integral_norm hi hs]
  simp_rw [summand_eq]

theorem mgf_germ (hc : c ∈ interior (integrableExpSet X μ))
    (hd : AnalyticAt ℂ F (c:ℂ)) (he : ∀ᶠ t : ℝ in 𝓝 c, F (t:ℂ) = (mgf X μ t : ℂ)) :
    F =ᶠ[𝓝 (c:ℂ)] complexMGF X μ := by
  apply (hd.frequently_eq_iff_eventually_eq (analyticAt_complexMGF (by simpa using hc))).mp
  have ht : Tendsto Complex.ofReal (𝓝[<] c) (𝓝[≠] (c:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(Complex.continuous_ofReal.tendsto c).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact Complex.ofReal_injective.ne (ne_of_lt ht)
  apply ht.frequently
  exact (((he.filter_mono nhdsWithin_le_nhds).mono fun t hh =>
    hh.trans (complexMGF_ofReal t).symm)).frequently

end KPZJT.Geometry.PartitionMass
