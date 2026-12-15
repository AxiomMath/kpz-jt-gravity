import KPZJT.Proofs.FlowRemainder
noncomputable section
open MeasureTheory Set Filter TauCeti.Semigroups
open scoped Topology LinearPMap NNReal
namespace KPZJT.FK.Frame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [FiniteDimensional ℝ E]
    (F : Frame E)

def grad (f : Test E) := (f.D F.e).vec + (f.D F.d).vec

def infinitesimal (k : ℝ) (f : Test E) : SpectralL2 E :=
  (2*k^2) • f.vec + (-2*k) • F.grad f + (F.laplace f - F.potential f)

theorem average_expansion (k : ℝ) (f : Test E) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    F.average k t f.vec = Real.exp (2*k^2*t) • f.vec +
      (-2*k*t*Real.exp (2*k^2*t)) • F.grad f +
      t • ∫ b, F.rem k f (Real.sqrt t) b ∂law 1 := by
  let r := Real.sqrt t
  have hr : |r| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff]
    exact ⟨zero_le_one,by simpa using ht'⟩
  have h0 : r ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have h1 : Integrable (fun b => Real.exp (r * slope k b) • f.vec) (law 1) :=
    (Integrable.of_integral_ne_zero ((exp_integral k r).trans_ne (Real.exp_ne_zero _))).smul_const _
  have h2 : Integrable (fun b => r • (Real.exp (r * slope k b) • F.d1 f b)) (law 1) :=
    (F.weighted_d1 k r f).1.smul r
  have h3 : Integrable (fun b => r^2 • F.rem k f r b) (law 1) :=
    (F.rem_integrable k f hr h0).smul (r^2)
  rw [average_scaled _ _ _ ht.le]
  simp_rw [rem_expansion]
  change (∫ b, Real.exp (r * slope k b) • f.vec + r • (Real.exp (r * slope k b) • F.d1 f b) +
      r^2 • F.rem k f r b ∂law 1) = _
  rw [integral_add (h1.fun_add h2) h3, integral_add h1 h2, integral_smul_const, integral_smul,
    integral_smul, exp_integral, (F.weighted_d1 k r f).2, smul_smul, show r^2 = t from
      Real.sq_sqrt ht.le]
  rw [show r * (-2*k*r*Real.exp (2*k^2*t)) = -2*k*t*Real.exp (2*k^2*t) by
    calc
      _ = -2*k*r^2*Real.exp (2*k^2*t) := by ring
      _ = _ := by rw [show r^2 = t from Real.sq_sqrt ht.le]]
  rfl

theorem average_deriv (k : ℝ) (f : Test E) :
    Tendsto (fun t : ℝ => (1/t) • ((F.semigroup k).realOperator t f.vec - f.vec))
      (𝓝[>] 0) (𝓝 (F.infinitesimal k f)) := by
  have h₁ : Tendsto (fun t : ℝ => t⁻¹*(Real.exp (2*k^2*t)-1)) (𝓝[>] 0) (𝓝 (2*k^2)) := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul (2*k^2)).exp).tendsto_slope_zero_right
  have h₂ : Tendsto (fun t : ℝ => -2*k*Real.exp (2*k^2*t)) (𝓝[>] 0) (𝓝 (-2*k)) := by
    have h : Continuous (fun t : ℝ => -2*k*Real.exp (2*k^2*t)) := by fun_prop
    simpa using (h.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have h₃ := (F.integral_rem_limit k f).comp Real.tendsto_sqrt_nhdsGT_zero
  apply ((h₁.smul_const f.vec |>.add (h₂.smul_const (F.grad f))).add h₃).congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds zero_lt_one)] with t ht ht'
  have hp : 0 < t := ht
  rw [StronglyContinuousSemigroup.realOperator_def, semigroup_apply, Real.coe_toNNReal _ hp.le,
    F.average_expansion k f hp (show t < 1 from ht').le, one_div, Function.comp_apply]
  generalize Real.exp (2*k^2*t) = c
  generalize (∫ b, F.rem k f (Real.sqrt t) b ∂law 1) = y
  rw [show -2*k*c = t⁻¹*(-2*k*t*c) by field_simp]
  conv_lhs => rhs; rw [← one_smul ℝ y, ← inv_mul_cancel₀ hp.ne']
  module

def generator (k : ℝ) : SpectralL2 E →ₗ.[ℂ] SpectralL2 E :=
  (F.semigroup k).complexGenerator (F.complexLinear k)

theorem generator_closed (k : ℝ) : (F.generator k).IsClosed :=
  (F.semigroup k).isClosed_complexGenerator _

theorem generator_on_test (k : ℝ) (f : Test E) :
    (f.vec, F.infinitesimal k f) ∈ (F.generator k).graph := by
  have h := F.average_deriv k f
  have hm := ((F.semigroup k).mem_domain_iff_tendsto f.vec).mpr ⟨_, h⟩
  apply (F.generator k).mem_graph_iff.mpr
  exact ⟨⟨f.vec, hm⟩,rfl,tendsto_nhds_unique ((F.semigroup k).generator_tendsto ⟨f.vec,hm⟩) h⟩

theorem growth (k : ℝ) : (F.semigroup k).HasGrowthBound (2*k^2) 1 := by
  constructor
  · exact le_rfl
  intro t ht
  rw [one_mul, StronglyContinuousSemigroup.realOperator_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro f
  rw [semigroup_apply, Real.coe_toNNReal _ ht]
  exact F.avg_norm k t ht f

end KPZJT.FK.Frame
