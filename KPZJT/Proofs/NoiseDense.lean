import KPZJT.Proofs.NoiseIdentify
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

open scoped ComplexConjugate
open Complex (I)

variable {μ : Measure Ω} {G : Ω → ℂ} {X : RV}

theorem Cyl.neg (h : Cyl X) : Cyl (-X) := by simpa using h.smul (-1)

theorem phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  simpa using phase_sub 0 x

theorem phase_integrable (hx : Cyl X) (hg : Integrable G μ) :
    Integrable (fun ω => phase (X ω) * G ω) μ := by
  apply hg.norm.mono'
    ((phase_meas.comp hx.linear.meas).aestronglyMeasurable.mul hg.aestronglyMeasurable)
  exact ae_of_all _ fun _ => by simp

theorem phase_re_zero [IsFiniteMeasure μ] (hg : Integrable G μ)
    (h : ∀ X, Cyl X → (∫ ω, phase (X ω) * G ω ∂μ) = 0) :
    (fun ω => (G ω).re) =ᵐ[μ] 0 := by
  apply phase_real_unique (show Integrable (fun ω => (G ω).re) μ from hg.re)
  intro X hx
  let H ω := conj (phase ((-X) ω) * G ω)
  have hi : Integrable H μ :=
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp (phase_integrable hx.neg hg))
  have he (ω : Ω) : phase (X ω) * ((G ω).re : ℂ) = (2:ℂ)⁻¹ * (phase (X ω)*G ω + H ω) := by
    simp only [H,Pi.neg_apply,phase_neg,map_mul,starRingEnd_self_apply]
    rw [← mul_add,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  simp_rw [he]
  rw [integral_const_mul,integral_add (phase_integrable hx hg) hi,h X hx]
  unfold H
  rw [integral_conj,h _ hx.neg]
  simp

theorem phase_complex_unique [IsFiniteMeasure μ] (hg : Integrable G μ)
    (h : ∀ X, Cyl X → (∫ ω, phase (X ω) * G ω ∂μ) = 0) : G =ᵐ[μ] 0 := by
  have hr := phase_re_zero hg h
  have hi := phase_re_zero (hg.mul_const (-I)) (by
    intro X hx
    simp only [← mul_assoc,integral_mul_const,h _ hx,zero_mul])
  filter_upwards [hr,hi] with ω h1 h2
  apply Complex.ext
  · exact h1
  simpa using h2

def trig (μ : Measure Ω) : Submodule ℂ (Lp ℂ 2 μ) where
  carrier := {g | ∃ (ι : Type) (_ : Fintype ι) (X : ι → RV) (z : ι → ℂ),
    (∀ i, Cyl (X i)) ∧ g =ᵐ[μ] polynomial X z}
  zero_mem' := by
    refine ⟨Empty,inferInstance,fun _ => 0,fun _ => 0,fun _ => Cyl.zero,?_⟩
    refine (Lp.coeFn_zero ℂ 2 μ).trans (ae_of_all _ fun ω => ?_)
    simp [polynomial]
  add_mem' := by
    rintro g h ⟨ι,fi,X,z,hx,he⟩ ⟨κ,fk,Y,w,hy,hf⟩
    refine ⟨ι ⊕ κ,inferInstance,Sum.elim X Y,Sum.elim z w,Sum.rec hx hy,?_⟩
    filter_upwards [Lp.coeFn_add g h,he,hf] with ω ha hb hc
    rw [ha,Pi.add_apply,hb,hc]
    simp [polynomial,Fintype.sum_sum_type]
  smul_mem' := by
    rintro c g ⟨ι,fi,X,z,hx,he⟩
    refine ⟨ι,fi,X,fun i => c * z i,hx,?_⟩
    filter_upwards [Lp.coeFn_smul c g,he] with ω ha hb
    simp [ha,hb,polynomial,Finset.mul_sum,mul_assoc]

theorem phase_trig [IsFiniteMeasure μ] (h : Cyl X) :
    ∃ g ∈ trig μ, g =ᵐ[μ] fun ω => phase (X ω) := by
  have hm : MemLp (fun ω => phase (X ω)) 2 μ :=
    (memLp_const (1:ℝ)).mono' ((phase_meas.comp h.linear.meas).aestronglyMeasurable)
      (ae_of_all _ fun ω => (phase_norm _).le)
  refine ⟨hm.toLp _,⟨Unit,inferInstance,fun _ => X,fun _ => 1,fun _ => h,?_⟩,hm.coeFn_toLp⟩
  refine hm.coeFn_toLp.trans (ae_of_all _ fun ω => ?_)
  simp [polynomial]

theorem trig_dense (μ : Measure Ω) [IsFiniteMeasure μ] : (trig μ).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff,Submodule.eq_bot_iff]
  intro g hg
  apply Lp.ext
  refine EventuallyEq.trans (phase_complex_unique ((Lp.memLp g).integrable (by norm_num)) ?_)
    (Lp.coeFn_zero ..).symm
  intro X hX
  obtain ⟨f,hf,he⟩ := phase_trig (μ := μ) hX.neg
  have hh := (Submodule.mem_orthogonal _ g).mp hg f ((trig μ).le_topologicalClosure hf)
  rw [L2.inner_def] at hh
  refine (integral_congr_ae ?_).trans hh
  filter_upwards [he] with ω hω
  rw [RCLike.inner_apply,hω,Pi.neg_apply,phase_neg,starRingEnd_self_apply,mul_comm]

end KPZJT.Robin
