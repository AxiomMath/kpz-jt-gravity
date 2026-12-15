import KPZJT.Proofs.PathWeights

noncomputable section
open MeasureTheory ProbabilityTheory
namespace KPZJT

variable {L : ℝ} {d : ℕ}

def bridgeStep (t : ℝ) (lam : ℂ) (a b : Plane) (f : Profile) : ℂ :=
  Complex.exp (lam * (jtHeight b - jtHeight a : ℝ)) *
    (Real.exp (-Real.exp (-a.1) * pathArea t (-bridgeChart (b.1 - a.1) f)) : ℂ)

theorem bridgeStep_integral {t : ℝ} (ht : 0 < t) (lam : ℂ) (a b : Plane) :
    (planePDF t (b-a) : ℂ) * (∫ f, bridgeStep t lam a b f ∂wienerLaw t 2) =
      tiltedJtKernel lam t a b := by
  unfold bridgeStep tiltedJtKernel jtKernel
  rw [integral_const_mul, integral_complex_ofReal, planePDF_heat ht, liouvilleKernel_bridge]
  push_cast
  ring

theorem sampleWeight_fromBridges (p : Partition L d) (u v : ℂ) (lam : Fin d → ℂ)
    (w : AmplitudePoints d) (f : Fin d → Profile) :
    sampleWeight p u v lam (fromBridges (w,f)) =
      Complex.exp (-u*w.1 - v*(amplitudeVertices (positions w) (Fin.last d)).1) *
        ∏ i, bridgeStep (p.width i) (lam i) (amplitudeVertices (positions w) i.castSucc)
          (amplitudeVertices (positions w) i.succ) (f i) := by
  simp only [sampleWeight, sampleKilling, sampleVertex, step_fromBridges]
  refine congrArg (fun z : ℂ => Complex.exp (-u*w.1 - v*(amplitudeVertices (positions w) (Fin.last d)).1) * z) ?_
  apply Finset.prod_congr rfl
  intro i _
  have he := positions_step w i
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simp only [Prod.fst_sub, Prod.snd_sub] at h₁ h₂
  have hh : jtHeight (amplitudeVertices (positions w) i.succ) -
      jtHeight (amplitudeVertices (positions w) i.castSucc) =
      ((w.2 i).1 + (w.2 i).2) / 2 := by
    unfold jtHeight
    rw [← h₁, ← h₂]
    ring
  rw [bridgeStep, hh, h₁]
  simp [fromBridges, pathEnd, bridgeChart]

def bridgeMarginal (p : Partition L d) (u v : ℂ) (lam : Fin d → ℂ) (w : AmplitudePoints d) :=
  ∫ f, sampleWeight p u v lam (fromBridges (w,f)) ∂tracesLaw p

theorem bridgeMarginal_density (p : Partition L d) (u v : ℂ) (lam : Fin d → ℂ)
    (w : AmplitudePoints d) :
    (stepDensity p w.2 : ℂ) * bridgeMarginal p u v lam w =
      amplitudeIntegrand p u v lam (positions w) := by
  unfold bridgeMarginal tracesLaw
  simp_rw [sampleWeight_fromBridges]
  rw [integral_const_mul, integral_fintype_prod_eq_prod
    (fun i => bridgeStep (p.width i) (lam i) (amplitudeVertices (positions w) i.castSucc)
      (amplitudeVertices (positions w) i.succ)), mul_left_comm, stepDensity,
    Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  simp only [amplitudeIntegrand]
  refine congrArg (fun z : ℂ => Complex.exp (-u*w.1 - v*(amplitudeVertices (positions w) (Fin.last d)).1) * z) ?_
  apply Finset.prod_congr rfl
  intro i _
  have h := bridgeStep_integral (p.width_pos i) (lam i)
    (amplitudeVertices (positions w) i.castSucc) (amplitudeVertices (positions w) i.succ)
  rw [positions_step] at h
  exact h

theorem amplitude_bridge_identity : AmplitudeBridgeIdentity := by
  intro L hL d p u v lam hs
  obtain ⟨hi, he⟩ := sampleWeight_integral hL p u v lam hs
  have hm := sampleWeight_measurable p u v lam
  have hp := mp_fromBridges p
  have hf := (hp.integrable_comp hm.aestronglyMeasurable).mpr hi
  have hg : Integrable (bridgeMarginal p u v lam) (stepLaw p) := hf.integral_prod_left
  obtain ⟨hi', he'⟩ := stepLaw_transfer p _ hg
  simp_rw [bridgeMarginal_density] at hi' he'
  have ha := (continuous_amplitudeIntegrand p u v lam).measurable
  refine ⟨(positions_preserving.integrable_comp ha.aestronglyMeasurable).mp hi', ?_⟩
  rw [ordinaryAmplitude, ← mp_integral positions_preserving ha, he', ← he,
    ← mp_integral hp hm, integral_prod _ (show Integrable
      (fun z => sampleWeight p u v lam (fromBridges z)) _ from hf)]
  rfl

theorem amplitudeClaim_of_fk (fk : FeynmanKacClaim) : AmplitudeClaim :=
  amplitudeClaim_of_bridge fk amplitude_bridge_identity amplitude_divergence

end KPZJT
