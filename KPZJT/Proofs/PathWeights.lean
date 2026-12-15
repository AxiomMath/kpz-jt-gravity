import KPZJT.Proofs.PathReference

noncomputable section
open MeasureTheory MeasureTheory.Measure ProbabilityTheory
namespace KPZJT

variable {L : ℝ} {d : ℕ}

def sampleSteps (z : PathSample d) : AmplitudePoints d :=
  (z.1, fun i => (pathEnd (z.2 i).1, (z.2 i).2))

def sampleVertex (z : PathSample d) (i : Fin (d+1)) : Plane :=
  amplitudeVertices (positions (sampleSteps z)) i

theorem measurable_sampleVertex (i : Fin (d+1)) : Measurable (fun z => sampleVertex z i) := by
  have hs : Measurable (sampleSteps (d := d)) := by unfold sampleSteps pathEnd; fun_prop
  exact (continuous_amplitudeVertices i).measurable.comp (positions_preserving.measurable.comp hs)

@[simp] theorem step_fromBridges (w : AmplitudePoints d) (f : Fin d → Profile) :
    sampleSteps (fromBridges (w,f)) = w := by
  ext i <;> simp [sampleSteps, fromBridges, pathEnd, bridgeChart]

theorem vertex_fromPaths (hL : 0 < L) (p : Partition L d) (x : ℝ) {f : Profile}
    (hf : f 0 = 0) (g : Profile) (i : Fin (d+1)) :
    (sampleVertex (fromPaths p ((x,f),g)) i).1 = x + f (p.unitPoint i) := by
  induction i using Fin.induction with
  | zero =>
    have h0 : p.unitPoint 0 = 0 := Subtype.ext (by rw [p.unitPoint_val hL, p.left, zero_div]; rfl)
    simp [sampleVertex, amplitudeVertices, positions, sampleSteps, fromPaths, h0, hf]
  | succ i ih =>
    have h := congrArg Prod.fst (positions_step (sampleSteps (fromPaths p ((x,f),g))) i)
    change (sampleVertex (fromPaths p ((x,f),g)) i.succ).1 -
      (sampleVertex (fromPaths p ((x,f),g)) i.castSucc).1 = pathEnd (p.blockPath i f) at h
    rw [ih, Partition.blockPath_end, Partition.increment] at h
    linarith

def sampleKilling (p : Partition L d) (z : PathSample d) (i : Fin d) : ℝ :=
  -Real.exp (-(sampleVertex z i.castSucc).1) * pathArea (p.width i) (-(z.2 i).1)

def sampleWeight (p : Partition L d) (u v : ℂ) (lam : Fin d → ℂ) (z : PathSample d) : ℂ :=
  Complex.exp (-u*z.1 - v*(sampleVertex z (Fin.last d)).1) *
    ∏ i : Fin d, Complex.exp (lam i * ((pathEnd (z.2 i).1 + (z.2 i).2 : ℝ) / 2 : ℝ)) *
      (Real.exp (sampleKilling p z i) : ℂ)

theorem sampleWeight_measurable (p : Partition L d) (u v : ℂ) (lam : Fin d → ℂ) :
    Measurable (sampleWeight p u v lam) := by
  have hm := @measurable_sampleVertex d
  have hc := Geometry.continuous_pathArea
  unfold sampleWeight sampleKilling pathEnd
  fun_prop

theorem sampleKilling_sum (hL : 0 < L) (p : Partition L d) (x : ℝ) {f : Profile}
    (hf : f 0 = 0) (g : Profile) :
    ∑ i, sampleKilling p (fromPaths p ((x,f),g)) i = -Real.exp (-x) * pathArea L (-f) := by
  rw [p.area_blocks hL, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [sampleKilling, vertex_fromPaths hL p x hf, neg_add, Real.exp_add]
  simp only [fromPaths, neg_mul, mul_assoc]

theorem sampleWeight_fromPaths (hL : 0 < L) (p : Partition L d)
    (u v : ℂ) (lam : Fin d → ℂ) (x : ℝ) {f : Profile} (hf : f 0 = 0) (g : Profile) :
    sampleWeight p u v lam (fromPaths p ((x,f),g)) =
    zeroModeIntegrand p u v lam (x,f) * normalizedFreeTilt p lam g := by
  have h1 : p.unitPoint (Fin.last d) = 1 := Subtype.ext (by
    rw [p.unitPoint_val hL, p.right, div_self hL.ne']; rfl)
  have he : (∑ i, lam i * (((p.increment f i + p.increment g i : ℝ) / 2 : ℝ) : ℂ)) =
      (∑ i, lam i * (p.increment f i : ℂ))/2 + ∑ i, lam i / 2 * (p.increment g i : ℂ) := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  rw [sampleWeight, vertex_fromPaths hL p x hf, h1, Finset.prod_mul_distrib,
    ← Complex.exp_sum, ← Complex.ofReal_prod, ← Real.exp_sum, sampleKilling_sum hL p x hf]
  simp only [fromPaths, Partition.blockPath_end, he, zeroModeIntegrand, normalizedFreeTilt,
    incrementObservable, freeCumulant, Complex.ofReal_exp, ← Complex.exp_add]
  unfold pathEnd
  congr 1
  push_cast
  ring

theorem sampleWeight_integral (hL : 0 < L) (p : Partition L d)
    (u v : ℂ) (lam : Fin d → ℂ) (hs : 0 < (u+v).re) :
    Integrable (sampleWeight p u v lam) (pathSampleLaw p) ∧
    (∫ z, sampleWeight p u v lam z ∂pathSampleLaw p) =
      ∫ w, zeroModeIntegrand p u v lam w ∂zeroModeReference L := by
  have hm := sampleWeight_measurable p u v lam
  have hp := mp_fromPaths hL p
  have hg := freeTilt_integral hL p lam
  have hi : Integrable (normalizedFreeTilt p lam) (wienerLaw L 2) :=
    .of_integral_ne_zero (hg.trans_ne one_ne_zero)
  have he : sampleWeight p u v lam ∘ fromPaths p =ᵐ[(zeroModeReference L).prod (wienerLaw L 2)]
      fun z => zeroModeIntegrand p u v lam z.1 * normalizedFreeTilt p lam z.2 := by
    have hw : ∀ᵐ f ∂wienerLaw L 2, f 0 = 0 :=
      (isWienerMeasure_wienerMeasure (2*L).toNNReal).ae_eval_zero
    have hx : ∀ᵐ w ∂zeroModeReference L, w.2 0 = 0 := quasiMeasurePreserving_snd.ae hw
    filter_upwards [quasiMeasurePreserving_fst.ae hx] with z hz
    exact sampleWeight_fromPaths hL p u v lam _ hz _
  constructor
  · rw [← hp.integrable_comp hm.aestronglyMeasurable, integrable_congr he]
    exact Integrable.mul_prod (zeroMode_evaluation hL p u v lam hs).1 hi
  · simp only [Function.comp_def] at he
    rw [← mp_integral hp hm, integral_congr_ae he, integral_prod_mul, hg, mul_one]

end KPZJT
