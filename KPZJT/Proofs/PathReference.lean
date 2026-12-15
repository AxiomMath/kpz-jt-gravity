import KPZJT.Proofs.Densities
noncomputable section
open MeasureTheory MeasureTheory.Measure ProbabilityTheory
namespace KPZJT

variable {L : ℝ} {d : ℕ}

theorem mp_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (hf : MeasurePreserving f μ ν)
    {g : Y → ℂ} (hg : Measurable g) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable]

theorem mp_bridge (t : ℝ) :
    MeasurePreserving (fun z : ℝ × Profile => bridgeChart z.1 z.2)
      ((normalStep t).prod (wienerLaw t 2)) (wienerLaw t 2) := by
  have hh : MeasurePreserving (bridgeChart 0) (wienerLaw t 2) (bridgeLaw t 2 0) :=
    ⟨(bridgeChart_continuous _).measurable, rfl⟩
  have hm : MeasurePreserving (fun z : ℝ × Profile => bridgeChart z.1 z.2)
      ((normalStep t).prod (bridgeLaw t 2 0)) (wienerLaw t 2) :=
    ⟨bridgeChart_joint.measurable, bridge_disintegration _ _⟩
  convert hm.comp ((MeasurePreserving.id _).prod hh) using 1
  ext z u
  simp [bridgeChart]

theorem mp_pair (t : ℝ) :
    MeasurePreserving (fun z : Plane × Profile => (bridgeChart z.1.1 z.2, z.1.2))
      ((planeNormal t).prod (wienerLaw t 2)) ((wienerLaw t 2).prod (normalStep t)) := by
  let P := normalStep t
  let Q := wienerLaw t 2
  have h₁ := measurePreserving_prodAssoc P P Q
  have h₂ := (MeasurePreserving.id P).prod (measurePreserving_swap (μ := P) (ν := Q))
  have h₃ := (measurePreserving_prodAssoc P Q P).symm
  exact ((mp_bridge t).prod (MeasurePreserving.id P)).comp (h₃.comp (h₂.comp h₁))

abbrev PathSample (d : ℕ) := ℝ × (Fin d → Profile × ℝ)

def pathSampleLaw (p : Partition L d) : Measure (PathSample d) :=
  volume.prod (Measure.pi fun i => (wienerLaw (p.width i) 2).prod (normalStep (p.width i)))

def tracesLaw (p : Partition L d) : Measure (Fin d → Profile) :=
  Measure.pi fun i => wienerLaw (p.width i) 2

instance tracesLaw_prob (p : Partition L d) : IsProbabilityMeasure (tracesLaw p) := by
  unfold tracesLaw
  infer_instance

def fromBridges (z : AmplitudePoints d × (Fin d → Profile)) : PathSample d :=
  (z.1.1, fun i => (bridgeChart (z.1.2 i).1 (z.2 i), (z.1.2 i).2))

theorem mp_fromBridges (p : Partition L d) :
    MeasurePreserving fromBridges ((stepLaw p).prod (tracesLaw p)) (pathSampleLaw p) := by
  let P := fun i => planeNormal (p.width i)
  let Q := fun i => wienerLaw (p.width i) 2
  have h₁ := measurePreserving_prodAssoc (volume : Measure ℝ) (Measure.pi P) (Measure.pi Q)
  have h₂ := (measurePreserving_arrowProdEquivProdArrow Plane Profile (Fin d) P Q).symm
  have h₃ := measurePreserving_pi (fun i => (P i).prod (Q i))
    (fun i => (Q i).prod (normalStep (p.width i)))
    (f := fun _ z => (bridgeChart z.1.1 z.2, z.1.2)) (fun i => mp_pair _)
  exact ((MeasurePreserving.id _).prod (h₃.comp h₂)).comp h₁

def fromPaths (p : Partition L d) (z : (ℝ × Profile) × Profile) : PathSample d :=
  (z.1.1, fun i => (p.blockPath i z.1.2, p.increment z.2 i))

instance zeroModeReference_sigmaFinite (L : ℝ) : SigmaFinite (zeroModeReference L) := by
  unfold zeroModeReference
  infer_instance

theorem mp_fromPaths (hL : 0 < L) (p : Partition L d) :
    MeasurePreserving (fromPaths p) ((zeroModeReference L).prod (wienerLaw L 2))
      (pathSampleLaw p) := by
  let P := wienerLaw L 2
  let Q := fun i => wienerLaw (p.width i) 2
  let R := fun i => normalStep (p.width i)
  have h₁ := measurePreserving_prodAssoc (volume : Measure ℝ) P P
  have h₂ := p.blockPaths_preserving hL (show 0 ≤ (2 : ℝ) by norm_num)
  have h₃ := measurePreserving_pi Q R (f := fun _ => pathEnd)
    (fun i => ⟨(continuous_eval_const _).measurable, endpoint_wiener_law _ _⟩)
  have h₄ := (measurePreserving_arrowProdEquivProdArrow Profile ℝ (Fin d) Q R).symm
  have h₅ : MeasurePreserving (fun z : (ℝ × Profile) × Profile =>
      (z.1.1, fun i => (p.blockPath i z.1.2, pathEnd (p.blockPath i z.2))))
      ((zeroModeReference L).prod P) (pathSampleLaw p) :=
    ((MeasurePreserving.id _).prod (h₄.comp (h₂.prod (h₃.comp h₂)))).comp h₁
  simp only [Partition.blockPath_end] at h₅
  exact h₅

end KPZJT
