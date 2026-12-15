import KPZJT.Proofs.StationFence
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}


abbrev Point := Profile × Profile
abbrev Route := Trace × Trace

def inside (p : Point) := Strict p.1 ∧ Strict p.2
def inBox (R : ℝ) (p : Point) := Fence R p.1 ∧ Fence R p.2
def valid (R : ℝ) (p : Point) := inside p ∧ Compare R p.1 p.2

def atPos (w : Route) (r : U) : Point := (w.1 r,w.2 r)

def sound (C : ℝ) (w : Route) := ∀ r, valid C (atPos w r)

def origin (p : Point) : Route := (ContinuousMap.const _ p.1,ContinuousMap.const _ p.2)

def orbit (hL : 0 < L) (a b T : ℝ) (p : Point) (ω : Ω) : Route :=
  if hT : 0 < T then (process hL a b hT p.1 ω,process hL a b hT p.2 ω) else origin p

def advance (hL : 0 < L) (a b T : ℝ) (p : Point) (ω : Ω) : Point :=
  atPos (orbit hL a b T p ω) 1

def segment (T t : ℝ) (w : Route) : Route :=
  let g : C(U,U) := ⟨fun r => posTime T (t*r),continuous_projIcc.comp (by fun_prop)⟩
  (w.1.comp g,w.2.comp g)

theorem atPos_cont (r : U) : Continuous (fun w => atPos w r) :=
  (continuous_fst.eval continuous_const).prodMk (continuous_snd.eval continuous_const)

theorem segment_cont : Continuous (fun p : ℝ × Route => segment T p.1 p.2) := by
  have hc : Continuous (fun z : (ℝ × Route) × U => posTime T (z.1.1*z.2)) :=
    continuous_projIcc.comp (by fun_prop)
  apply Continuous.prodMk
  · exact ContinuousMap.continuous_of_continuous_uncurry _
      (continuous_fst.snd.fst.eval hc)
  exact ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_fst.snd.snd.eval hc)

theorem segment_at (T t : ℝ) (w : Route) (r : U) :
    atPos (segment T t w) r = atPos w (posTime T (t*r)) := rfl

theorem segment_end (ht : 0 < T) (w : Route) : segment T T w = w := by
  ext <;> simp [segment,posTime_mul ht]

theorem orbit_joint (hL : 0 < L) (a b T : ℝ) :
    Measurable (Function.uncurry (orbit hL a b T)) := by
  change Measurable (fun z : Point × Ω => orbit hL a b T z.1 z.2)
  by_cases h : 0 < T
  · simp only [orbit,dite_eq_left h]
    exact (meas_joint (process_joint hL a b h) measurable_fst.fst measurable_snd).prodMk
      (meas_joint (process_joint hL a b h) measurable_fst.snd measurable_snd)
  simp only [orbit,dite_eq_right h,origin]
  exact (ContinuousMap.continuous_const'.measurable.comp measurable_fst.fst).prodMk
    (ContinuousMap.continuous_const'.measurable.comp measurable_fst.snd)

theorem orbit_meas (hL : 0 < L) (a b T : ℝ) (p : Point) :
    Measurable (orbit hL a b T p) :=
  meas_joint (orbit_joint hL a b T) measurable_const measurable_id

theorem advance_meas (hL : 0 < L) (a b T : ℝ) (p : Point) :
    Measurable (advance hL a b T p) := (atPos_cont 1).measurable.comp (orbit_meas hL a b T p)

theorem orbit_sound (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (hC : 1 ≤ C)
    {p : Point} (hp : valid C p) : ∀ᵐ ω ∂noiseLaw T, sound C (orbit hL a b T p ω) := by
  filter_upwards [process_pos hL a b hT hp.1.1,process_pos hL a b hT hp.1.2,
    hp.2.process hC hL a b hT] with ω hf hg hc
  rw [orbit,dite_eq_left hT]
  exact fun s => ⟨⟨hf s,hg s⟩,hc s⟩

theorem orbit_first (hL : 0 < L) (a b : ℝ) (hS : 0 < S) (hT : 0 < T) (p : Point) :
    ∀ᵐ z ∂jointNoise S T,
      segment (S+T) S (orbit hL a b (S+T) p (concat S T z)) = orbit hL a b S p z.1 := by
  filter_upwards [flow_first hL a b hS hT p.1,flow_first hL a b hS hT p.2] with z hf hg
  rw [orbit,dite_eq_left (add_pos hS hT),orbit,dite_eq_left hS]
  exact Prod.ext (ContinuousMap.ext hf) (ContinuousMap.ext hg)

theorem orbit_last (hL : 0 < L) (a b : ℝ) (hS : 0 < S) (hT : 0 < T) (p : Point) :
    ∀ᵐ z ∂jointNoise S T,
      advance hL a b (S+T) p (concat S T z) = advance hL a b T (advance hL a b S p z.1) z.2 := by
  filter_upwards [flow_end hL a b hS hT p.1,flow_end hL a b hS hT p.2] with z hf hg
  simp only [advance,atPos,orbit,dite_eq_left (add_pos hS hT),dite_eq_left hS,dite_eq_left hT]
  exact Prod.ext hf hg

theorem orbit_zero (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (p : Point) :
    ∀ᵐ ω ∂noiseLaw T, segment T 0 (orbit hL a b T p ω) = origin p := by
  filter_upwards [process_zero hL a b hT p.1,process_zero hL a b hT p.2] with ω hf hg
  ext <;> simp [segment,orbit,hT,posTime_zero,origin,hf,hg]

end Station
end KPZJT.Robin
