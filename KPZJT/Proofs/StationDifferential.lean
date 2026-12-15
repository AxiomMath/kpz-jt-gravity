import KPZJT.Proofs.StationChart
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}

variable {H J : Scene} {f : Profile} {d e : ℝ}

def Jet (L d e : ℝ) (H J : Scene) := ∀ f, Strict f → ∀ z, ∀ r ∈ Ioo (0:ℝ) 1,
  HasDerivAt (fun t => H f (clamp t) (move L d e (clamp t) z))
    (J f (clamp r) (move L d e (clamp r) z) -
      scale L d e * H f (clamp r) (move L d e (clamp r) z)) r

def moved (L d e : ℝ) (H : Scene) (f : Profile) (x : U) (z : Point) :=
  Real.exp (scale L d e * x) * H f x (move L d e x z)

theorem moved_cont (h : Nice H) (hf : Strict f) (L d e : ℝ) (x : U) :
    Continuous (moved L d e H f x) :=
  continuous_const.mul (h.cont continuous_const continuous_const
    ((move_cont L d e).comp (continuous_const.prodMk continuous_id)) (fun _ => hf))

theorem moved_grows (h : Nice H) (hf : Strict f) (L d e : ℝ) :
    Grows (moved L d e H f) := by
  have hc : Grows (fun x : U => fun _ : Point => Real.exp (scale L d e * x)) := by
    refine Grows.bounded (Real.exp |scale L d e|) (fun x z => ?_)
    rw [abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_of_nonneg x.2.1]
    exact mul_le_of_le_one_right (abs_nonneg _) x.2.2
  exact hc.mul ((h.grows hf).move L d e id)

theorem Jet.moved_deriv (h : Jet L d e H J) (hf : Strict f) (z : Point) {x : ℝ}
    (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => moved L d e H f (clamp t) z) (moved L d e J f (clamp x) z) x := by
  refine ((slide_exp_deriv hx (scale L d e)).mul (h _ hf z x hx)).congr_deriv ?_
  unfold moved
  ring

theorem move_chart (hL : 0 < L) (h : Nice H) (hf : Strict f) (d e : ℝ)
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    (h.weighted d e).chart L f (clamp x) = ∫ z, moved L d e H f (clamp x) z ∂layerLaw L := by
  rw [Nice.apply_chart _ hf]
  have hc : 0 < (clamp x:ℝ) := by rw [clamp_real (Ioo_subset_Icc_self hx)];exact hx.1
  exact slide_integral hL d e hc (F := H f (clamp x))
    (((h.joint hf).comp (continuous_const.prodMk continuous_id)).measurable)

theorem Jet.diff (h : Jet L d e H J) (hL : 0 < L) (h1 : Nice H) (h2 : Nice J) (hf : Strict f) :
    D1 ((h1.weighted d e).chart L f) ((h2.weighted d e).chart L f) := by
  intro x hx
  obtain ⟨g,hg,hg'⟩ := (moved_grows h2 hf L d e).dom L
  have hi := (moved_grows h1 hf L d e).int L (clamp x) (moved_cont h1 hf L d e _).measurable
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t => moved L d e H f (clamp t)) (F' := fun t => moved L d e J f (clamp t))
    (isOpen_Ioo.mem_nhds hx)
    (Eventually.of_forall fun t => (moved_cont h1 hf L d e _).aestronglyMeasurable)
    hi (moved_cont h2 hf L d e _).aestronglyMeasurable
    (ae_of_all _ fun z t _ => hg' (clamp t) z) hg
    (ae_of_all _ fun z _ ht => h.moved_deriv hf z ht)
  rw [move_chart hL h2 hf d e hx]
  refine hd.2.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
  exact move_chart hL h1 hf d e ht

end Station
end KPZJT.Robin
