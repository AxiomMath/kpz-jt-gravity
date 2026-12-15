import KPZJT.Proofs.Segments
import KPZJT.Proofs.RobinGaussian
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

abbrev Ω := NoiseSpace
abbrev Coord := ℕ × U

instance probNoise (T : ℝ) : IsProbabilityMeasure (noiseLaw T) := by
  unfold noiseLaw
  infer_instance

def W (p : Coord) (ω : Ω) := ω p.1 p.2

def inc (k : ℕ) (s t : U) (ω : Ω) := ω k t - ω k s

@[fun_prop] theorem W_meas (p : Coord) : Measurable (W p) :=
  (ContinuousMap.measurable_eval _).comp (measurable_pi_apply _)

@[fun_prop] theorem inc_meas (k : ℕ) (s t : U) : Measurable (inc k s t) :=
  (W_meas (k,t)).sub (W_meas (k,s))

theorem coord_preserving (T : ℝ) (k : ℕ) :
    MeasurePreserving (fun ω : Ω => ω k) (noiseLaw T) (wienerMeasure T.toNNReal : Measure Profile) :=
  measurePreserving_eval_infinitePi
    (fun _ : ℕ => (wienerMeasure T.toNNReal : Measure Profile)) k

theorem indep_modes (T : ℝ) : iIndepFun (fun (k : ℕ) (ω : Ω) => ω k) (noiseLaw T) :=
  iIndepFun_infinitePi (X := fun _ : ℕ => (id : Profile → Profile)) (fun _ => measurable_id)

theorem gaussian_W (T : ℝ) : IsGaussianProcess W (noiseLaw T) := by
  classical
  constructor
  intro S
  let I := S.image Prod.fst
  let J := S.image Prod.snd
  let X (i : I) (ω : Ω) := ContinuousMap.evalFinset J (ω i.val)
  have hX : iIndepFun X (noiseLaw T) :=
    ((indep_modes T).precomp (Subtype.val_injective (p := (· ∈ I)))).comp
      (fun _ => ContinuousMap.evalFinset J) (fun _ => ContinuousMap.measurable_evalFinset J)
  have hg (i : I) : HasGaussianLaw (X i) (noiseLaw T) := by
    refine ⟨((ContinuousMap.measurable_evalFinset J).comp (measurable_pi_apply i.val)).aemeasurable, ?_⟩
    change IsGaussian ((noiseLaw T).map
      ((ContinuousMap.evalFinset J : Profile → J → ℝ) ∘ fun ω : Ω => ω i.val))
    rw [← Measure.map_map (ContinuousMap.measurable_evalFinset J) (coord_preserving T i.val).measurable,
      (coord_preserving T i).map_eq]
    exact ((isWienerMeasure_wienerMeasure _).hasGaussianLaw_evalFinset J).isGaussian_map
  let a (i : S) : I := ⟨i.val.1,Finset.mem_image_of_mem _ i.property⟩
  let b (i : S) : J := ⟨i.val.2,Finset.mem_image_of_mem _ i.property⟩
  let L : (I → J → ℝ) →L[ℝ] S → ℝ :=
    { toFun := fun x i => x (a i) (b i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      cont := continuous_pi fun i => (continuous_apply _).comp (continuous_apply _) }
  exact (hX.hasGaussianLaw hg).map L

theorem W_mem (T : ℝ) (p : Coord) : MemLp (W p) 2 (noiseLaw T) :=
  ((gaussian_W T).hasGaussianLaw_eval p).memLp_two

theorem cov_W (T : ℝ) (p q : Coord) :
    cov[W p,W q;noiseLaw T] =
      if p.1 = q.1 then (T.toNNReal:ℝ) * min (p.2:ℝ) (q.2:ℝ) else 0 := by
  rcases p with ⟨k,t⟩
  rcases q with ⟨l,s⟩
  by_cases h : k = l
  · subst l
    simp only [ite_true]
    have hp := coord_preserving T k
    have he := covariance_map (μ := noiseLaw T) (X := fun f : Profile => f t) (Y := fun f : Profile => f s)
      (ContinuousMap.measurable_eval t).aestronglyMeasurable
      (ContinuousMap.measurable_eval s).aestronglyMeasurable hp.measurable.aemeasurable
    rw [hp.map_eq,(isWienerMeasure_wienerMeasure _).covariance_eval] at he
    exact he.symm
  rw [ite_eq_right h]
  have he := ((indep_modes T).indepFun h).comp (ContinuousMap.measurable_eval t)
    (ContinuousMap.measurable_eval s)
  exact he.covariance_eq_zero (W_mem T (k,t)) (W_mem T (l,s))

theorem inc_mem (T : ℝ) (k : ℕ) (s t : U) : MemLp (inc k s t) 2 (noiseLaw T) :=
  (W_mem T (k,t)).sub (W_mem T (k,s))

def variance (T : ℝ) (s t : U) : ℝ≥0 := (T*((t:ℝ)-s)).toNNReal

theorem inc_law {T : ℝ} (hT : 0 ≤ T) (k : ℕ) {s t : U} (hst : s ≤ t) :
    HasLaw (inc k s t) (gaussianReal 0 (variance T s t)) (noiseLaw T) := by
  have h := (hasLaw_sub_eval_wienerMeasure T.toNNReal hst).comp (coord_preserving T k).hasLaw
  unfold variance
  rw [Real.toNNReal_mul hT,Real.toNNReal_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hst))]
  exact h

end KPZJT.Robin
