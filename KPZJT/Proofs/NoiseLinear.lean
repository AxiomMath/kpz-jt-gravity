import KPZJT.Proofs.NoiseStable
import Mathlib.Probability.Moments.ComplexMGF
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


def LinearNoise (X : RV) := ∃ S : Finset Coord, ∃ A : (S → ℝ) →L[ℝ] ℝ,
  ∀ ω, X ω = A (S.restrict (W · ω))

variable {X Y : RV} {s t : U} {T : ℝ}

namespace LinearNoise

theorem gaussian (h : LinearNoise X) (T : ℝ) : HasGaussianLaw X (noiseLaw T) := by
  obtain ⟨S,A,hA⟩ := h
  exact (((gaussian_W T).hasGaussianLaw S).map A).congr (ae_of_all _ fun ω => (hA ω).symm)

theorem mem (h : LinearNoise X) (T : ℝ) : MemLp X 2 (noiseLaw T) := (h.gaussian T).memLp_two

theorem meas (h : LinearNoise X) : Measurable X := by
  obtain ⟨S,A,hA⟩ := h
  rw [funext hA]
  exact A.continuous.measurable.comp (Measurable.of_eval fun i => W_meas i.val)

theorem zero : LinearNoise 0 := ⟨∅,0,fun _ => rfl⟩

theorem coord (p : Coord) : LinearNoise (W p) :=
  ⟨{p},ContinuousLinearMap.proj ⟨p,by simp⟩,fun _ => rfl⟩

theorem add (h : LinearNoise X) (g : LinearNoise Y) : LinearNoise (X+Y) := by
  classical
  obtain ⟨S,A,hA⟩ := h
  obtain ⟨R,B,hB⟩ := g
  let I := S ∪ R
  let a : (I → ℝ) →L[ℝ] S → ℝ := ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj ⟨i.val,Finset.mem_union_left _ i.property⟩
  let b : (I → ℝ) →L[ℝ] R → ℝ := ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj ⟨i.val,Finset.mem_union_right _ i.property⟩
  exact ⟨I,A.comp a + B.comp b,fun ω => congrArg₂ (·+·) (hA ω) (hB ω)⟩

theorem smul (h : LinearNoise X) (c : ℝ) : LinearNoise (c • X) := by
  obtain ⟨S,A,hA⟩ := h
  exact ⟨S,c • A,fun ω => congrArg (c • ·) (hA ω)⟩

theorem sub (h : LinearNoise X) (g : LinearNoise Y) : LinearNoise (X-Y) := by
  simpa [sub_eq_add_neg] using h.add (g.smul (-1))

theorem step (k : ℕ) (s t : U) : LinearNoise (inc k s t) := (coord (k,t)).sub (coord (k,s))

theorem indep (h : LinearNoise X) (hy : Past T s Y) (k : ℕ) (hst : s ≤ t)
    (hc : cov[X,inc k s t;noiseLaw T] = 0) :
    IndepFun (fun ω => (X ω,Y ω)) (inc k s t) (noiseLaw T) := by
  let S := pastSet s
  let V : Option S → Ω → ℝ := fun i => Option.elim i X fun p => W p.val
  let D (_ : Unit) := inc k s t
  have hv : IsGaussianProcess (Sum.elim V D) (noiseLaw T) := by
    apply (gaussian_W T).of_isGaussianProcess
    rintro (i|i)
    · cases i with
      | none => exact h
      | some p => exact coord _
    exact step ..
  have hm (i : Option S) : Measurable (V i) := by
    cases i with
    | none => exact h.meas
    | some p => exact W_meas _
  have hi := hv.indepFun_of_covariance_eq_zero (fun i => (hm i).aemeasurable)
    (fun _ => (inc_meas ..).aemeasurable) (by
      rintro (_|p) i
      · exact hc
      rw [covariance_comm]
      exact cov_inc_W T hst _ (fun _ => p.property))
  let m := MeasurableSpace.comap (fun ω i => V i ω) inferInstance
  have hx : Measurable[m] X := (measurable_pi_apply none).comp
    (comap_measurable (fun ω i => V i ω))
  have hs : noisePast s ≤ m := by
    rw [past_eq]
    exact info_le fun p hp => (measurable_pi_apply (some (⟨p,hp⟩ : S))).comp
      (comap_measurable (fun ω i => V i ω))
  have hg := (AEStronglyMeasurable.mono hs hy).stronglyMeasurable_mk.measurable
  have hj : IndepFun (fun ω => (X ω,(AEStronglyMeasurable.mono hs hy).mk Y ω))
      (inc k s t) (noiseLaw T) :=
    indep_of_indep_of_le_left (hi.comp measurable_id (measurable_pi_apply ()))
      (hx.prodMk hg).comap_le
  exact hj.congr (EventuallyEq.rfl.prodMk (AEStronglyMeasurable.mono hs hy).ae_eq_mk.symm)
    EventuallyEq.rfl

end LinearNoise
end KPZJT.Robin
