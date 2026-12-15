import KPZJT.Proofs.StationModes
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}

def rel (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (f w : Profile) (ω : Ω) :=
  (overlapSpace (process hL a b hT f ω 1) w - overlapSpace (evolve hL a b T f) w) /
    overlapSpace (evolve hL a b T f) w

def spread (hL : 0 < L) (a b : ℝ) (f w : Profile) (T : ℝ) :=
  if hT : 0 < T then varField hL a b w (solve hL a b hT f).val /
    (overlapSpace (evolve hL a b T f) w)^2 else 0

theorem start_one (hL : 0 < L) (a b T : ℝ) (f : Profile) (x : U) :
    start L a b T f (1,x) = evolve hL a b T f x := by simp [start,evolve_apply]

theorem rel_mean (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (f w : Profile) :
    Integrable (rel hL a b hT f w) (noiseLaw T) ∧ (∫ ω, rel hL a b hT f w ω ∂noiseLaw T) = 0 := by
  have h := process_stable hL a b hT f
  have hi := h.int_weight 1 w.continuous
  have he : Integrable (fun ω => overlapSpace w (process hL a b hT f ω 1)) (noiseLaw T) :=
    hi.integral_prod_left
  have hm : (∫ ω, overlapSpace w (process hL a b hT f ω 1) ∂noiseLaw T) =
      overlapSpace w (evolve hL a b T f) := by
    unfold overlapSpace
    refine (integral_integral_swap hi).trans ?_
    simp only [integral_const_mul,h.1.mean hL hT,start_one hL]
  unfold rel
  simp only [overlap_swap _ w]
  refine ⟨(he.sub (integrable_const _)).div_const _,?_⟩
  rw [integral_div,integral_sub he (integrable_const _),hm]
  simp

theorem process_walsh (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (f : Profile) (x : U) :
    (walsh hL a b (solve hL a b hT f).property (1,x)).2 =ᵐ[noiseLaw T]
      fun ω => process hL a b hT f ω 1 x - evolve hL a b T f x := by
  let F := (walsh hL a b (solve hL a b hT f).property (1,x)).2
  let A := evolve hL a b T f x
  have he : evalField hL a b hT f (1,x) = (diag T A).2 + F := by
    have hh := solve_point hL a b hT f (1,x)
    rw [start_one hL] at hh
    exact congrArg Prod.snd hh
  have hp := process_ae hL a b hT f 1 x
  rw [he] at hp
  filter_upwards [hp,diag_ae T A,Lp.coeFn_add (diag T A).2 F] with ω hω hd ha
  rw [hω,ha,Pi.add_apply,hd,add_sub_cancel_left]

theorem rel_square (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (f w : Profile) :
    Integrable (fun ω => rel hL a b hT f w ω ^ 2) (noiseLaw T) ∧
      (∫ ω, rel hL a b hT f w ω ^ 2 ∂noiseLaw T) = T * spread hL a b f w T := by
  let Z := solve hL a b hT f
  let X (x : U) := w x • (walsh hL a b Z.property (1,x)).2
  let Y (x : U) (ω : Ω) := w x * (process hL a b hT f ω 1 x - evolve hL a b T f x)
  have hx : Continuous X := w.continuous.smul ((walsh_cont hL a b hT Z.property).comp
    (continuous_const.prodMk continuous_id)).snd
  have hp := (ContinuousMap.measurable_eval (1:U)).comp (process_meas hL a b hT f)
  have hy : Measurable (Function.uncurry Y) :=
    (w.continuous.measurable.comp measurable_fst).mul
      (((continuous_eval (F := Profile)).measurable.comp
        ((hp.comp measurable_snd).prodMk measurable_fst)).sub
        ((evolve hL a b T f).continuous.measurable.comp measurable_fst))
  have he (x) : X x =ᵐ[noiseLaw T] Y x :=
    (Lp.coeFn_smul _ _).trans ((process_walsh hL a b hT f x).fun_comp (fun z : ℝ => w x * z))
  have h := (integral_representative (intU hx) hy he).1
  let D := overlapSpace (evolve hL a b T f) w
  have hr : rel hL a b hT f w =ᵐ[noiseLaw T] (fun ω => (∫ x, X x) ω / D) := by
    filter_upwards [h] with ω hω
    rw [hω,rel,← overlap_sub,overlap_swap _ w]
    rfl
  have hm := Lp.memLp (∫ x, X x)
  have hi : Integrable (fun ω => ((∫ x, X x) ω)^2) (noiseLaw T) :=
    even_int (by decide : 2 ≠ 0) even_two (by simpa using hm)
  have hq : (fun ω => rel hL a b hT f w ω ^ 2) =ᵐ[noiseLaw T]
      fun ω => ((∫ x, X x) ω)^2 / D^2 := hr.mono fun ω h => by simpa only [h,div_pow]
  refine ⟨(hi.div_const _).congr hq.symm,?_⟩
  rw [integral_congr_ae hq,integral_div,← lp_sq hm.aestronglyMeasurable,
    ← toReal_eLpNorm,← Lp.norm_def,spread,dite_eq_left hT,← mul_div_assoc]
  exact congrArg (· / D^2) (walsh_var hL a b hT Z.property w)

end Station
end KPZJT.Robin
