import KPZJT.Proofs.ZeroMode
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace KPZJT

variable {L : ℝ} {d : ℕ}

def brownianExtension (p : Partition L d) (z : BarnesParams d) : ℂ :=
  brownianNumerator p z.1 z.2.1 z.2.2

theorem brownianExtension_differentiable (hL : 0 < L) (p : Partition L d) :
    Differentiable ℂ (brownianExtension p) :=
  fun x => (brownian_entire hL p x (mem_univ x)).differentiableAt

theorem amplitudeContinuation_unique {p : Partition L d} {F G : BarnesParams d → ℂ}
    (hf : IsAmplitudeContinuation p F) (hg : IsAmplitudeContinuation p G) : F = G := by
  apply hf.1.eq_of_eventuallyEq hg.1 (z₀ := (1,1,0))
  have hs : Continuous (fun q : BarnesParams d => (q.1 + q.2.1).re) := by fun_prop
  filter_upwards [hs.continuousAt.eventually (lt_mem_nhds
    (show 0 < ((1 : ℂ) + 1).re by norm_num))] with q hq
  exact (hf.2 _ _ _ hq).trans (hg.2 _ _ _ hq).symm

def AmplitudeBridgeIdentity : Prop :=
  ∀ {L : ℝ}, 0 < L → ∀ {d : ℕ} (p : Partition L (d+1)) (u v : ℂ)
    (lam : Fin (d+1) → ℂ), 0 < (u+v).re →
      Integrable (amplitudeIntegrand p u v lam) ∧
      ordinaryAmplitude p u v lam = ∫ w, zeroModeIntegrand p u v lam w ∂zeroModeReference L

def AmplitudeDivergence : Prop :=
  ∀ {L : ℝ}, 0 < L → ∀ {d : ℕ} (p : Partition L (d+1)) (u v : ℝ)
    (lam : Fin (d+1) → ℝ), u+v ≤ 0 → amplitudeMass p u v (fun i => (lam i : ℂ)) = ⊤

theorem brownianExtension_amplitude (bridge : AmplitudeBridgeIdentity) (hL : 0 < L)
    (p : Partition L (d+1)) : IsAmplitudeContinuation p (brownianExtension p) := by
  refine ⟨brownian_entire hL p, ?_⟩
  intro u v lam hs
  rw [(bridge hL p u v lam hs).2, (zeroMode_evaluation hL p u v lam hs).2,
    mul_div_cancel_left₀ _ (Complex.Gamma_ne_zero_of_re_pos hs)]
  rfl

theorem regularizedAmplitude_eq (bridge : AmplitudeBridgeIdentity) (hL : 0 < L)
    (p : Partition L (d+1)) (u v : ℂ) (lam : Fin (d+1) → ℂ) :
    regularizedAmplitude p u v lam = brownianNumerator p u v lam := by
  have h := brownianExtension_amplitude bridge hL p
  exact congrFun (amplitudeContinuation_unique
    (Classical.epsilon_spec (Exists.intro _ h)) h) (u,v,lam)

theorem amplitudeClaim_of_bridge (fk : FeynmanKacClaim) (bridge : AmplitudeBridgeIdentity)
    (divergence : AmplitudeDivergence) : AmplitudeClaim := by
  refine ⟨fk, ?_⟩
  intro L hL d p
  have h := brownianExtension_amplitude bridge hL p
  have hr := regularizedAmplitude_eq bridge hL p
  have h1 := regularizedAmplitude_eq bridge hL (oneBlock L hL)
  refine ⟨brownian_integrable hL p, brownian_entire hL p, ?_, divergence hL p,
    ⟨_, h, fun _ hg => amplitudeContinuation_unique hg h⟩,
    Classical.epsilon_spec (Exists.intro _ h), hr, ?_⟩
  · intro u v lam hs
    obtain ⟨hi, he⟩ := bridge hL p u v lam hs
    obtain ⟨hz, he'⟩ := zeroMode_evaluation hL p u v lam hs
    exact ⟨hi, hz, he, by rw [hr, he, he']⟩
  · intro u v lam
    exact ⟨brownianZ_pos hL u v, profileLaw_probability hL u v,
      (h1 u v 0).trans (brownian_zero hL _ u v), by
        rw [hr, h1, brownian_zero hL, transform_eq_brownian hL]⟩

private theorem eventually_avoid_im (a c : ℝ) (hc : c ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), a + c * t ≠ 0 := by
  by_cases ha : a = 0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simpa only [ha, zero_add] using mul_ne_zero hc (show 0 < t from ht).ne'
  have h : Continuous (fun t : ℝ => a + c*t) := by fun_prop
  exact h.continuousWithinAt.eventually_ne (by simpa using ha)

private def perturb (q : BarnesParams (d+1)) (t : ℝ) : BarnesParams (d+1) :=
  (q.1 + (t : ℂ) * Complex.I, q.2.1 + (t : ℂ) * Complex.I,
    fun i => q.2.2 i - i.val * (t : ℂ) * Complex.I)

theorem barnesDomain_dense (d : ℕ) : Dense (barnesDomain d) := by
  intro q
  have ht : Tendsto (perturb q) (𝓝[>] (0 : ℝ)) (𝓝 q) := by
    have h : Continuous (perturb q) := by unfold perturb; fun_prop
    have he : perturb q 0 = q := by simp [perturb]
    simpa only [he] using (h.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply mem_closure_of_tendsto ht
  simp only [barnesDomain, mem_ofPred_eq, eventually_and, eventually_all]
  refine ⟨?_, fun i => ?_, fun i => ?_, ?_⟩
  · filter_upwards [eventually_avoid_im (2 * q.1.im + (q.2.2 0).im) 2 (by norm_num)] with t h
    rintro ⟨n, hn⟩
    have hh := congrArg Complex.im hn
    simp [perturb] at hh
    apply h
    linarith
  · filter_upwards [eventually_avoid_im (2 * q.2.1.im - (q.2.2 i).im)
      (2+i.val) (by positivity)] with t h
    rintro ⟨n, hn⟩
    have hh := congrArg Complex.im hn
    simp [perturb] at hh
    apply h
    linarith
  · filter_upwards [eventually_avoid_im ((q.2.2 i.castSucc).im - (q.2.2 i.succ).im)
      1 one_ne_zero] with t h
    rintro ⟨n, hn⟩
    have hh := congrArg Complex.im hn
    simp [perturb, barnesDelta] at hh
    apply h
    linarith
  · filter_upwards [eventually_avoid_im (q.1.im + q.2.1.im) 2 (by norm_num)] with t h
    rintro ⟨n, hn⟩
    have hh := congrArg Complex.im hn
    simp [perturb] at hh
    apply h
    linarith

def BarnesExistence : Prop :=
  ∀ {L : ℝ}, 0 < L → ∀ {d : ℕ} (p : Partition L (d+1)),
    ∀ q ∈ barnesDomain d, ∃ C, BarnesAdmissible p.width q C

def BarnesEvaluation : Prop :=
  ∀ {L : ℝ}, 0 < L → ∀ {d : ℕ} (p : Partition L (d+1)),
    ∀ q ∈ barnesDomain d, ∀ C, BarnesAdmissible p.width q C →
      barnesContourValue p.width q C = Complex.Gamma (q.1 + q.2.1) * brownianExtension p q

theorem barnesContinuation_unique (existsC : BarnesExistence) (hL : 0 < L)
    {p : Partition L (d+1)} {F G : BarnesParams (d+1) → ℂ}
    (hf : IsBarnesContinuation p F) (hg : IsBarnesContinuation p G) : F = G := by
  apply Continuous.ext_on (barnesDomain_dense d) hf.1.continuous hg.1.continuous
  intro q hq
  obtain ⟨C,hC⟩ := existsC hL p q hq
  exact (hf.2 q hq C hC).trans (hg.2 q hq C hC).symm

theorem brownianExtension_barnes (eval : BarnesEvaluation) (hL : 0 < L)
    (p : Partition L (d+1)) : IsBarnesContinuation p (brownianExtension p) := by
  refine ⟨brownianExtension_differentiable hL p, ?_⟩
  intro q hq C hC
  rw [eval hL p q hq C hC, mul_div_cancel_left₀ _ (Complex.Gamma_ne_zero
    (fun n hn => hq.2.2.2 ⟨n,hn.symm⟩))]

theorem barnesRegularized_eq (existsC : BarnesExistence) (eval : BarnesEvaluation)
    (hL : 0 < L) (p : Partition L (d+1)) (u v : ℂ) (lam : Fin (d+1) → ℂ) :
    barnesRegularized p u v lam = brownianNumerator p u v lam := by
  have h := brownianExtension_barnes eval hL p
  exact congrFun (barnesContinuation_unique existsC hL
    (Classical.epsilon_spec (Exists.intro _ h)) h) (u,v,lam)

theorem barnesClaim_of_evaluation (existsC : BarnesExistence) (eval : BarnesEvaluation) :
    BarnesContourClaim := by
  intro L hL d p
  have h := brownianExtension_barnes eval hL p
  have hr := barnesRegularized_eq existsC eval hL p
  have h1 := barnesRegularized_eq existsC eval hL (oneBlock L hL)
  refine ⟨existsC hL p, ⟨fun q => Complex.Gamma (q.1+q.2.1) * brownianExtension p q,
    ?_, fun q hq => ⟨rfl, eval hL p q hq⟩⟩,
    ⟨_, h, fun _ hg => barnesContinuation_unique existsC hL hg h⟩,
    Classical.epsilon_spec (Exists.intro _ h), hr, ?_⟩
  · intro q hq
    have hd := Complex.differentiableAt_Gamma (q.1 + q.2.1)
      (fun n hn => hq.2.2.2 ⟨n, hn.symm⟩)
    exact ((hd.comp q (show DifferentiableAt ℂ (fun z : BarnesParams (d+1) =>
      z.1 + z.2.1) q by fun_prop)).mul (brownianExtension_differentiable hL p q)).differentiableWithinAt
  · intro u v lam
    rw [h1, hr, brownian_zero hL, transform_eq_brownian hL]
    exact ⟨Complex.ofReal_ne_zero.mpr (brownianZ_pos hL u v).ne', rfl⟩

end KPZJT
