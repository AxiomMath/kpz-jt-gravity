import KPZJT.Proofs.NoiseProfile
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


variable {L a b S T : ℝ} {X : RV} {f g : Profile}

def bilinear (g : State) : State →L[ℂ] ℂ where
  toFun f := bil f g
  map_add' f h := by
    simp only [bil,ContinuousMap.add_apply,add_mul]
    exact integral_add (intU (f.continuous.mul g.continuous)) (intU (h.continuous.mul g.continuous))
  map_smul' c f := bil_mul c f g
  cont := bil_cont.comp (continuous_id.prodMk continuous_const)

def complexify : Profile →L[ℝ] State := ContinuousLinearMap.compLeftContinuous ℝ U Complex.ofRealCLM

theorem complexify_eq (u : Profile) : complexify u = liftReal u := rfl

section
variable {A : Type*} [MeasurableSpace A] {μ : Measure A} {P : A → ℝ} {F : A → Profile}

def tilt (P : A → ℝ) (F : A → Profile) (z : A) := phase (P z) • liftReal (F z)

theorem tilt_int (hp : Measurable P) (hf : Integrable F μ) : Integrable (tilt P F) μ := by
  have hi := complexify.integrable_comp hf
  apply hi.norm.mono' (((phase_meas.comp hp).aestronglyMeasurable).smul hi.aestronglyMeasurable)
  exact ae_of_all _ fun z => by simp [norm_smul,complexify_eq]

theorem bil_tilt (hp : Measurable P) (hf : Integrable F μ) (g : State) :
    bil (∫ z, tilt P F z ∂μ) g = ∫ z, phase (P z) * bil (liftReal (F z)) g ∂μ := by
  change bilinear g _ = _
  rw [← (bilinear g).integral_comp_comm (tilt_int hp hf)]
  exact integral_congr_ae (ae_of_all _ fun _ => bil_mul ..)

theorem profile_pull {p : A → Ω} {j : Ω → A} {Y : Ω → Profile}
    (hp : MeasurePreserving p μ (noiseLaw T)) (hj : Measurable j) (hinv : j ∘ p =ᵐ[μ] id)
    (hy : Integrable Y (noiseLaw T)) (hf : Integrable F μ)
    (he : ∀ X, Cyl X → (∫ ω, tilt X Y ω ∂noiseLaw T) = ∫ z, tilt (X ∘ p) F z ∂μ) :
    Y ∘ p =ᵐ[μ] F := by
  apply continuous_ae_eq U
  intro x
  apply test_pull hp hj hinv ((ContinuousMap.evalCLM ℝ x).integrable_comp hy)
    ((ContinuousMap.evalCLM ℝ x).integrable_comp hf)
  intro X hx
  have eq := DFunLike.congr_fun (he X hx) x
  rw [ContinuousMap.integral_apply (tilt_int hx.linear.meas hy),
    ContinuousMap.integral_apply (tilt_int (hx.linear.meas.comp hp.measurable) hf)] at eq
  exact eq

end

theorem motion_tilt (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (f : Profile) (hx : Cyl X) (t : ℝ) :
    (process_stable hL a b hT f).motion hx t =
      ∫ ω, tilt X (fun η => process hL a b hT f η (posTime T t)) ω ∂noiseLaw T := by
  ext1 x
  rw [ContinuousMap.integral_apply (tilt_int hx.linear.meas (process_int ..))]
  rfl

end KPZJT.Robin
