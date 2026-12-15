import KPZJT.Proofs.StationGenerator
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}


variable {t : ℝ} {f g : Profile} {p : Point}

def expo (w : Profile) : Profile := ⟨fun x => Real.exp (w x),w.continuous.rexp⟩

@[simp] theorem expo_apply (w : Profile) (x : U) : expo w x = Real.exp (w x) := rfl

@[fun_prop] theorem expo_cont : Continuous expo :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_eval.rexp)

theorem expo_strict (w : Profile) : Strict (expo w) := fun _ => Real.exp_pos _

def averaging (μ : Measure Point) (p : Point) := ∫ z, ratio p (expo z.1) ∂μ

theorem average_formula (L u v : ℝ) (p : Point) :
    functional (anchoredLaw L u v) p = averaging (tiltedLayerLaw L u v) p := by
  have hm : Measurable (fun w => ratio p (expo w)) :=
    meas_joint (F := ratio) (X := fun _ => p) ratio_meas measurable_const expo_cont.measurable
  have he := integral_map (μ := anchoredLaw L u v)
    measurable_subtype_coe.aemeasurable hm.aestronglyMeasurable
  rw [anchoredLaw_val,profileLaw,integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable] at he
  exact he.symm

theorem ratio_int {μ : Measure Point} [IsFiniteMeasure μ] (hp : inside p) :
    Integrable (fun z => ratio p (expo z.1)) μ := by
  obtain ⟨C,hC,h⟩ := compare_exists hp.1 hp.2
  have hm : Measurable (fun z : Point => ratio p (expo z.1)) :=
    meas_joint ratio_meas measurable_const (expo_cont.measurable.comp measurable_fst)
  exact (integrable_const (Real.log C)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun z => ratio_bound hC ⟨hp,h⟩ (expo_strict _))

theorem averaging_split (μ : Measure Point) [IsFiniteMeasure μ] {q : Point} (hp : inside p)
    (hq : inside q) : averaging μ p - averaging μ q =
      averaging μ (p.1,q.1) - averaging μ (p.2,q.2) := by
  unfold averaging
  rw [← integral_sub (ratio_int hp) (ratio_int hq),
    ← integral_sub (ratio_int (p := (p.1,q.1)) ⟨hp.1,hq.1⟩) (ratio_int (p := (p.2,q.2)) ⟨hp.2,hq.2⟩)]
  apply integral_congr_ae
  filter_upwards with z
  dsimp only [ratio]
  ring

def costAt (L : ℝ) (f w : Profile) :=
  (∫ y, (w y * f y)^2) / (L * (overlapSpace f w)^2)

def penalty (L : ℝ) (μ : Measure Point) (f : Profile) :=
  ∫ z, costAt L f (expo z.1) / 2 ∂μ

def warms (hL : 0 < L) (a b t : ℝ) (p : Point) : Point :=
  (evolve hL a b t p.1,evolve hL a b t p.2)

def heatStep (hL : 0 < L) (a b : ℝ) (μ : Measure Point) (f : Profile) (t : ℝ) :=
  t⁻¹ * averaging μ (evolve hL a b t f,f)

def detStep (hL : 0 < L) (a b : ℝ) (μ : Measure Point) (p : Point) (t : ℝ) :=
  t⁻¹ * (averaging μ (warms hL a b t p) - averaging μ p)

def randStep (hL : 0 < L) (a b : ℝ) (μ : Measure Point) (p : Point) (t : ℝ) :=
  t⁻¹ * ((∫ ω, averaging μ (advance hL a b t p ω) ∂noiseLaw t) - averaging μ (warms hL a b t p))

structure Gradient (L a b : ℝ) (μ : Measure Point) (M G : Profile → Profile) (c : ℝ) : Prop where
  generator : ∀ f, Strict f → Gen L a b (M f) (G f)
  tangent : ∀ f g, Strict f → Strict g → averaging μ (g,f) ≤ overlapSpace (M f) (g-f)
  cont : ∀ f, Strict f → ContinuousAt G f
  bound : ∀ R, 1 ≤ R → ∃ B : ℝ, 0 < B ∧ ∀ f, Fence R f → ‖G f‖ ≤ B
  drift : ∀ f, Strict f → overlapSpace (G f) f = c + penalty L μ f

theorem evolve_strict (hL : 0 < L) (a b t : ℝ) (hf : Strict f) : Strict (evolve hL a b t f) := by
  obtain ⟨c,hc,hh⟩ := hf.lower
  have hu : ∀ x, (c • (1:Profile)) x ≤ f x := fun x => by simpa using hh x
  intro x
  have h := evolve_mono hL a b t hu x
  rw [map_smul,ContinuousMap.smul_apply,smul_eq_mul] at h
  exact (mul_pos hc (evolve_one ..)).trans_le h

theorem inside.warms (hp : inside p) (hL : 0 < L) (a b t : ℝ) :
    inside (Station.warms hL a b t p) :=
  ⟨evolve_strict hL a b t hp.1,evolve_strict hL a b t hp.2⟩

theorem evolve_near (hL : 0 < L) (a b : ℝ) (f : Profile) :
    Tendsto (fun t => evolve hL a b t f) (𝓝[>] 0) (𝓝 f) := by
  simpa using ((evolve_cont hL a b continuous_id (continuous_const (y := f))).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))

theorem detStep_eq (hL : 0 < L) (a b : ℝ) (μ : Measure Point) [IsFiniteMeasure μ]
    (hp : inside p) (t : ℝ) :
    detStep hL a b μ p t = heatStep hL a b μ p.1 t - heatStep hL a b μ p.2 t := by
  rw [detStep,averaging_split μ (hp.warms hL a b t) hp,mul_sub]
  rfl

theorem evolve_fence (hL : 0 < L) (a b : ℝ) (hr : 1 ≤ R) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ f, Fence R f → Fence B (evolve hL a b t f) := by
  obtain ⟨A,hA,ha⟩ := act_bd (E := ℝ) hL a b zero_lt_one
  obtain ⟨c,hc,hh⟩ := caloric_min hL a b zero_lt_one
  have hR : 0 < R := by linarith
  have hA' : 0 < A := by linarith
  let B := max (max 1 (A*R)) (R⁻¹*c)⁻¹
  have hB : 1 ≤ B := (le_max_left ..).trans (le_max_left ..)
  refine ⟨B,hB,fun t ht f hf => ⟨?_,?_⟩⟩
  · apply (ContinuousMap.norm_le _ (zero_le_one.trans hB)).mpr
    exact fun x => (ha _ ht.2 f x).trans ((mul_le_mul_of_nonneg_left hf.norm hA'.le).trans
      ((le_max_right ..).trans (le_max_left ..)))
  intro x
  have hu : ∀ x, (R⁻¹ • (1:Profile)) x ≤ f x := fun x => by simpa using hf.lower x
  have he := evolve_mono hL a b t hu x
  rw [map_smul,ContinuousMap.smul_apply,smul_eq_mul] at he
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hh t ⟨ht.1.le,ht.2⟩ x) (by positivity)).trans he)
  exact (inv_le_comm₀ (by linarith : 0 < B) (by positivity)).mpr (le_max_right ..)

end Station
end KPZJT.Robin
