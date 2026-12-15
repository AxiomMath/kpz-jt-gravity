import KPZJT.Proofs.NoiseQuadratic
import Mathlib.Probability.Process.FiniteDimensionalLaws
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

open TopologicalSpace

variable {μ ν : Measure Ω} {X Y : RV}

theorem Cyl.sum {ι : Type*} (I : Finset ι) (Y : ι → RV) (h : ∀ i ∈ I, Cyl (Y i)) :
    Cyl (∑ i ∈ I, Y i) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Cyl.zero
  | insert i A hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem Cyl.linear_map {ι : Type*} [Fintype ι] (Y : ι → RV) (h : ∀ i, Cyl (Y i))
    (l : (ι → ℝ) →L[ℝ] ℝ) : Cyl (fun ω => l (fun i => Y i ω)) := by
  classical
  let c (i : ι) := l (Pi.single i 1)
  have he : (fun ω => l (fun i => Y i ω)) = ∑ i, c i • Y i := by
    funext ω
    have h' (i : ι) : c i * Y i ω = l (Pi.single i (Y i ω)) := by
      rw [mul_comm,← smul_eq_mul,show c i = l (Pi.single i 1) from rfl,← map_smul]
      congr 1
      ext j
      by_cases h : j = i <;> simp [h]
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul,h',← map_sum,Finset.univ_sum_single]
  rw [he]
  exact Cyl.sum _ _ fun i _ => (h i).smul _

theorem LinearNoise.cyl (h : LinearNoise X) : Cyl X := by
  obtain ⟨I,A,he⟩ := h
  rw [funext he]
  exact Cyl.linear_map (fun i : I => W i.val) (fun _ => Cyl.coord _) A

theorem Cyl.comp {g : Ω → Ω} (h : Cyl X) (hg : ∀ p, Cyl (W p ∘ g)) : Cyl (X ∘ g) := by
  obtain ⟨I,A,he⟩ := h.linear
  rw [funext he]
  exact Cyl.linear_map (fun i : I => W i.val ∘ g) (fun _ => hg _) A

abbrev ProbeIndex := ℕ × ℕ

def probes (ω : Ω) (p : ProbeIndex) := ω p.1 (denseSeq U p.2)

theorem probes_emb : MeasurableEmbedding probes := by
  have hm : Measurable probes := Measurable.of_eval fun p => W_meas (p.1,denseSeq U p.2)
  apply hm.measurableEmbedding
  intro ω η he
  funext i
  exact (inspect_emb U).injective (funext fun n => congrFun he (i,n))

theorem ext_phase [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ X : RV, Cyl X → (∫ ω, phase (X ω) ∂μ) = ∫ ω, phase (X ω) ∂ν) : μ = ν := by
  apply probes_emb.map_injective
  let P (S : Finset ProbeIndex) := (ν.map probes).map (S.restrict (π := fun _ => ℝ))
  have (S : Finset ProbeIndex) : IsFiniteMeasure (P S) := by unfold P; infer_instance
  refine IsProjectiveLimit.unique (P := P) ?_ (fun _ => rfl)
  intro S
  unfold P
  rw [Measure.map_map S.measurable_restrict probes_emb.measurable,
    Measure.map_map S.measurable_restrict probes_emb.measurable]
  apply Measure.ext_of_charFunDual
  funext l
  have hm := S.measurable_restrict (X := fun _ => ℝ) |>.comp probes_emb.measurable
  have hg : Measurable (fun z => Complex.exp ((l z : ℂ)*Complex.I)) := by fun_prop
  rw [charFunDual_apply,charFunDual_apply,integral_map hm.aemeasurable hg.aestronglyMeasurable,
    integral_map hm.aemeasurable hg.aestronglyMeasurable]
  simp_rw [mul_comm _ Complex.I]
  exact h _ (Cyl.linear_map (fun i : S => W (i.val.1,denseSeq U i.val.2)) (fun _ => Cyl.coord _) l)

theorem integrable_phase (hx : Cyl X) (hy : Integrable Y μ) :
    Integrable (fun ω => phase (X ω) * Y ω) μ := by
  apply hy.norm.mono' ((phase_meas.comp hx.linear.meas).aestronglyMeasurable.mul
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hy.aestronglyMeasurable))
  exact ae_of_all _ fun ω => by simp

theorem phase_real_unique [IsFiniteMeasure μ] (hy : Integrable Y μ)
    (h : ∀ X, Cyl X → (∫ ω, phase (X ω) * Y ω ∂μ) = 0) : Y =ᵐ[μ] 0 := by
  let P (g : RV) := μ.withDensity (fun ω => ENNReal.ofReal (g ω))
  haveI : IsFiniteMeasure (P Y) := isFiniteMeasure_withDensity_ofReal hy.hasFiniteIntegral
  haveI : IsFiniteMeasure (P (-Y)) := isFiniteMeasure_withDensity_ofReal hy.neg.hasFiniteIntegral
  have he : P Y = P (-Y) := by
    apply ext_phase
    intro X hx
    have hi (g : RV) (hg : Integrable g μ) :
        (∫ ω, phase (X ω) ∂P g) = ∫ ω, phase (X ω) * (max (g ω) 0:ℝ) ∂μ := by
      unfold P
      rw [integral_withDensity_eq_integral_toReal_smul₀ hg.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal',Complex.real_smul,mul_comm]
    rw [hi _ hy,hi _ hy.neg,← sub_eq_zero,
      ← integral_sub (integrable_phase hx hy.pos_part) (integrable_phase hx hy.neg.pos_part),
      ← h X hx]
    apply integral_congr_ae
    filter_upwards with ω
    rw [← mul_sub,← Complex.ofReal_sub,Pi.neg_apply,show max (Y ω) 0 - max (-Y ω) 0 = Y ω by
      cases le_total 0 (Y ω) <;> simp [max_def] <;> split_ifs <;> linarith]
  have hh := (withDensity_eq_iff_of_sigmaFinite hy.aemeasurable.ennreal_ofReal
    hy.neg.aemeasurable.ennreal_ofReal).mp he
  filter_upwards [hh] with ω hω
  have ha := congrArg ENNReal.toReal hω
  simp only [ENNReal.toReal_ofReal',Pi.neg_apply,Pi.zero_apply,max_def] at ha ⊢
  split_ifs at ha <;> linarith

end KPZJT.Robin
