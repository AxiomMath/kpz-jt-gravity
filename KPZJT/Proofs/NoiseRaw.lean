import KPZJT.Proofs.NoiseLift
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

open TopologicalSpace
open Net (Box)

variable {L T R : ℝ}

def heatPath (hL : 0 < L) (a b T : ℝ) (f : Profile) : C(Box,ℝ) :=
  ⟨start L a b T f,start_cont hL a b T f⟩

def evalField (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (f : Profile) (p : Box) :=
  ((solve hL a b hT f).val p).2

theorem eval_cont (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (p : Box) :
    Continuous (fun f => evalField hL a b hT f p) := by
  obtain ⟨C,hC,h⟩ := solve_lipschitz hL a b hT
  have hc : LipschitzWith ⟨C,hC.le⟩ (solve hL a b hT) := by
    exact LipschitzWith.of_dist_le_mul (fun f g => by rw [dist_eq_norm_sub f g];exact h _ hT le_rfl f g)
  exact ((ContinuousMap.evalCLM ℝ p).continuous.comp
    (continuous_subtype_val.comp hc.continuous)).snd

theorem realize_solution (hL : 0 < L) (a b : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ T (hT : 0 < T), T ≤ R → ∀ f : Profile,
      ∃ Y : Ω → C(Box,ℝ), Measurable Y ∧
        (∀ p, (fun ω => Y ω p) =ᵐ[noiseLaw T] evalField hL a b hT f p) ∧
        Integrable (fun ω => ‖Y ω - heatPath hL a b T f‖^32) (noiseLaw T) ∧
        (∫ ω, ‖Y ω - heatPath hL a b T f‖^32 ∂noiseLaw T) ≤ C*‖f‖^32*T^2 := by
  obtain ⟨D,hD,hd⟩ := Net.kolmogorov
  obtain ⟨B,hB,hb⟩ := solve_bd hL a b hR
  obtain ⟨A,hA,ha⟩ := walsh_increment32 hL a b hR
  refine ⟨D*A*B^32,by positivity,fun T hT hTR f => ?_⟩
  let Z := solve hL a b hT f
  let X (p : Box) := (walsh hL a b Z.property p).2
  have hx : Continuous X := (walsh_cont hL a b hT Z.property).snd
  have h0 : X (0,0) = 0 := by unfold X;rw [walsh_zero hL a b hT];rfl
  obtain ⟨V,hV,he,hi,hle⟩ := hd X hx h0 (A*‖Z.val‖^32*T^2) (by positivity)
    (ha T hT hTR Z.property)
  let Y (ω : Ω) := V ω + heatPath hL a b T f
  refine ⟨Y,hV.add measurable_const,fun p => ?_,?_,?_⟩
  · have eq : evalField hL a b hT f p = (diag T (start L a b T f p)).2 + X p :=
      congrArg Prod.snd (solve_point hL a b hT f p)
    rw [eq]
    filter_upwards [he p,diag_ae T (start L a b T f p),
      Lp.coeFn_add (diag T (start L a b T f p)).2 (X p)] with ω hv hd ha
    rw [ha,Pi.add_apply,hd,← hv,add_comm]
    rfl
  · simpa only [Y,add_sub_cancel_right] using hi
  simp only [Y,add_sub_cancel_right]
  refine hle.trans ?_
  have hm : ‖Z.val‖^32 ≤ (B*‖f‖)^32 := pow_le_pow_left₀ (norm_nonneg _) (hb _ hT hTR f) _
  convert mul_le_mul_of_nonneg_left hm (show 0 ≤ D*A*T^2 by positivity) using 1 <;> ring

def liftPoint (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (p : Box) :=
  (joint_lift (eval_cont hL a b hT p)).choose

def sheet (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (f : Profile) (ω : Ω) :=
  (inspect_emb Box).invFun fun n => liftPoint hL a b hT (denseSeq Box n) f ω

theorem sheet_joint (hL : 0 < L) (a b : ℝ) (hT : 0 < T) :
    Measurable (Function.uncurry (sheet hL a b hT)) :=
  (inspect_emb Box).measurable_invFun.comp
    (f := fun z : Profile × Ω => fun n => liftPoint hL a b hT (denseSeq Box n) z.1 z.2)
    (Measurable.of_eval fun n =>
      (joint_lift (eval_cont hL a b hT (denseSeq Box n))).choose_spec.1)

theorem sheet_eq (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (f : Profile) {Y : Ω → C(Box,ℝ)}
    (he : ∀ p, (fun ω => Y ω p) =ᵐ[noiseLaw T] evalField hL a b hT f p) :
    sheet hL a b hT f =ᵐ[noiseLaw T] Y := by
  have hh (n : ℕ) : liftPoint hL a b hT (denseSeq Box n) f =ᵐ[noiseLaw T]
      fun ω => Y ω (denseSeq Box n) :=
    ((joint_lift (eval_cont hL a b hT _)).choose_spec.2 f).trans (he _).symm
  filter_upwards [ae_all_iff.mpr hh] with ω hω
  unfold sheet
  rw [show (fun n => liftPoint hL a b hT (denseSeq Box n) f ω) = inspect Box (Y ω) from funext hω,
    (inspect_emb Box).leftInverse_invFun _]

theorem sheet_ae (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (f : Profile) (p : Box) :
    (fun ω => sheet hL a b hT f ω p) =ᵐ[noiseLaw T] evalField hL a b hT f p := by
  obtain ⟨_,_,h⟩ := realize_solution hL a b hT
  obtain ⟨Y,_,he,_⟩ := h T hT le_rfl f
  exact ((sheet_eq hL a b hT f he).fun_comp (fun z => z p)).trans (he p)

theorem sheet_bound (hL : 0 < L) (a b : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ T (hT : 0 < T), T ≤ R → ∀ f : Profile,
      Integrable (fun ω => ‖sheet hL a b hT f ω - heatPath hL a b T f‖^32) (noiseLaw T) ∧
      (∫ ω, ‖sheet hL a b hT f ω - heatPath hL a b T f‖^32 ∂noiseLaw T) ≤ C*‖f‖^32*T^2 := by
  obtain ⟨C,hC,h⟩ := realize_solution hL a b hR
  refine ⟨C,hC,fun T hT hTR f => ?_⟩
  obtain ⟨Y,_,he,hi,hb⟩ := h _ hT hTR f
  have hh := (sheet_eq hL a b hT f he).fun_comp (fun z => ‖z - heatPath hL a b T f‖^32)
  exact ⟨hi.congr hh.symm,(integral_congr_ae hh).trans_le hb⟩

def process (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (f : Profile) : SHEField :=
  fun ω => (sheet hL a b hT f ω).curry

theorem process_joint (hL : 0 < L) (a b : ℝ) (hT : 0 < T) :
    Measurable (Function.uncurry (process hL a b hT)) :=
  ContinuousMap.measurable_iff_eval.mpr fun s => ContinuousMap.measurable_iff_eval.mpr fun y =>
    (ContinuousMap.measurable_eval (s,y)).comp (sheet_joint hL a b hT)

theorem process_meas (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (f : Profile) :
    Measurable (process hL a b hT f) :=
  (process_joint hL a b hT).comp (measurable_const.prodMk measurable_id)

theorem process_ae (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (f : Profile) (s y : U) :
    (fun ω => process hL a b hT f ω s y) =ᵐ[noiseLaw T] evalField hL a b hT f (s,y) :=
  sheet_ae hL a b hT f _

theorem process_adapt (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (f : Profile) (s : U) :
    ∃ g : Ω → Profile, Measurable[noisePast s] g ∧
      (fun ω => process hL a b hT f ω s) =ᵐ[noiseLaw T] g := by
  apply path_adapt
  intro y
  obtain ⟨g,hg,he⟩ := (chaos_adapt ((solve hL a b hT f).property s y)).2.rep
  exact ⟨g,hg,(process_ae hL a b hT f s y).trans he⟩

theorem process_zero (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (f : Profile) :
    (fun ω => process hL a b hT f ω 0) =ᵐ[noiseLaw T] fun _ => f := by
  apply continuous_ae_eq U
  intro y
  apply (process_ae hL a b hT f 0 y).trans
  rw [evalField,solve_zero]
  exact diag_ae T (f y)

end KPZJT.Robin
