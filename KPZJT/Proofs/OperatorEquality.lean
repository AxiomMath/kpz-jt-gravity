import KPZJT.Proofs.FormIdentification
import KPZJT.Proofs.GraphCore

noncomputable section
open MeasureTheory Set Filter TauCeti.Semigroups MagneticSchrodinger
open scoped Topology LinearPMap NNReal InnerProductSpace ContDiff
namespace KPZJT.FK
set_option maxHeartbeats 350000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [FiniteDimensional ℝ E]
    {n : ℕ} (dirs : Fin n → E) (w : E → ℝ) (hw : ContDiff ℝ ∞ w)
    (B : schrodingerFormDomain dirs w hw.continuous →L[ℂ] SpectralL2 E)
    (F : Frame E)

theorem generator_eq_graphForm {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (U : Submodule ℂ G) [CompleteSpace U] (ι : U →L[ℂ] SpectralL2 E)
    (q : U →L⋆[ℂ] U →L[ℂ] ℂ) (hi : Function.Injective ι) (hd : DenseRange ι)
    (k a : ℝ) (ha : 2*k^2 < a) (hc : ∀ x, ‖x‖^2 ≤ 2 * ((q x x).re + a * ‖ι x‖^2))
    (h : ∀ f : Test E, ∃ x : U, ι x = f.vec ∧ ∀ v, q v x = ⟪ι v,-F.infinitesimal k f⟫_ℂ) :
    F.generator k = -graphFormOperator U ι q hi hd := by
  apply LinearPMap.eq_of_eq_graph
  unfold graphFormOperator
  have hg := closed_negative_graph (ι := ι) (q := q) hi hd hc
  have hi' : (F.generator k).graph ≤ (-(formOperator ι q hi hd)).graph := by
    apply F.generator_core k hg
    intro f
    exact (negative_graph hi hd _).mpr (h f)
  apply le_antisymm hi'
  intro p hp
  have hR := F.resolvent_pair k (F.generator_closed k) (F.generator_on_test k)
    ha (a • p.1 - p.2)
  have he := unique_negative_graph hi hd hc hp (hi' hR) (sub_sub_cancel _ _).symm
  rw [he]
  exact hR

theorem generator_eq_drift (k : ℝ)
    (h : ∀ f : Test E, F.infinitesimal k f =
      -(Test.ham dirs w hw f + B (Test.domainLift dirs w hw f))) :
    F.generator k = -schrodingerAssociatedOperator dirs w hw.continuous
      (driftForm dirs w hw.continuous B) := by
  let a := 2*k^2 + (1 + ‖B‖^2)
  have ha : 2*k^2 < a := lt_add_of_pos_right _ (by positivity)
  have hc := drift_coercive dirs w hw.continuous B a (le_add_of_nonneg_left (by positivity))
  apply generator_eq_graphForm F (schrodingerFormDomain dirs w hw.continuous)
    (schrodingerEmbedding dirs w hw.continuous) (driftForm dirs w hw.continuous B)
    (schrodingerEmbedding_injective dirs w hw.continuous) (schrodingerEmbedding_dense dirs w hw.continuous) k a ha hc
  intro f
  refine ⟨Test.domainLift dirs w hw f,rfl,fun v => ?_⟩
  rw [h,neg_neg,inner_add_right,← Test.domainLift_pair]
  rfl

theorem generator_eq_base
    (h : ∀ f : Test E, F.infinitesimal 0 f = -Test.ham dirs w hw f) :
    F.generator 0 = -schrodingerOperator dirs w hw.continuous := by
  apply generator_eq_graphForm F (schrodingerFormDomain dirs w hw.continuous)
    (schrodingerEmbedding dirs w hw.continuous) (schrodingerForm dirs w hw.continuous)
    (schrodingerEmbedding_injective dirs w hw.continuous) (schrodingerEmbedding_dense dirs w hw.continuous) 0 1 (by norm_num)
  · intro x
    change ‖x.val‖ ^ 2 ≤ 2 * ((⟪x.val.snd, x.val.snd⟫_ℂ).re + 1 * ‖x.val.fst‖ ^ 2)
    rw [WithLp.prod_norm_sq_eq_of_L2, ← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
    nlinarith
  intro f
  rw [h,neg_neg]
  exact ⟨Test.domainLift dirs w hw f,rfl,Test.domainLift_pair dirs w hw f⟩

section Form
variable {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : D →L[ℂ] H} {q : D →L⋆[ℂ] D →L[ℂ] ℂ}
    (hi : Function.Injective ι) (hd : DenseRange ι)
    (hh : ∀ u v, starRingEnd ℂ (q u v) = q v u)
    (hn : ∀ u, 0 ≤ (q u u).re)
    (hc : ∃ α > 0, ∀ u, α * ‖u‖ ^ 2 ≤ (q u u).re + ‖ι u‖ ^ 2)

def bundle : StronglyContinuousSemigroup H where
  toFun t := (formSemigroup ι q hi hd hh hn hc t).restrictScalars ℝ
  map_zero' := by rw [formSemigroup_zero]; rfl
  map_add' s t := by rw [formSemigroup_add]; rfl
  continuousAt_zero' x := (continuous_formSemigroup_apply hi hd hh hn hc x).continuousAt

theorem graph_iff {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (A : M →ₗ.[ℝ] M) (p : M × M) :
    p ∈ A.graph ↔ ∃ h : p.1 ∈ A.domain, A ⟨p.1,h⟩ = p.2 := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨⟨x,hx⟩,he,hy⟩
    cases p
    simp only at he hy ⊢
    subst x
    exact ⟨hx,hy⟩
  · rintro ⟨hx,hy⟩
    exact ⟨⟨_,hx⟩,rfl,hy⟩

theorem bundle_generator :
    (bundle hi hd hh hn hc).generator = (-formOperator ι q hi hd).restrictScalars ℝ := by
  apply LinearPMap.eq_of_eq_graph
  ext p
  rw [graph_iff,graph_iff]
  exact ((bundle hi hd hh hn hc).realOperator_hasDerivWithinAt_zero_iff p.1 p.2).symm.trans
    (formSemigroup_generator hi hd hh hn hc p.1 p.2)

theorem graphSemigroup_eq {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (U : Submodule ℂ G) [CompleteSpace U] (i : U →L[ℂ] H) (r : U →L⋆[ℂ] U →L[ℂ] ℂ)
    (hinj : Function.Injective i) (hdens : DenseRange i)
    (herm : ∀ u v, starRingEnd ℂ (r u v) = r v u)
    (nonneg : ∀ u, 0 ≤ (r u u).re)
    (coer : ∃ α > 0, ∀ u, α * ‖u‖ ^ 2 ≤ (r u u).re + ‖i u‖ ^ 2)
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear)
    (h : S.complexGenerator hS = -graphFormOperator U i r hinj hdens) (t : ℝ≥0) (f : H) :
    S t f = graphFormSemigroup U i r hinj hdens herm nonneg coer t f := by
  have h1 : S = bundle (ι := i) (q := r) hinj hdens herm nonneg coer := by
    apply StronglyContinuousSemigroup.eq_of_generator_eq
    rw [bundle_generator,← S.complexGenerator_restrictScalars hS,h]
    rfl
  rw [h1]
  rfl

end Form

theorem semigroup_eq_base
    (h : F.generator 0 = -schrodingerOperator dirs w hw.continuous) (t : ℝ≥0) (f : SpectralL2 E) :
    F.average 0 t f = schrodingerSemigroup dirs w hw.continuous t f := by
  exact graphSemigroup_eq (schrodingerFormDomain dirs w hw.continuous)
    (schrodingerEmbedding dirs w hw.continuous) (schrodingerForm dirs w hw.continuous)
    (schrodingerEmbedding_injective dirs w hw.continuous) (schrodingerEmbedding_dense dirs w hw.continuous)
    (schrodingerForm_herm dirs w hw.continuous) (schrodingerForm_nonnegative dirs w hw.continuous) (schrodingerForm_coercive dirs w hw.continuous)
    (F.semigroup 0) (F.complexLinear 0) h t f

end KPZJT.FK
