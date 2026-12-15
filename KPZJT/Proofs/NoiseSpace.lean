import KPZJT.Proofs.NoisePolyBound
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

abbrev H (T : ℝ) := Lp ℝ 2 (noiseLaw T)
abbrev D (T : ℝ) := H T × H T

def Adapt {T : ℝ} (r : U) (X : H T) := AEStronglyMeasurable[noisePast r] X (noiseLaw T)

variable {T : ℝ} {s t r : U} {X Y : H T} {V Z : D T}

theorem adapt_closed (T : ℝ) (r : U) : IsClosed {X : H T | Adapt r X} :=
  isClosed_aestronglyMeasurable (past_full _)

theorem Adapt.mono (h : Adapt s X) (hst : s ≤ t) : Adapt t X :=
  AEStronglyMeasurable.mono (past_mono hst) h

theorem Adapt.rep (h : Adapt s X) : ∃ f : RV, Measurable[noisePast s] f ∧
    X =ᵐ[noiseLaw T] f :=
  ⟨h.mk _,h.stronglyMeasurable_mk.measurable,h.ae_eq_mk⟩

theorem Adapt.sub (hx : Adapt s X) (hy : Adapt s Y) : Adapt s (X-Y) :=
  (AEStronglyMeasurable.sub hx hy).congr (Lp.coeFn_sub _ _).symm

def simple (T : ℝ) (r : U) : Submodule ℝ (D T) where
  carrier := {V | ∃ S f g, Poly S r f g ∧ V.1 =ᵐ[noiseLaw T] f ∧ V.2 =ᵐ[noiseLaw T] g}
  zero_mem' := ⟨∅,0,0,Poly.const r 0,Lp.coeFn_zero ..,Lp.coeFn_zero ..⟩
  add_mem' := by
    rintro X Y ⟨S,f,g,h,hf,hg⟩ ⟨R,u,v,h',hu,hv⟩
    refine ⟨S ∪ R,f+u,g+v,Poly.add (h.mono le_rfl fun _ hp _ => Finset.mem_union_left _ hp)
      (h'.mono le_rfl fun _ hp _ => Finset.mem_union_right _ hp),?_,?_⟩
    · exact (Lp.coeFn_add X.1 Y.1).trans (hf.add hu)
    exact (Lp.coeFn_add X.2 Y.2).trans (hg.add hv)
  smul_mem' := by
    rintro c X ⟨S,f,g,h,hf,hg⟩
    refine ⟨S,c • f,c • g,h.smul c,?_,?_⟩
    · exact (Lp.coeFn_smul c X.1).trans (hf.const_smul _)
    exact (Lp.coeFn_smul c X.2).trans (hg.const_smul _)

def chaos (T : ℝ) (r : U) := (simple T r).topologicalClosure

theorem chaos_closed (T : ℝ) (r : U) : IsClosed (chaos T r : Set (D T)) :=
  (simple T r).isClosed_topologicalClosure

theorem chaos_seq (h : V ∈ chaos T r) :
    ∃ W : ℕ → D T, (∀ n, W n ∈ simple T r) ∧ Tendsto W atTop (𝓝 V) :=
  mem_closure_iff_seq_limit.mp h

theorem chaos_mono (T : ℝ) (hst : s ≤ t) : chaos T s ≤ chaos T t := by
  apply Submodule.topologicalClosure_mono
  rintro X ⟨S,f,g,h,hf,hg⟩
  exact ⟨S,f,g,h.mono hst (fun _ hp _ => hp),hf,hg⟩

theorem chaos_adapt (h : V ∈ chaos T r) : Adapt r V.1 ∧ Adapt r V.2 := by
  obtain ⟨W,hW,hlim⟩ := chaos_seq h
  have ha (n : ℕ) : Adapt r (W n).1 ∧ Adapt r (W n).2 := by
    obtain ⟨S,f,g,h,hf,hg⟩ := hW n
    exact ⟨(h.past_pair.1.stronglyMeasurable.aestronglyMeasurable).congr hf.symm,
      (h.past_pair.2.stronglyMeasurable.aestronglyMeasurable).congr hg.symm⟩
  exact ⟨(adapt_closed T r).mem_of_tendsto hlim.fst_nhds (Eventually.of_forall fun n => (ha n).1),
    (adapt_closed T r).mem_of_tendsto hlim.snd_nhds (Eventually.of_forall fun n => (ha n).2)⟩

theorem simple_norm (hT : 0 ≤ T) (h : V ∈ simple T r) :
    eLpNorm V.2 32 (noiseLaw T) ≤ ENNReal.ofReal ‖V.1‖ := by
  obtain ⟨S,f,g,h,hf,hg⟩ := h
  have hb := h.bound hT
  rw [eLpNorm_congr_ae hg,Lp.norm_def,eLpNorm_congr_ae hf,ENNReal.ofReal_toReal hb.hi.ne]
  exact (ENNReal.toReal_le_toReal hb.lo.ne hb.hi.ne).mp hb.norm

theorem chaos_norm (hT : 0 ≤ T) (h : V ∈ chaos T r) :
    eLpNorm V.2 32 (noiseLaw T) ≤ ENNReal.ofReal ‖V.1‖ := by
  obtain ⟨W,hW,hlim⟩ := chaos_seq h
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  exact eLpNorm_le_of_tendstoInMeasure
    (((ENNReal.tendsto_ofReal hlim.fst_nhds.norm).eventually_lt_const hb).mono
      fun n hn => (simple_norm hT (hW n)).trans hn.le)
    (tendstoInMeasure_of_tendsto_Lp hlim.snd_nhds)
    (fun n => (Lp.stronglyMeasurable _).aestronglyMeasurable)

theorem chaos_mem (hT : 0 ≤ T) (h : V ∈ chaos T r) : MemLp V.2 32 (noiseLaw T) :=
  lt_of_le_of_lt (chaos_norm hT h) ENNReal.ofReal_lt_top

theorem chaos_fst (hT : 0 ≤ T) (h : V ∈ chaos T r) : ‖V‖ = ‖V.1‖ := by
  have he : eLpNorm V.2 2 (noiseLaw T) ≤ ENNReal.ofReal ‖V.1‖ :=
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (2:ℝ≥0∞) ≤ 32)).trans (chaos_norm hT h)
  rw [Prod.norm_def,max_eq_left]
  exact (ENNReal.le_ofReal_iff_toReal_le (Lp.memLp _).ne (norm_nonneg _)).mp he

def det (T c : ℝ) : H T := (memLp_const (μ := noiseLaw T) c).toLp _

theorem det_ae (T c : ℝ) : det T c =ᵐ[noiseLaw T] fun _ => c :=
  MemLp.coeFn_toLp _

theorem det_mem (T c : ℝ) (r : U) : (det T c,det T c) ∈ chaos T r :=
  (simple T r).le_topologicalClosure ⟨∅,_,_,Poly.const r c,det_ae ..,det_ae ..⟩

theorem det_norm (T c : ℝ) : ‖det T c‖ = ‖c‖ := by
  rw [Lp.norm_def,eLpNorm_congr_ae (det_ae T c),toReal_eLpNorm,lpNorm_const (by norm_num)
    (NeZero.ne (noiseLaw T))]
  simp

end KPZJT.Robin
