import KPZJT.Proofs.FiniteWalkMoments
import PaperLib.Probability.FunctionalLimit.Donsker
import TauCeti.MeasureTheory.Measure.ProductKernel
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators NNReal ProbabilityTheory

namespace KPZJT

private noncomputable def coinLaw : Measure Bool := uniformOn univ
private noncomputable def coinStream : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ => coinLaw

private instance : IsProbabilityMeasure coinLaw := by unfold coinLaw; infer_instance
private instance : IsProbabilityMeasure coinStream := by unfold coinStream; infer_instance

private noncomputable def streamSpin (L : ℝ) (j : ℕ) (ω : ℕ → Bool) : ℝ := Real.sqrt L * spin (ω j)

private theorem measurable_streamSpin (L : ℝ) (j : ℕ) : Measurable (streamSpin L j) :=
  (Measurable.of_discrete (f := fun b : Bool => Real.sqrt L * spin b)).comp (measurable_pi_apply j)

private theorem donskerWalk_streamSpin_eq {L : ℝ} (hL : 0 < L) (N : ℕ) (ω : ℕ → Bool) :
    donskerWalk N (streamSpin L) ω = interpolatedHeight L (fun i : Fin N => ω i.val) := by
  ext t
  let x := (N:ℝ)*(t:ℝ)
  let k := ⌊x⌋₊
  have hx : 0 ≤ x := mul_nonneg (Nat.cast_nonneg N) t.2.1
  have hx' : x ≤ N := mul_le_of_le_one_right (Nat.cast_nonneg N) t.2.2
  have hk : k ≤ N := by exact_mod_cast ((Nat.floor_le hx).trans hx')
  have hk₀ : (k:ℝ) ≤ x := Nat.floor_le hx
  have hk₁ : x < (k:ℝ)+1 := Nat.lt_floor_add_one x
  let F (j : ℕ) := spin (ω j)
  let R (j : ℕ) := F j * min 1 (max 0 (x-j))
  have hR (j : ℕ) : R j = (if j < k then F j else 0) + (if j = k then (x-k)*F k else 0) := by
    rcases lt_trichotomy j k with hj|rfl|hj
    · have hc : 1 ≤ x-(j:ℝ) := by linarith only [hk₀, (show (j:ℝ)+1 ≤ k by exact_mod_cast hj)]
      simp [R,hj,hj.ne,min_eq_left (hc.trans (le_max_right ..))]
    · have he : 0 ≤ x-(k:ℝ) := sub_nonneg.mpr hk₀
      have he' : x-(k:ℝ) ≤ 1 := by linarith
      simp [R,max_eq_right he,min_eq_right he',mul_comm]
    · have hc : x-(j:ℝ) ≤ 0 := by linarith only [hk₁, (show (k:ℝ)+1 ≤ j by exact_mod_cast hj)]
      simp [R,not_lt.mpr hj.le,hj.ne',max_eq_left hc]
  have hsum : (∑ i : Fin N, R i.val) = (∑ j ∈ Finset.range k, F j) + (x-k) * F k := by
    rw [Fin.sum_univ_eq_sum_range R]
    simp_rw [hR,Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_filter]
      congr 1
      ext j
      simp only [Finset.mem_filter,Finset.mem_range]
      exact ⟨And.right,fun hj => ⟨hj.trans_le hk,hj⟩⟩
    · rcases hk.eq_or_lt with he|he
      · have hxk : x = k := by rw [he]; exact le_antisymm hx' (he ▸ hk₀)
        simp [hxk]
      · simp [he]
  rw [donskerWalk_apply,brokenLine_apply]
  change (Real.sqrt (N:ℝ))⁻¹ * ((∑ j ∈ Finset.range k, Real.sqrt L * F j) +
      (x-k)*(Real.sqrt L * F k)) = (epsilonN L N/2) * ∑ i : Fin N, R i.val
  rw [hsum,← Finset.mul_sum,epsilonN,Real.sqrt_div hL.le]
  ring

noncomputable def fairPathLaw (L : ℝ) (N : ℕ) : ProbabilityMeasure Profile :=
  ProbabilityMeasure.map ⟨fairWords N,inferInstance⟩ (interpolatedHeight L)

theorem fairPathLaw_tendsto {L : ℝ} (hL : 0 < L) :
    Tendsto (fairPathLaw L) atTop (𝓝 (wienerMeasure (1*L).toNNReal)) := by
  let X := streamSpin L
  have hmp (j : ℕ) : MeasurePreserving (fun ω : ℕ → Bool => ω j) coinStream coinLaw :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => coinLaw) j
  have hind : iIndepFun X coinStream :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ => coinLaw).comp
      (fun _ b => Real.sqrt L * spin b) fun _ => Measurable.of_discrete
  have hi (j : ℕ) : IdentDistrib (X j) (X 0) coinStream coinStream :=
    (coinLaw.identDistrib_eval_infinitePi j 0).comp
      (Measurable.of_discrete (f := fun b : Bool => Real.sqrt L * spin b))
  have hL2 : MemLp (X 0) 2 coinStream := MemLp.of_bound (measurable_streamSpin L 0).aestronglyMeasurable
    (Real.sqrt L) (ae_of_all _ fun ω => by cases h : ω 0 <;> simp [X,streamSpin,spin,h,abs_of_nonneg])
  have hμ (f : ℝ → ℝ) :
      (∫ ω, f (X 0 ω) ∂coinStream) = ∫ b, f (Real.sqrt L * spin b) ∂coinLaw := by
    rw [← (hmp 0).map_eq,integral_map (hmp 0).measurable.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
    rfl
  have hmean : (∫ ω, X 0 ω ∂coinStream) = 0 := by
    have hh := hμ id
    simp only [id_eq] at hh
    rw [hh,coinLaw,integral_uniform_fintype,Fintype.card_bool,Fintype.sum_bool]
    simp [spin]
  have hvar : Var[X 0; coinStream] = ((1*L).toNNReal:ℝ) := by
    rw [variance_eq_integral (measurable_streamSpin L 0).aemeasurable,hmean]
    simp only [sub_zero]
    have hh := hμ (fun b => b^2)
    rw [hh,coinLaw,integral_uniform_fintype,Fintype.card_bool,
      Fintype.sum_bool,one_mul,Real.coe_toNNReal _ hL.le]
    simp [spin, Real.sq_sqrt hL.le,smul_eq_mul]
    ring
  have ht := tendsto_donskerWalk_wienerMeasure hind hi hL2 hmean hvar
  refine ht.congr fun N => ProbabilityMeasure.toMeasure_injective ?_
  change coinStream.map (donskerWalk N X) = (fairWords N).map (interpolatedHeight L)
  let g (ω : ℕ → Bool) : Configuration N := fun i => ω i.val
  have hg : coinStream.map g = fairWords N := by
    rw [fairWords_pi]
    exact TauCeti.MeasureTheory.map_prefixProj_infinitePi_const (⟨coinLaw,inferInstance⟩ : ProbabilityMeasure Bool) N
  rw [← hg,Measure.map_map Measurable.of_discrete (by fun_prop : Measurable g)]
  congr 1
  funext ω
  exact donskerWalk_streamSpin_eq hL N ω

noncomputable def fairLayerLaw (L : ℝ) (N : ℕ) : ProbabilityMeasure (Profile × Profile) :=
  (fairPathLaw L N).prod (fairPathLaw L N)

theorem fairLayerLaw_coe (L : ℝ) (N : ℕ) : (fairLayerLaw L N : Measure (Profile × Profile)) =
    ((fairWords N).prod (fairWords N)).map (walkLayers L) := by
  change ((fairWords N).map (interpolatedHeight L)).prod ((fairWords N).map (interpolatedHeight L)) = _
  rw [Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete]
  rfl

theorem fairLayerLaw_tendsto {L : ℝ} (hL : 0 < L) :
    Tendsto (fairLayerLaw L) atTop (𝓝 ⟨layerLaw L,inferInstance⟩) :=
  ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    ((fairPathLaw_tendsto hL).prodMk_nhds (fairPathLaw_tendsto hL))

end KPZJT
