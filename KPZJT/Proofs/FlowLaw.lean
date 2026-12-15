import KPZJT.Proofs.MoveExpansion
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal

namespace KPZJT.FK

abbrev Sample := Profile × Profile
def law (t : ℝ) : Measure Sample := (wienerLaw t 2).prod (wienerLaw t 2)
instance law_prob (t : ℝ) : IsProbabilityMeasure (law t) := by unfold law; infer_instance

def bothSize (b : Sample) : ℝ := ‖b.1‖ + ‖b.2‖

theorem bothSize_nonneg (b : Sample) : 0 ≤ bothSize b := add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem size_exp (t c : ℝ) : Integrable (fun b => Real.exp (c * bothSize b)) (law t) := by
  simp_rw [bothSize, mul_add, Real.exp_add]
  exact Integrable.mul_prod (wiener_exp_norm _ _ _) (wiener_exp_norm _ _ _)

theorem law_scale {t : ℝ} (ht : 0 ≤ t) :
    MeasurePreserving (fun b : Sample => Real.sqrt t • b) (law 1) (law t) := by
  have h : MeasurePreserving (fun f : Profile => Real.sqrt t • f) (wienerLaw 1 2) (wienerLaw t 2) := by
    refine ⟨measurable_const_smul _, ?_⟩
    rw [wienerLaw, Geometry.wienerMeasure_map_smul, Real.sq_sqrt ht, wienerLaw,
      mul_one, mul_comm t.toNNReal, Real.toNNReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
  exact h.prod h

def twoSteps {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : Partition (s+t) 2 where
  x := ![0,s,s+t]
  left := rfl
  right := rfl
  strictMono := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    · exact hs
    · exact lt_add_of_pos_right _ ht

variable {s t : ℝ} (hs : 0 < s) (ht : 0 < t)

@[simp] theorem width_first : (twoSteps hs ht).width 0 = s := sub_zero s
@[simp] theorem width_last : (twoSteps hs ht).width 1 = t := add_sub_cancel_left _ _

def split (f : Profile) : Profile × Profile :=
  ((twoSteps hs ht).blockPath 0 f, (twoSteps hs ht).blockPath 1 f)

theorem mp_split :
    MeasurePreserving (split hs ht) (wienerLaw (s+t) 2)
      ((wienerLaw s 2).prod (wienerLaw t 2)) := by
  have h := (twoSteps hs ht).blockPaths_preserving (add_pos hs ht) (show 0 ≤ (2 : ℝ) by norm_num)
  have h' := (measurePreserving_piFinTwo (fun i => wienerLaw ((twoSteps hs ht).width i) 2)).comp h
  rw [width_first, width_last] at h'
  exact h'

theorem split_end (f : Profile) (hf : f 0 = 0) :
    pathEnd f = pathEnd (split hs ht f).1 + pathEnd (split hs ht f).2 := by
  let p := twoSteps hs ht
  have h0 : p.unitPoint 0 = 0 := Subtype.ext (by rw [p.unitPoint_val (add_pos hs ht),p.left,zero_div]; rfl)
  have h1 : p.unitPoint (Fin.last 2) = 1 := Subtype.ext (by
    rw [p.unitPoint_val (add_pos hs ht), p.right, div_self (add_pos hs ht).ne']; rfl)
  change pathEnd f = pathEnd (p.blockPath 0 f) + pathEnd (p.blockPath 1 f)
  rw [p.blockPath_end,p.blockPath_end]
  change f 1 = (f (p.unitPoint 1) - f (p.unitPoint 0)) +
    (f (p.unitPoint (Fin.last 2)) - f (p.unitPoint 1))
  rw [h0,h1,hf]
  ring

theorem split_area (f : Profile) (hf : f 0 = 0) :
    pathArea (s+t) (-f) = pathArea s (-(split hs ht f).1) +
      Real.exp (-pathEnd (split hs ht f).1) * pathArea t (-(split hs ht f).2) := by
  let p := twoSteps hs ht
  have h0 : p.unitPoint 0 = 0 := Subtype.ext (by rw [p.unitPoint_val (add_pos hs ht),p.left,zero_div]; rfl)
  rw [p.area_blocks (add_pos hs ht), Fin.sum_univ_two]
  change Real.exp (-f (p.unitPoint 0)) * pathArea (p.width 0) (-p.blockPath 0 f) +
    Real.exp (-f (p.unitPoint 1)) * pathArea (p.width 1) (-p.blockPath 1 f) =
    _ + Real.exp (-pathEnd (p.blockPath 0 f)) * _
  rw [h0, hf, neg_zero, Real.exp_zero, one_mul, p.blockPath_end]
  change _ = _ + Real.exp (-(f (p.unitPoint 1) - f (p.unitPoint 0))) * _
  rw [h0,hf,sub_zero, show p.width 0 = s from width_first hs ht,
    show p.width 1 = t from width_last hs ht]
  rfl

def splitSample (b : Sample) : Sample × Sample :=
  (((split hs ht b.1).1, (split hs ht b.2).1), ((split hs ht b.1).2, (split hs ht b.2).2))

theorem mp_splitSample :
    MeasurePreserving (splitSample hs ht) (law (s+t)) ((law s).prod (law t)) := by
  let S := wienerLaw s 2
  let T := wienerLaw t 2
  have h₁ := (mp_split hs ht).prod (mp_split hs ht)
  have h₂ := measurePreserving_prodAssoc S T (S.prod T)
  have h₃ := (measurePreserving_prodAssoc T S T).symm
  have h₄ := (Measure.measurePreserving_swap (μ := T) (ν := S)).prod (MeasurePreserving.id T)
  have h₅ := measurePreserving_prodAssoc S T T
  have h₆ := (measurePreserving_prodAssoc S S (T.prod T)).symm
  exact h₆.comp (((MeasurePreserving.id S).prod (h₅.comp (h₄.comp h₃))).comp (h₂.comp h₁))

theorem law_start (t : ℝ) : ∀ᵐ b ∂law t, b.1 0 = 0 ∧ b.2 0 = 0 := by
  have h : ∀ᵐ f ∂wienerLaw t 2, f 0 = 0 :=
    (isWienerMeasure_wienerMeasure (2*t).toNNReal).ae_eval_zero
  exact (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)

end KPZJT.FK
