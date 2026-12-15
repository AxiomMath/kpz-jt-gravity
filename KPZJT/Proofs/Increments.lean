import KPZJT.Proofs.Brownian
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Distributions.Gaussian.Real

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace KPZJT

variable {L : ℝ} {d : ℕ}

theorem Partition.unitPoint_val (p : Partition L d) (hL : 0 < L) (i : Fin (d+1)) :
    (p.unitPoint i : ℝ) = p.x i / L := by
  have hl := p.strictMono.monotone (Fin.zero_le i)
  have hr := p.strictMono.monotone (Fin.le_last i)
  rw [p.left] at hl
  rw [p.right] at hr
  exact (congrArg (max (0 : ℝ)) (min_eq_right ((div_le_one hL).mpr hr))).trans
    (max_eq_right (div_nonneg hl hL.le))

theorem Partition.unitPoint_mono (p : Partition L d) (hL : 0 < L) : StrictMono p.unitPoint := by
  intro i j hij
  change (p.unitPoint i : ℝ) < (p.unitPoint j : ℝ)
  rw [p.unitPoint_val hL, p.unitPoint_val hL]
  exact (div_lt_div_iff_of_pos_right hL).mpr (p.strictMono hij)

theorem Partition.width_pos (p : Partition L d) (i : Fin d) :
    0 < p.width i := sub_pos.mpr (p.strictMono i.castSucc_lt_succ)

theorem Partition.increment_law (p : Partition L d) (hL : 0 < L) (i : Fin d) :
    HasLaw (fun f => p.increment f i) (gaussianReal 0 (2 * p.width i).toNNReal)
      (wienerLaw L 2) := by
  have hm := (p.unitPoint_mono hL i.castSucc_lt_succ).le
  have hw := p.width_pos i
  let delta : ℝ≥0 := ⟨(p.unitPoint i.succ : ℝ) - p.unitPoint i.castSucc,
      sub_nonneg.mpr (Subtype.coe_le_coe.mpr hm)⟩
  have he : (2 * L).toNNReal * delta = (2 * p.width i).toNNReal := by
    ext
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    change 2 * L * ((p.unitPoint i.succ : ℝ) - p.unitPoint i.castSucc) = 2 * p.width i
    rw [p.unitPoint_val hL, p.unitPoint_val hL, width]
    field_simp
  rw [← he]
  exact hasLaw_sub_eval_wienerMeasure _ hm

theorem wiener_increments (hL : 0 < L) (p : Partition L d) (lam : Fin d → ℂ)
    (S : Finset (Fin d)) :
    (∫ f, Complex.exp (∑ i ∈ S, lam i * (p.increment f i : ℂ)) ∂wienerLaw L 2) =
      Complex.exp (∑ i ∈ S, (p.width i : ℂ) * (lam i)^2) := by
  classical
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert i S hS ih =>
    let J := (Finset.Iic i.castSucc).image p.unitPoint
    have hmem (j : Fin (d+1)) (hj : j ≤ i.castSucc) : p.unitPoint j ∈ J :=
      Finset.mem_image.mpr ⟨j, Finset.mem_Iic.mpr hj, rfl⟩
    have hJ : ∀ t ∈ J, t ≤ p.unitPoint i.castSucc := by
      intro t ht
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
      exact (p.unitPoint_mono hL).monotone (Finset.mem_Iic.mp hj)
    have hm := (p.unitPoint_mono hL i.castSucc_lt_succ).le
    have hind := indepFun_sub_eval_evalFinset_wienerMeasure (2 * L).toNNReal hm J hJ
    let prev (j : S) : J := ⟨p.unitPoint j.val.castSucc,
      hmem _ ((hS _ j.property).le)⟩
    let next (j : S) : J := ⟨p.unitPoint j.val.succ,
      hmem _ (show j.val.val + 1 ≤ i.val from hS _ j.property)⟩
    let F (x : ℝ) := Complex.exp (lam i * (x : ℂ))
    let G (x : J → ℝ) := Complex.exp
      (∑ j : S, lam j.val * ((x (next j) - x (prev j) : ℝ) : ℂ))
    have hf : Measurable F := by unfold F; fun_prop
    have hg : Measurable G := by unfold G; fun_prop
    have hg' : G ∘ (ContinuousMap.evalFinset J : Profile → J → ℝ) =
        fun f => Complex.exp (∑ j ∈ S, lam j * (p.increment f j : ℂ)) := by
      funext f
      unfold G
      simp only [Function.comp_apply, ContinuousMap.evalFinset_apply, prev, next,
        Partition.increment]
      rw [← Finset.sum_attach S (fun j => lam j * ((f (p.unitPoint j.succ) -
        f (p.unitPoint j.castSucc) : ℝ) : ℂ))]
      rfl
    have h := hind.comp hf hg
    rw [hg'] at h
    have ha : i ∉ S := fun hi => (lt_irrefl _) (hS _ hi)
    simp_rw [Finset.sum_insert ha, Complex.exp_add]
    have hx : (∫ f, Complex.exp (lam i * (p.increment f i : ℂ)) ∂wienerLaw L 2) =
        Complex.exp ((p.width i : ℂ) * (lam i)^2) := by
      rw [← complexMGF, complexMGF_gaussianReal (p.increment_law hL i)]
      have hw := p.width_pos i
      rw [Real.coe_toNNReal _ (by positivity)]
      push_cast
      congr 1
      ring
    rw [← hx, ← ih]
    exact h.integral_fun_mul_eq_mul_integral
      (hf.comp (by fun_prop)).aestronglyMeasurable
      (by unfold Partition.increment; fun_prop)

def gapAndFree (b : Profile × Profile) : Profile × Profile := (gap b, b.1 + b.2)

theorem gapAndFree_preserving (L : ℝ) :
    MeasurePreserving gapAndFree (layerLaw L) ((wienerLaw L 2).prod (wienerLaw L 2)) := by
  let T := fun f : Profile => Real.sqrt 2 • f
  have ht : Measurable T := measurable_const_smul _
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs : (wienerLaw L 1).map T = wienerLaw L 2 := by
    rw [wienerLaw, Geometry.wienerMeasure_map_smul, hsq, wienerLaw, one_mul,
      Real.toNNReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h : gapAndFree = Prod.map T T ∘ ContinuousLinearMap.rotation (-(Real.pi/4)) := by
    funext b
    simp only [gapAndFree, gap, Function.comp_apply, Prod.map_apply, T,
      ContinuousLinearMap.rotation_apply, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
      Real.sin_pi_div_four, neg_neg, smul_add, smul_smul]
    rw [show Real.sqrt 2 * -(Real.sqrt 2 / 2) = -1 by nlinarith,
      show Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 by nlinarith, neg_one_smul, one_smul, one_smul, sub_eq_add_neg]
  refine ⟨by unfold gapAndFree gap; fun_prop, ?_⟩
  rw [h, ← Measure.map_map (ht.prodMap ht) (ContinuousLinearMap.rotation _).continuous.measurable,
    layerLaw, wiener_rotation, ← Measure.map_prod_map _ _ ht ht, hs]

end KPZJT
