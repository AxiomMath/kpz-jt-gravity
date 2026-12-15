import KPZJT.Proofs.NoiseHeat
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


variable {L t s : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def evolve (hL : 0 < L) (a b t : ℝ) : C(U,E) →L[ℝ] C(U,E) where
  toFun f := ⟨act (K L a b) t f,(act_cont hL a b f).comp (continuous_const.prodMk continuous_id)⟩
  map_add' f g := by
    ext1 x
    change act _ _ (f+g) x = act _ _ f x + act _ _ g x
    simpa only [add_sub_cancel_right] using (sub_eq_iff_eq_add.mp
      (act_sub (good_K hL a b).reg t (f+g) g x).symm)
  map_smul' c f := by
    ext1 x
    change act _ _ (c • f) x = c • act _ _ f x
    unfold act
    split
    · simp only [ContinuousMap.smul_apply,smul_comm _ c,integral_smul]
    rfl
  cont := ContinuousMap.continuous_of_continuous_uncurry _
    (act_cont_vary hL a b continuous_const continuous_fst continuous_snd)

theorem evolve_apply (hL : 0 < L) (a b t : ℝ) (f : C(U,E)) (x : U) :
    evolve hL a b t f x = act (K L a b) t f x := rfl

@[simp] theorem evolve_zero (hL : 0 < L) (a b : ℝ) (f : C(U,E)) : evolve hL a b 0 f = f := by
  ext1 x
  simp [evolve_apply,act]

theorem evolve_cont (hL : 0 < L) (a b : ℝ) {α : Type*} [TopologicalSpace α]
    {t : α → ℝ} {f : α → C(U,E)} (ht : Continuous t) (hf : Continuous f) :
    Continuous (fun p => evolve hL a b (t p) (f p)) :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (act_cont_vary hL a b (ht.comp continuous_fst) (hf.comp continuous_fst) continuous_snd)

theorem K_cont (hL : 0 < L) (a b : ℝ) (ht : 0 < t) :
    Continuous (fun p : U × U => K L a b t p.1 p.2) :=
  continuous_iff_continuousAt.mpr fun _ => Regular.comp (good_K hL a b).reg
    continuousAt_const continuousAt_fst continuousAt_snd ht

theorem evolve_add (hL : 0 < L) (a b : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) (f : C(U,E)) :
    evolve hL a b (t+s) f = evolve hL a b t (evolve hL a b s f) := by
  rcases ht.eq_or_lt with rfl|ht
  · simp
  rcases hs.eq_or_lt with rfl|hs
  · simp
  ext1 x
  have hk := Regular.spatial (good_K hL a b).reg ht x
  let g (z y : U) := (K L a b t x z * K L a b s z y) • f y
  have hc : Continuous (Function.uncurry g) :=
    ((hk.comp continuous_fst).mul (K_cont hL a b hs)).smul (f.continuous.comp continuous_snd)
  have hi : Integrable (Function.uncurry g) (volume.prod volume) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [evolve_apply,act_pos ht,act_pos hs,act_pos (add_pos ht hs)]
  calc
    _ = ∫ y, ∫ z, g z y := by simp only [g,integral_smul_const,K_comp hL a b ht hs]
    _ = ∫ z, ∫ y, g z y := (integral_integral_swap hi).symm
    _ = _ := by simp only [g,mul_smul,integral_smul]

theorem evolve_mono (hL : 0 < L) (a b t : ℝ) {f g : Profile} (h : ∀ x, f x ≤ g x)
    (x : U) : evolve hL a b t f x ≤ evolve hL a b t g x := by
  simp only [evolve_apply,act]
  split
  · rename_i ht
    exact integral_mono (act_int (good_K hL a b).reg ht f x) (act_int (good_K hL a b).reg ht g x)
      (fun y => mul_le_mul_of_nonneg_left (h y) (K_pos hL a b ht x y).le)
  exact h x

theorem evolve_one (hL : 0 < L) (a b t : ℝ) (x : U) : 0 < evolve hL a b t (1 : Profile) x := by
  rw [evolve_apply,act]
  split
  · rename_i ht
    simp only [ContinuousMap.one_apply,smul_eq_mul,mul_one]
    exact Geometry.integral_pos_of_pos_weight (intU (Regular.spatial (good_K hL a b).reg ht x))
      (K_pos hL a b ht x)
  exact zero_lt_one

theorem evolve_smul (hL : 0 < L) (a b t : ℝ) (c : ℂ) (f : C(U,ℂ)) :
    evolve hL a b t (c • f) = c • evolve hL a b t f := by
  ext1 x
  simp only [evolve_apply,ContinuousMap.smul_apply,act]
  split
  · simp only [ContinuousMap.smul_apply,smul_comm _ c,integral_smul]
  rfl

theorem evolve_map (hL : 0 < L) (a b t : ℝ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (p : E →L[ℝ] F) (f : C(U,E)) (g : C(U,F))
    (h : ∀ y, p (f y) = g y) (x : U) :
    p (evolve hL a b t f x) = evolve hL a b t g x := by
  rw [evolve_apply,evolve_apply,act,act]
  split
  · rw [← p.integral_comp_comm (act_int (good_K hL a b).reg ‹_› _ _)]
    simp only [map_smul,h]
  exact h _

end KPZJT.Robin
