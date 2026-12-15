import KPZJT.Proofs.RobinTransition
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


variable {L T : ℝ}

theorem isFlow (hL : 0 < L) (u v : ℝ) :
    IsRobinFlow L u v (transition hL (robinSlopes u v).1 (-(robinSlopes u v).2)) := by
  refine ⟨fun _ => inferInstance,transition_zero ..,transition_add hL _ _,heat_regular hL u v,?_⟩
  intro T hT h
  have ht : 0 < (T:ℝ) := hT
  have hm := process_mild hL u v ht h
  refine ⟨⟨_,hm⟩,fun Z hz => ⟨fun Y hy => mild_unique hL u v ht h hz hy,
    (log_meas.comp ((ContinuousMap.measurable_eval 1).comp hz.1)).aemeasurable,?_⟩⟩
  rw [transition_pos _ _ _ hT,random_apply]
  exact Measure.map_congr ((mild_unique hL u v ht h hm hz).fun_comp (fun z => anchoredLog (z 1)))

theorem robin_flow (hL : 0 < L) (u v : ℝ) : IsRobinFlow L u v (robinK L u v) :=
  Classical.epsilon_spec ⟨_,isFlow hL u v⟩

theorem flow_unique (hL : 0 < L) (u v : ℝ) : ∃! K, IsRobinFlow L u v K :=
  ⟨_,robin_flow hL u v,fun _ h => h.unique (robin_flow hL u v)⟩

theorem robin_bind (hL : 0 < L) (u v : ℝ) {t : ℝ≥0} (ht : 0 < t)
    (μ : Measure AnchoredProfile) :
    μ.bind (robinK L u v t) =
      (μ.prod (noiseLaw t)).map (Function.uncurry
        (next hL (robinSlopes u v).1 (-(robinSlopes u v).2) (show 0 < (t:ℝ) from ht))) := by
  rw [(robin_flow hL u v).unique (isFlow hL u v),transition_pos _ _ _ ht]
  have h := bind_random (t:ℝ)
    (next_joint hL (robinSlopes u v).1 (-(robinSlopes u v).2) (show 0 < (t:ℝ) from ht))
    μ measurable_id
  rw [Measure.map_id] at h
  exact h

def overlapSpace (f g : Profile) := ∫ x, f x * g x

theorem overlap_swap (f g : Profile) : overlapSpace f g = overlapSpace g f := by
  simp only [overlapSpace,mul_comm]

theorem overlap_test {a b : ℝ} {Z : SHEField} {f : Profile} {X : RV}
    (h : Stable L a b T f Z) (hT : 0 < T) (hx : Cyl X) (g : Profile) :
    test T X (fun ω => overlapSpace g (Z ω 1)) = bil (liftReal g) (h.motion hx T) := by
  unfold overlapSpace
  rw [h.test_weight hx.linear 1 g.continuous]
  unfold bil
  simp only [Complex.real_smul,liftReal_apply,h.motion_apply,motion,posTime_end hT,response]

theorem duality (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (f g : Profile) :
    (fun ω => overlapSpace g (process hL a b hT f (backward T ω) 1))
      =ᵐ[noiseLaw T] fun ω => overlapSpace f (process hL a b hT g ω 1) := by
  have F := process_stable hL a b hT f
  have G := process_stable hL a b hT g
  refine test_pull (Y := fun ω => overlapSpace g (process hL a b hT f ω 1))
    (backward_preserving hT) (backward_preserving hT).measurable (backward_inv hT)
    (F.int_weight 1 g.continuous).integral_prod_left
    (G.int_weight 1 f.continuous).integral_prod_left ?_
  intro X hx
  have hy := hx.comp (backward_cyl T)
  change _ = test T (X ∘ backward T) _
  rw [overlap_test F hT hx,overlap_test G hT hy,bil_swap (liftReal g)]
  have he := F.pair_start G hL hT hT le_rfl hx hy (opposite_reverse hx hT hT le_rfl le_rfl)
  rw [← mass_back hT hx] at he
  exact mul_left_cancel₀ (mass_ne _ hx.linear) he

end KPZJT.Robin
