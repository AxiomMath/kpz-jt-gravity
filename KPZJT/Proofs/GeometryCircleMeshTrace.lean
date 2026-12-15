import KPZJT.Proofs.GeometryCircleMeshBridge
import KPZJT.Proofs.GeometryCirclePathDerivatives
import KPZJT.Proofs.GeometryCircleMeshAverage

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace KPZJT.Geometry

/-- The diagonal sum of the normalized-clock field in Gaussian increment coordinates. -/
def circleMeshTrace (n : ℕ) (η : Profile) (θ : ℝ) (v₂ : ℝ → ℝ) : ℝ :=
  ∑ i : Fin n,
    let b := circleMeshGaussianBridge n (Pi.single i (1 : ℝ))
    let p := clockPrimitiveProfile η
    let dp := fderiv ℝ clockPrimitiveProfile η b
    let t₀ := circleMeshPoint n i.val
    let t₁ := circleMeshPoint n (i.val+1)
    v₂ (θ+p t₁)*dp t₁ - v₂ (θ+p t₀)*dp t₀

theorem continuous_circleMeshTrace (n : ℕ) (θ : ℝ) {v₂ : ℝ → ℝ} (hv₂ : Continuous v₂) :
    Continuous (fun η => circleMeshTrace n η θ v₂) := by
  unfold circleMeshTrace
  exact continuous_finsetSum _ (fun i _ => by
    have hEval (k : ℕ) := ((ContinuousMap.evalCLM ℝ (circleMeshPoint n k)).continuous.comp
      contDiff_clockPrimitiveProfile.continuous)
    have hD := (contDiff_clockPrimitiveProfile.continuous_fderiv (by norm_num)).clm_apply
      (continuous_const (y := circleMeshGaussianBridge n (Pi.single i 1)))
    exact ((hv₂.comp (continuous_const.add (hEval (i.val+1)))).mul
      ((continuous_eval_const _).comp hD)).sub
      ((hv₂.comp (continuous_const.add (hEval i.val))).mul ((continuous_eval_const _).comp hD)))

private theorem sum_meshTrace_telescope {n k : ℕ} (hk : k < n) (a : ℕ → ℝ)
    (h₀ : a 0 = 0) (h₁ : a n = 0) (s t : ℝ) :
    (∑ i ∈ Finset.range n, (a (i+1)-a i)*
      ((if i < k then 1 else 0)+s*(if i = k then 1 else 0)-t)) =
      (1-s)*a k+s*a (k+1) := by
  have h₁' : (∑ i ∈ Finset.range n, (a (i+1)-a i)*(if i < k then 1 else 0)) = a k := by
    have hSub := Finset.range_mono hk.le
    calc
      _ = ∑ i ∈ Finset.range k, (a (i+1)-a i)*(if i < k then 1 else 0) :=
        (Finset.sum_subset hSub (fun i _ hi => by
          rw [if_neg (show ¬ i < k from fun h => hi (Finset.mem_range.mpr h)),mul_zero])).symm
      _ = a k := by
        rw [Finset.sum_congr rfl (fun i hi => by rw [if_pos (Finset.mem_range.mp hi),mul_one]),
          Finset.sum_range_sub,h₀,sub_zero]
  have h₂ : (∑ i ∈ Finset.range n, (a (i+1)-a i)*(if i = k then 1 else 0)) = a (k+1)-a k := by
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk) (fun i _ hi => by simp [hi]),if_pos rfl,mul_one]
  have h₃ : (∑ i ∈ Finset.range n, (a (i+1)-a i)) = 0 := by
    rw [Finset.sum_range_sub,h₀,h₁,sub_self]
  simp_rw [mul_sub,mul_add, ← mul_assoc,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul]
  have hS :
      (∑ i ∈ Finset.range n, (a (i+1)-a i)*s*(if i = k then 1 else 0)) =
        (∑ i ∈ Finset.range n, (a (i+1)-a i)*(if i = k then 1 else 0))*s := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hS,h₁',h₂,h₃]
  ring

private def clockTraceCoefficient (n : ℕ) (η : Profile) (θ : ℝ) (v₂ : ℝ → ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  v₂ (θ+clockPrimitiveProfile η (circleMeshPoint n j)) *
    ((if t ≤ (circleMeshPoint n j : ℝ) then 1 else 0)-clockPrimitiveProfile η (circleMeshPoint n j))

private theorem clockTraceCoefficient_ioc (n : ℕ) (η : Profile) (θ : ℝ) (v₂ : ℝ → ℝ)
    (j : ℕ) :
    Measurable (clockTraceCoefficient n η θ v₂ j) := by
  unfold clockTraceCoefficient
  exact measurable_const.mul ((measurable_const.ite
    (measurableSet_le measurable_id measurable_const) measurable_const).sub measurable_const)

private theorem clockTraceCoefficient_bound (n : ℕ) (η : Profile) (θ : ℝ) (v₂ : ℝ → ℝ)
    (j : ℕ) (t : ℝ) :
    ‖clockTraceCoefficient n η θ v₂ j t‖ ≤
      ‖v₂ (θ+clockPrimitiveProfile η (circleMeshPoint n j))‖ *
        (1+‖clockPrimitiveProfile η (circleMeshPoint n j)‖) := by
  unfold clockTraceCoefficient
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sub_le _ _).trans
  apply add_le_add_left
  split_ifs <;> norm_num

private theorem clockTraceCoefficient_integral {n : ℕ} (η b : Profile) (θ : ℝ) (v₂ : ℝ → ℝ)
    (j : ℕ) :
    (∫ t in (0 : ℝ)..1, clockTraceCoefficient n η θ v₂ j t *
      (clockVelocityProfile η*b) (clampUnit t)) =
      v₂ (θ+clockPrimitiveProfile η (circleMeshPoint n j)) *
        fderiv ℝ clockPrimitiveProfile η b (circleMeshPoint n j) := by
  let C := clockPrimitiveProfile η (circleMeshPoint n j)
  let f : ℝ → ℝ := fun t => (clockVelocityProfile η*b) (clampUnit t)
  let u : ℝ := circleMeshPoint n j
  have hf : Continuous f := (clockVelocityProfile η*b).continuous.comp continuous_projIcc
  let I := ({t : ℝ | t ≤ u}).indicator f
  have hI : IntervalIntegrable I volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact Integrable.indicator (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Iic
  have hNormal : (∫ t in (0 : ℝ)..1, I t) = ∫ t in (0 : ℝ)..u, f t :=
    intervalIntegral.integral_indicator (circleMeshPoint n j).property
  have hPoint (t : ℝ) : clockTraceCoefficient n η θ v₂ j t * f t =
      v₂ (θ+C)*(I t-C*f t) := by
    unfold clockTraceCoefficient I
    change _ = v₂ (θ+C)*({t : ℝ | t ≤ u}.indicator f t-C*f t)
    by_cases ht : t ≤ u
    · rw [if_pos ht,Set.indicator_of_mem (show t ∈ {t : ℝ | t ≤ u} from ht)]
      ring
    · rw [if_neg ht,Set.indicator_of_notMem (show t ∉ {t : ℝ | t ≤ u} from ht)]
      ring
  change (∫ t in (0 : ℝ)..1, clockTraceCoefficient n η θ v₂ j t * f t) = _
  simp_rw [hPoint]
  have hMul : IntervalIntegrable (fun t => C*f t) volume 0 1 :=
    (hf.const_mul C).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hI hMul,
    hNormal,intervalIntegral.integral_const_mul,clockPrimitiveProfile_deriv_apply]
  rfl

private theorem integrable_clockTraceCoefficient_mul {n : ℕ} (η b : Profile) (θ : ℝ) (v₂ : ℝ → ℝ)
    (j : ℕ) :
    IntervalIntegrable (fun t => clockTraceCoefficient n η θ v₂ j t * (clockVelocityProfile η*b) (clampUnit t))
      volume 0 1 := by
  have hF : Measurable (fun t => (clockVelocityProfile η*b) (clampUnit t)) :=
    ((clockVelocityProfile η*b).continuous.comp continuous_projIcc).measurable
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine Integrable.of_bound ((clockTraceCoefficient_ioc n η θ v₂ j).mul hF).aestronglyMeasurable
    (‖v₂ (θ+clockPrimitiveProfile η (circleMeshPoint n j))‖ *
      (1+‖clockPrimitiveProfile η (circleMeshPoint n j)‖)*‖clockVelocityProfile η*b‖)
    (ae_of_all _ fun t => ?_)
  rw [norm_mul]
  exact mul_le_mul (clockTraceCoefficient_bound n η θ v₂ j t)
    ((clockVelocityProfile η*b).norm_coe_le_norm _) (norm_nonneg _) (by positivity)

private theorem clockPrimitiveProfile_zero (η : Profile) : clockPrimitiveProfile η 0 = 0 := by
  change (∫ t in (0 : ℝ)..0, clockVelocityProfile η (clampUnit t)) = 0
  simp

private theorem clockPrimitiveProfile_one (η : Profile) : clockPrimitiveProfile η 1 = 1 := by
  have h := clockPrimitiveProfile_apply η 0 1
  change 0+clockPrimitiveProfile η 1 = circleMeshLift η 0 1 at h
  simpa only [circleMeshLift_one,zero_add] using h

/-- On each mesh cell the diagonal derivative has an exact two-node integral formula. -/
theorem circleMeshTrace_eq_cell_integrals {n : ℕ} (hn : 0 < n) (η : Profile) (θ : ℝ) (v₂ : ℝ → ℝ) :
    circleMeshTrace n η θ v₂ =
      ∑ k ∈ Finset.range n,
        ∫ t in ((k : ℝ)/n)..(((k : ℝ)+1)/n), circleMeshVelocity η t *
          ((1-((n : ℝ)*t-k)) *
            (-clockPrimitiveProfile η (circleMeshPoint n k)) *
            v₂ (θ+clockPrimitiveProfile η (circleMeshPoint n k)) +
           ((n : ℝ)*t-k) * (1-clockPrimitiveProfile η (circleMeshPoint n (k+1))) *
            v₂ (θ+clockPrimitiveProfile η (circleMeshPoint n (k+1)))) := by
  let C := clockPrimitiveProfile η
  let p := circleMeshVelocity η
  let A (k : ℕ) : ℝ := (k : ℝ)/n
  let F (i : Fin n) (t : ℝ) :=
    (clockTraceCoefficient n η θ v₂ (i.val+1) t - clockTraceCoefficient n η θ v₂ i.val t) *
      (clockVelocityProfile η * circleMeshGaussianBridge n (Pi.single i (1 : ℝ))) (clampUnit t)
  have hInt (i : Fin n) : IntervalIntegrable (F i) volume 0 1 := by
    unfold F
    simp_rw [sub_mul]
    exact (integrable_clockTraceCoefficient_mul η _ θ v₂ (i.val+1)).sub
      (integrable_clockTraceCoefficient_mul η _ θ v₂ i.val)
  have hFull : circleMeshTrace n η θ v₂ = ∫ t in (0 : ℝ)..1, ∑ i : Fin n, F i t := by
    rw [intervalIntegral.integral_finsetSum (fun i _ => hInt i)]
    unfold circleMeshTrace
    apply Finset.sum_congr rfl
    intro i _
    unfold F
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub (integrable_clockTraceCoefficient_mul η _ θ v₂ (i.val+1))
      (integrable_clockTraceCoefficient_mul η _ θ v₂ i.val),
      clockTraceCoefficient_integral,clockTraceCoefficient_integral]
  have hA₀ : A 0 = 0 := by simp [A]
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hA₁ : A n = 1 := div_self hN.ne'
  have hA (k : ℕ) (hk : k < n) : A k ≤ A (k+1) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) hN.le
  have hAIn (k : ℕ) (hk : k < n) : uIoc (A k) (A (k+1)) ⊆ Ioc (0 : ℝ) 1 := by
    rw [uIoc_of_le (hA k hk)]
    exact Ioc_subset_Ioc (by unfold A; positivity)
      ((div_le_one hN).mpr (by exact_mod_cast hk))
  have hCell (k : ℕ) (hk : k < n) :
      IntervalIntegrable (fun t => ∑ i : Fin n, F i t) volume (A k) (A (k+1)) := by
    refine (intervalIntegrable_iff.mpr ?_)
    apply integrable_finsetSum
    intro i hi
    exact (hInt i).def'.mono_set (by simpa only [uIoc_of_le zero_le_one] using hAIn k hk)
  have hFull' : circleMeshTrace n η θ v₂ = ∫ t in A 0..A n, ∑ i : Fin n, F i t := by
    simpa only [hA₀,hA₁] using hFull
  rw [hFull', ← intervalIntegral.sum_integral_adjacent_intervals hCell]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have hEnd : A (k+1) = ((k : ℝ)+1)/n := by simp [A]
  rw [show A k = (k : ℝ)/n from rfl,hEnd]
  apply intervalIntegral.integral_congr_Ioo_of_le (by rw [← hEnd]; exact hA k hk')
  intro t ht
  have hBounds : t ∈ Ioo (0 : ℝ) 1 := by
    have h₁ : ((k : ℝ)+1)/n ≤ 1 := (div_le_one hN).mpr (by exact_mod_cast hk')
    exact ⟨(by positivity : 0 ≤ (k : ℝ)/n).trans_lt ht.1, ht.2.trans_le h₁⟩
  have hct : (clampUnit t : ℝ) = t :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hBounds.1.le,hBounds.2.le⟩)
  let a (j : ℕ) := clockTraceCoefficient n η θ v₂ j t
  have h₀ : a 0 = 0 := by
    unfold a clockTraceCoefficient
    simp [circleMeshPoint_zero, clockPrimitiveProfile_zero, not_le_of_gt hBounds.1]
  have h₁ : a n = 0 := by
    unfold a clockTraceCoefficient
    simp [circleMeshPoint_last hn,clockPrimitiveProfile_one,hBounds.2.le]
  have hFac (i : Fin n) : F i t = p t*((a (i.val+1)-a i.val) *
      ((if i.val < k then 1 else 0)+((n : ℝ)*t-k)*(if i.val = k then 1 else 0)-t)) := by
    unfold F
    rw [ContinuousMap.mul_apply, clockVelocityProfile_apply,
      circleMeshGaussianBridge_basis_on_cell hk' i (by rw [hct]; exact ht.1.le)
        (by rw [hct]; exact ht.2.le),hct]
    unfold p circleMeshVelocity a
    ring
  dsimp only
  simp_rw [hFac]
  rw [← Finset.mul_sum]
  let z (i : ℕ) : ℝ := (a (i+1)-a i)*
    ((if i < k then 1 else 0)+((n : ℝ)*t-k)*(if i = k then 1 else 0)-t)
  change p t*(∑ i : Fin n, z i.val) = _
  rw [Fin.sum_univ_eq_sum_range z]
  dsimp only [z]
  rw [sum_meshTrace_telescope hk' a h₀ h₁]
  have hL : ¬ t ≤ (circleMeshPoint n k : ℝ) := by rw [circleMeshPoint_coe hk'.le]; exact not_le.mpr ht.1
  have hR : t ≤ (circleMeshPoint n (k+1) : ℝ) := by
    rw [circleMeshPoint_coe hk',Nat.cast_succ]
    exact ht.2.le
  unfold a clockTraceCoefficient
  rw [if_neg hL,if_pos hR,zero_sub]
  ring

def sampledTraceProfile {v₂ : ℝ → ℝ} (hv₂ : Continuous v₂) (θ : ℝ) (η : Profile) : Profile :=
  ⟨fun t => v₂ (θ+clockPrimitiveProfile η t),
    hv₂.comp (continuous_const.add (clockPrimitiveProfile η).continuous)⟩

theorem continuous_sampledTraceProfile {L : NNReal} {v₂ : ℝ → ℝ} (hv₂ : LipschitzWith L v₂)
    (θ : ℝ) : Continuous (sampledTraceProfile hv₂.continuous θ) := by
  have h : LipschitzWith L (fun f : Profile =>
      (⟨fun t => v₂ (θ+f t),hv₂.continuous.comp (continuous_const.add f.continuous)⟩ : Profile)) := by
    apply LipschitzWith.of_dist_le_mul
    intro f g
    rw [dist_eq_norm]
    refine (ContinuousMap.norm_le _ (mul_nonneg L.coe_nonneg (dist_nonneg))).mpr fun t => ?_
    change ‖v₂ (θ+f t)-v₂ (θ+g t)‖ ≤ (L : ℝ)*dist f g
    rw [← dist_eq_norm]
    have hl := hv₂.dist_le_mul (θ+f t) (θ+g t)
    rw [dist_add_left] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist t) L.coe_nonneg)
  exact h.continuous.comp contDiff_clockPrimitiveProfile.continuous

theorem tendsto_circleMeshTrace {L : NNReal} {v v₁ v₂ : ℝ → ℝ}
    (hv : ∀ x, HasDerivAt v (v₁ x) x) (hv₁ : ∀ x, HasDerivAt v₁ (v₂ x) x)
    (hv₂ : LipschitzWith L v₂) (hPer : Function.Periodic v 1) (hPer₁ : Function.Periodic v₁ 1)
    (θ : ℝ) {η : Profile} {ηn : ℕ → Profile} (hη : Tendsto ηn atTop (𝓝 η)) :
    Tendsto (fun n => circleMeshTrace n (ηn n) θ v₂) atTop (𝓝 (-v₁ θ)) := by
  let vTest := sampledTraceProfile hv₂.continuous θ
  let f := fun f : Profile => clockVelocityProfile f
  let gL := fun f : Profile => -clockPrimitiveProfile f * vTest f
  let gR := fun f : Profile => (1-clockPrimitiveProfile f) * vTest f
  have hF : Continuous f := contDiff_clockVelocityProfile.continuous
  have hGL : Continuous gL :=
    (contDiff_clockPrimitiveProfile.continuous.neg).mul (continuous_sampledTraceProfile hv₂ θ)
  have hGR : Continuous gR :=
    (continuous_const.sub contDiff_clockPrimitiveProfile.continuous).mul
      (continuous_sampledTraceProfile hv₂ θ)
  have hL := tendsto_circleMeshAverage true ((hF.tendsto η).comp hη) ((hGL.tendsto η).comp hη)
  have hR := tendsto_circleMeshAverage false ((hF.tendsto η).comp hη) ((hGR.tendsto η).comp hη)
  have hEq : ∀ᶠ n : ℕ in atTop,
      circleMeshAverage true n (f (ηn n)) (gL (ηn n)) +
        circleMeshAverage false n (f (ηn n)) (gR (ηn n)) =
      circleMeshTrace n (ηn n) θ v₂ := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [circleMeshTrace_eq_cell_integrals hn]
    unfold circleMeshAverage
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    unfold circleMeshWeight circleMeshSample
    simp only [Bool.false_eq_true,ite_false,ite_true]
    have hC : Continuous (fun t => f (ηn n) (clampUnit t)) := (f (ηn n)).continuous.comp continuous_projIcc
    have hIL : Continuous (fun t => (1-((n : ℝ)*t-k))*f (ηn n) (clampUnit t)*gL (ηn n) (circleMeshPoint n k)) := by
      exact ((show Continuous (fun t : ℝ => 1-((n : ℝ)*t-k)) by fun_prop).mul hC).mul_const _
    have hIR : Continuous (fun t => ((n : ℝ)*t-k)*f (ηn n) (clampUnit t)*gR (ηn n) (circleMeshPoint n (k+1))) := by
      exact ((show Continuous (fun t : ℝ => (n : ℝ)*t-k) by fun_prop).mul hC).mul_const _
    rw [← intervalIntegral.integral_add (hIL.intervalIntegrable _ _) (hIR.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro t _
    unfold f gL gR vTest sampledTraceProfile
    simp only [ContinuousMap.mul_apply,ContinuousMap.neg_apply,ContinuousMap.sub_apply,
      ContinuousMap.one_apply,ContinuousMap.coe_mk,clockVelocityProfile_apply]
    unfold circleMeshVelocity
    ring
  have hLimit : (1/2 : ℝ)*(∫ t in (0 : ℝ)..1, f η (clampUnit t)*gL η (clampUnit t)) +
      (1/2 : ℝ)*(∫ t in (0 : ℝ)..1, f η (clampUnit t)*gR η (clampUnit t)) = -v₁ θ := by
    let φ := circleMeshLift η θ
    let P := circleMeshVelocity η
    have hIL : IntervalIntegrable (fun t => f η (clampUnit t)*gL η (clampUnit t)) volume 0 1 :=
      ((f η*gL η).continuous.comp continuous_projIcc).intervalIntegrable _ _
    have hIR : IntervalIntegrable (fun t => f η (clampUnit t)*gR η (clampUnit t)) volume 0 1 :=
      ((f η*gR η).continuous.comp continuous_projIcc).intervalIntegrable _ _
    rw [← mul_add, ← intervalIntegral.integral_add hIL hIR]
    have hI :
        (∫ t in (0 : ℝ)..1, f η (clampUnit t)*gL η (clampUnit t)+f η (clampUnit t)*gR η (clampUnit t)) =
          ∫ t in (0 : ℝ)..1, P t*((1-2*(φ t-θ))*v₂ (φ t)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hct : (clampUnit t : ℝ) = t :=
        congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ht)
      dsimp only
      unfold f gL gR vTest sampledTraceProfile P
      simp only [ContinuousMap.mul_apply,ContinuousMap.neg_apply,ContinuousMap.sub_apply,
        ContinuousMap.one_apply,ContinuousMap.coe_mk,clockVelocityProfile_apply]
      have hc : θ+clockPrimitiveProfile η (clampUnit t) = φ t := by
        rw [clockPrimitiveProfile_apply,hct]
      rw [hc, show clockPrimitiveProfile η (clampUnit t) = φ t-θ by linarith]
      unfold circleMeshVelocity
      ring
    rw [hI]
    let H (y : ℝ) := (1-2*(y-θ))*v₁ y+2*v y
    have hH (y : ℝ) : HasDerivAt H ((1-2*(y-θ))*v₂ y) y := by
      have hA := (hasDerivAt_const y (1 : ℝ)).sub (((hasDerivAt_id y).sub_const θ).const_mul 2)
      refine ((hA.mul (hv₁ y)).add ((hv y).const_mul 2)).congr_deriv ?_
      change (0-2*1)*v₁ y+(1-2*(y-θ))*v₂ y+2*v₁ y = _
      ring
    have hD (t : ℝ) : HasDerivAt (H ∘ φ) (P t*((1-2*(φ t-θ))*v₂ (φ t))) t := by
      exact ((hH (φ t)).comp t (circleMeshLift_hasDerivAt η θ t)).congr_deriv (mul_comm _ _)
    have hC : Continuous φ := continuous_iff_continuousAt.mpr fun t =>
      (circleMeshLift_hasDerivAt η θ t).continuousAt
    have hInt : IntervalIntegrable (fun t => P t*((1-2*(φ t-θ))*v₂ (φ t))) volume 0 1 := by
      have hP : Continuous P := continuous_circleMeshVelocity η
      have hV := hv₂.continuous
      exact (show Continuous (fun t => P t*((1-2*(φ t-θ))*v₂ (φ t))) by fun_prop).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t) hInt]
    simp only [Function.comp_apply,φ,circleMeshLift_zero,circleMeshLift_one,H,hPer θ,hPer₁ θ]
    ring
  rw [← hLimit]
  exact (hL.add hR).congr' hEq

theorem norm_circleMeshTrace_le {n : ℕ} (hn : 0 < n) (η : Profile) (θ : ℝ)
    {v₂ : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hv₂ : ∀ x, ‖v₂ x‖ ≤ B) :
    ‖circleMeshTrace n η θ v₂‖ ≤ B := by
  let a (k : ℕ) : ℝ := (k : ℝ)/n
  let p := circleMeshVelocity η
  let C (k : ℕ) := clockPrimitiveProfile η (circleMeshPoint n k)
  let W (k : ℕ) (t : ℝ) := ((1-((n : ℝ)*t-k))*(-C k)*v₂ (θ+C k) +
    ((n : ℝ)*t-k)*(1-C (k+1))*v₂ (θ+C (k+1)))
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hA (k : ℕ) : a k ≤ a (k+1) := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hN.le
  have hp : Continuous p := continuous_circleMeshVelocity η
  have hW (k : ℕ) : Continuous (W k) := by unfold W; fun_prop
  have hp₀ (t : ℝ) : 0 ≤ p t := div_nonneg (Real.exp_pos _).le (exponentialUnitArea_pos η).le
  have hC (k : ℕ) : C k ∈ Icc (0 : ℝ) 1 := clockPrimitiveProfile_mem_Icc η _
  have hPoint (k : ℕ) (t : ℝ) (ht : t ∈ Icc (a k) (a (k+1))) : ‖W k t‖ ≤ B := by
    have hl : (k : ℝ) ≤ (n : ℝ)*t := by
      linarith [(div_le_iff₀ hN).mp ht.1]
    have hr : (n : ℝ)*t ≤ (k : ℝ)+1 := by
      have hh : t ≤ ((k : ℝ)+1)/n := by simpa [a] using ht.2
      linarith [(le_div_iff₀ hN).mp hh]
    unfold W
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_mul,norm_mul,norm_neg,Real.norm_of_nonneg (hC k).1,
      Real.norm_of_nonneg (sub_nonneg.mpr (hC (k+1)).2),
      Real.norm_of_nonneg (by linarith : 0 ≤ 1-((n : ℝ)*t-k)),
      Real.norm_of_nonneg (sub_nonneg.mpr hl)]
    have hL := mul_le_mul
      (mul_le_of_le_one_right (by linarith : 0 ≤ 1-((n : ℝ)*t-k)) (hC k).2)
      (hv₂ (θ+C k)) (norm_nonneg _) (by linarith : 0 ≤ 1-((n : ℝ)*t-k))
    have hR := mul_le_mul (mul_le_of_le_one_right (sub_nonneg.mpr hl)
      (by linarith [(hC (k+1)).1] : 1-C (k+1) ≤ 1))
      (hv₂ (θ+C (k+1))) (norm_nonneg _) (sub_nonneg.mpr hl)
    linarith
  have hCell (k : ℕ) :
      ‖∫ t in a k..a (k+1), p t*W k t‖ ≤ B*∫ t in a k..a (k+1), p t := by
    refine (intervalIntegral.norm_integral_le_integral_norm (hA k)).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (hA k) ((hp.mul (hW k)).norm.intervalIntegrable _ _)
      ((hp.const_mul B).intervalIntegrable _ _)
    intro t ht
    change ‖p t*W k t‖ ≤ B*p t
    rw [norm_mul,Real.norm_of_nonneg (hp₀ t),mul_comm B]
    exact mul_le_mul_of_nonneg_left (hPoint k t ht) (hp₀ t)
  have hP : (∫ t in (0 : ℝ)..1, p t) = 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => circleMeshLift_hasDerivAt η θ t)
      (hp.intervalIntegrable _ _),circleMeshLift_zero,circleMeshLift_one]
    ring
  rw [circleMeshTrace_eq_cell_integrals hn]
  change ‖∑ k ∈ Finset.range n, ∫ t in ((k : ℝ)/n)..(((k : ℝ)+1)/n), p t*W k t‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.range n, B*∫ t in a k..a (k+1), p t := by
      apply Finset.sum_le_sum
      intro k _
      simpa [a] using hCell k
    _ = B := by
      rw [← Finset.mul_sum,intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hp.intervalIntegrable (a k) (a (k+1)))]
      have h₀ : a 0 = 0 := by simp [a]
      have h₁ : a n = 1 := div_self hN.ne'
      rw [h₀,h₁,hP,mul_one]

end KPZJT.Geometry
