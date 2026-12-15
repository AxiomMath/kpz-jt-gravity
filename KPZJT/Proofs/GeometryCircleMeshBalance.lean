import KPZJT.Proofs.GeometryCircleMeshVariation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace KPZJT.Geometry

private theorem dilationTangent_integral_zero {n : ℕ} (hn : 0 < n) (θ : ℝ) (η : Profile) :
    (∑ i : Fin n, circleMeshIncrement n (dilationTangent θ η) i) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (circleMeshIncrement n (dilationTangent θ η))]
  unfold circleMeshIncrement
  rw [Finset.sum_range_sub (fun i => dilationTangent θ η (circleMeshPoint n i)),
    circleMeshPoint_last hn,circleMeshPoint_zero,(dilationTangent_endpoints θ η).1,
    (dilationTangent_endpoints θ η).2,sub_self]

private theorem dilationTangent_mesh_pairing {n : ℕ} (hn : 0 < n) {sig : ℝ} (hSig : 0 < sig)
    (θ : ℝ) (x : Fin n → ℝ) :
    let η := circleMeshGaussianBridge n x
    (∑ i : Fin n, x i*circleMeshIncrement n (dilationTangent θ η) i) / (sig/n) =
      -(dilationEnergyPairing θ η)/sig := by
  intro η
  let X := dilationTangent θ η
  have hSum : (∑ i : Fin n, x i*circleMeshIncrement n X i) =
      ∑ i : Fin n, circleMeshIncrement n η i*circleMeshIncrement n X i := by
    have h (i : Fin n) : x i = circleMeshIncrement n η i + circleMeshGaussianPath n x 1/n := by
      dsimp only [η]; rw [circleMeshGaussianBridge_increment]; ring
    calc
      _ = ∑ i : Fin n, (circleMeshIncrement n η i + circleMeshGaussianPath n x 1/n)*
          circleMeshIncrement n X i := Finset.sum_congr rfl (fun i _ => congrArg (·*circleMeshIncrement n X i) (h i))
      _ = _ := by
        simp_rw [add_mul,Finset.sum_add_distrib,← Finset.mul_sum]
        change _ + (circleMeshGaussianPath n x 1/n)*(∑ i : Fin n, circleMeshIncrement n X i) = _
        rw [dilationTangent_integral_zero hn θ η,mul_zero,add_zero]
  rw [hSum,div_div_eq_mul_div]
  congr 1
  rw [mul_comm (∑ i : Fin n, _),Finset.mul_sum]
  let j (i : ℕ) := (n : ℝ)*circleMeshIncrement n η i*circleMeshIncrement n X i
  have hj : (∑ i : Fin n, (n : ℝ)*(circleMeshIncrement n η i*circleMeshIncrement n X i)) =
      ∑ i ∈ Finset.range n, j i := by
    simp_rw [← mul_assoc]
    exact Fin.sum_univ_eq_sum_range j n
  rw [hj]
  have hEq := circleMeshEnergy_pairing hn η
    ((circleMeshGaussianBridge_endpoints n x).1.trans (circleMeshGaussianBridge_endpoints n x).2.symm)
    θ circleDilationGeneratorFirst_hasDerivAt circleDilationGeneratorSecond_hasDerivAt
    circleDilationGeneratorThird_lipschitz.continuous circleDilationGeneratorSecond_periodic
  rw [show circleMeshInterpolation n η = η from circleMeshInterpolation_gaussianBridge hn x] at hEq
  change _ = -dilationEnergyPairing θ η at hEq
  rw [← hEq]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have h₀ := clockPrimitiveProfile_apply η θ (circleMeshPoint n k)
  have h₁ := clockPrimitiveProfile_apply η θ (circleMeshPoint n (k+1))
  rw [circleMeshPoint_coe hk'.le] at h₀
  rw [circleMeshPoint_coe hk', Nat.cast_succ] at h₁
  unfold j X circleMeshIncrement dilationTangent clockFlowTangent
  simp only [ContinuousMap.coe_mk]
  rw [h₀,h₁]
  ring

set_option maxHeartbeats 1900000 in
/-- A single mesh integration-by-parts identity for the circle dilation field. -/
theorem circleMesh_dilationBalance {sig : ℝ} (hSig : 0 < sig) (θ : ℝ)
    (n : ℕ) {F : Profile → ℝ} (hF : ContDiff ℝ 1 F) {C R : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hBound : ∀ η, ‖F η‖ ≤ C)
    (hDeriv : ∀ η h, ‖fderiv ℝ F η h‖ ≤ C*Real.exp (R*‖η‖)*‖h‖) :
    (∫ η, fderiv ℝ F (circleMeshInterpolation (n+1) η)
      (circleMeshInterpolation (n+1) (dilationTangent θ (circleMeshInterpolation (n+1) η)))
      ∂bridgeLaw 1 sig 0) =
    ∫ η, F (circleMeshInterpolation (n+1) η) *
      (-(dilationEnergyPairing θ (circleMeshInterpolation (n+1) η))/sig -
        circleMeshTrace (n+1) (circleMeshInterpolation (n+1) η) θ circleDilationGeneratorSecond)
        ∂bridgeLaw 1 sig 0 := by
  let m := n+1
  let v := (sig/m).toNNReal
  let P := Measure.pi fun _ : Fin m => gaussianReal 0 v
  let Q := bridgeLaw 1 sig 0
  let J := circleMeshInterpolationCLM m
  let B := circleMeshGaussianBridgeCLM m
  let f := F ∘ B
  let V (x : Fin m → ℝ) (i : Fin m) := circleMeshIncrement m (dilationTangent θ (B x)) i
  have hm : 0 < m := Nat.succ_pos n
  have hM : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hv : 0 < (v : ℝ) := by
    change 0 < ((sig/m).toNNReal : ℝ)
    rw [Real.coe_toNNReal _ (div_nonneg hSig.le hM.le)]
    exact div_pos hSig hM
  have hMap : P.map B = Q.map J := (circleMeshGaussianBridge_jointLaw hSig.le hm).symm
  have hf : ContDiff ℝ 1 f := hF.comp B.contDiff
  have hV (i : Fin m) : ContDiff ℝ 1 (fun x => V x i) := by
    let G (j : ℕ) (x : Fin m → ℝ) := clockPrimitiveProfile (B x) (circleMeshPoint m j)
    have hG (j : ℕ) : ContDiff ℝ 1 (G j) := by
      change ContDiff ℝ 1 ((ContinuousMap.evalCLM ℝ (circleMeshPoint m j)) ∘ clockPrimitiveProfile ∘ B)
      exact (ContinuousMap.evalCLM ℝ (circleMeshPoint m j)).contDiff.comp
        (contDiff_clockPrimitiveProfile.comp B.contDiff)
    have hCos : ContDiff ℝ 1 circleDilationGeneratorFirst := by unfold circleDilationGeneratorFirst; fun_prop
    have hθ : ContDiff ℝ 1 (fun _ : Fin m → ℝ => θ) := contDiff_const
    have hConst : ContDiff ℝ 1 (fun _ : Fin m → ℝ => circleDilationGeneratorFirst θ) := contDiff_const
    have h1 := (hCos.comp (hθ.add (hG (i.val+1)))).sub hConst
    have h0 := (hCos.comp (hθ.add (hG i.val))).sub hConst
    exact h1.sub h0
  have hVle (x : Fin m → ℝ) (i : Fin m) : ‖V x i‖ ≤ 4 := by
    have hT := norm_dilationTangent_le θ (B x)
    exact (((norm_sub_le _ _).trans (add_le_add
      ((dilationTangent θ (B x)).norm_coe_le_norm (circleMeshPoint m (i.val+1)))
      ((dilationTangent θ (B x)).norm_coe_le_norm (circleMeshPoint m i.val)))).trans (by linarith))
  have hD (x h : Fin m → ℝ) : fderiv ℝ f x h = fderiv ℝ F (B x) (B h) := by
    rw [((hF.differentiable one_ne_zero (B x)).hasFDerivAt.comp x B.hasFDerivAt).fderiv]
    rfl
  have hVD (x h : Fin m → ℝ) (i : Fin m) :
      fderiv ℝ (fun x => V x i) x h =
        circleDilationGeneratorSecond (θ+clockPrimitiveProfile (B x) (circleMeshPoint m (i.val+1))) *
          fderiv ℝ clockPrimitiveProfile (B x) (B h) (circleMeshPoint m (i.val+1)) -
        circleDilationGeneratorSecond (θ+clockPrimitiveProfile (B x) (circleMeshPoint m i.val)) *
          fderiv ℝ clockPrimitiveProfile (B x) (B h) (circleMeshPoint m i.val) := by
    let g (j : ℕ) (x : Fin m → ℝ) := clockPrimitiveProfile (B x) (circleMeshPoint m j)
    have hG (j : ℕ) := (ContinuousMap.evalCLM ℝ (circleMeshPoint m j)).hasFDerivAt.comp x
      ((contDiff_clockPrimitiveProfile.differentiable one_ne_zero (B x)).hasFDerivAt.comp x B.hasFDerivAt)
    have hS (j : ℕ) := (circleDilationGeneratorFirst_hasDerivAt (θ+g j x)).comp_hasFDerivAt x ((hG j).const_add θ)
    have h := ((hS (i.val+1)).sub_const (circleDilationGeneratorFirst θ)).sub
      ((hS i.val).sub_const (circleDilationGeneratorFirst θ))
    change HasFDerivAt (fun x => V x i) _ x at h
    rw [h.fderiv]
    simp [ContinuousLinearMap.comp_apply,ContinuousMap.evalCLM_apply,g,smul_eq_mul]
  have hVF (i : Fin m) : Integrable (fun x => f x*V x i) P :=
    Integrable.of_bound (hf.continuous.mul (hV i).continuous).aestronglyMeasurable (C*4)
      (ae_of_all _ fun x => by rw [norm_mul]; exact mul_le_mul (hBound _) (hVle _ _) (norm_nonneg _) hC)
  have hXF (i : Fin m) : Integrable (fun x => x i*(f x*V x i)) P := by
    have hI : Integrable (fun x => x i) P :=
      (measurePreserving_eval (fun _ : Fin m => gaussianReal 0 v) i).integrable_comp_of_integrable
        ((memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable (by norm_num))
    refine (hI.norm.mul_const (C*4)).mono'
      ((continuous_apply i).mul (hf.continuous.mul (hV i).continuous)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hBound _) (hVle _ _) (norm_nonneg _) hC) (norm_nonneg _)
  have hMoment : Integrable (fun x => Real.exp (R*‖B x‖)) P := by
    have hC' : Continuous (fun η : Profile => Real.exp (R*‖η‖)) := by fun_prop
    change Integrable ((fun η : Profile => Real.exp (R*‖η‖)) ∘ B) P
    rw [← integrable_map_measure hC'.aestronglyMeasurable B.continuous.measurable.aemeasurable,hMap,
      integrable_map_measure hC'.aestronglyMeasurable J.continuous.measurable.aemeasurable]
    refine (bridgeLaw_integrable_exp_norm 1 sig 0 (3*R)).mono'
      (hC'.comp J.continuous).aestronglyMeasurable (ae_of_all _ fun η => ?_)
    change ‖Real.exp (R*‖circleMeshInterpolation m η‖)‖ ≤ _
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by
      have h := mul_le_mul_of_nonneg_left (circleMeshInterpolation_norm_le hm η) hR
      linarith)
  have hDF (i : Fin m) :
      Integrable (fun x => fderiv ℝ f x (Pi.single i 1)*V x i) P := by
    let e : Fin m → ℝ := Pi.single i (1 : ℝ)
    refine (hMoment.const_mul (4*C*‖B e‖)).mono'
      (((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul (hV i).continuous).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [norm_mul,hD]
    exact (mul_le_mul (hDeriv _ _) (hVle _ _) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hTF (i : Fin m) :
      Integrable (fun x => f x*fderiv ℝ (fun y => V y i) x (Pi.single i 1)) P := by
    let e : Fin m → ℝ := Pi.single i (1 : ℝ)
    refine Integrable.of_bound
      (hf.continuous.mul ((hV i).continuous_fderiv (by norm_num) |>.clm_apply continuous_const)).aestronglyMeasurable
      (C*(8*Real.pi*‖B e‖)) (ae_of_all _ fun x => ?_)
    rw [norm_mul,hVD]
    apply mul_le_mul (hBound _) _ (norm_nonneg _) hC
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    have hBoundP (j : ℕ) :
        ‖fderiv ℝ clockPrimitiveProfile (B x) (B e) (circleMeshPoint m j)‖ ≤ 2*‖B e‖ :=
      ((fderiv ℝ clockPrimitiveProfile (B x) (B e)).norm_coe_le_norm _).trans
        (norm_fderiv_clockPrimitiveProfile_apply_le _ _)
    have hBoundM (j : ℕ) :
        ‖circleDilationGeneratorSecond (θ+clockPrimitiveProfile (B x) (circleMeshPoint m j))‖ *
        ‖fderiv ℝ clockPrimitiveProfile (B x) (B e) (circleMeshPoint m j)‖ ≤
          (2*Real.pi)*(2*‖B e‖) := mul_le_mul (norm_circleDilationGeneratorSecond _)
            (hBoundP j) (norm_nonneg _) (by positivity)
    linarith [hBoundM i.val,hBoundM (i.val+1)]
  have hGauss := gaussianPi_integral_directional (NNReal.coe_ne_zero.mp hv.ne') (hf.differentiable one_ne_zero)
    (fun i => (hV i).differentiable one_ne_zero) hVF hXF hDF hTF
  let L (η : Profile) := fderiv ℝ F η (J (dilationTangent θ η))
  let K (η : Profile) := F η*(-dilationEnergyPairing θ η/sig - circleMeshTrace m η θ circleDilationGeneratorSecond)
  have hEqL (x : Fin m → ℝ) : fderiv ℝ f x (V x) = L (B x) := by
    rw [hD]
    have hE := dilationTangent_endpoints θ (B x)
    change fderiv ℝ F (B x) (circleMeshGaussianBridge m
      (fun i : Fin m => circleMeshIncrement m (dilationTangent θ (B x)) i)) = _
    rw [circleMeshGaussianBridge_of_increments hm _ hE.1 hE.2]
    rfl
  have hEqK (x : Fin m → ℝ) :
      f x * ((∑ i, x i*V x i)/(v : ℝ) -
        ∑ i, fderiv ℝ (fun y => V y i) x (Pi.single i 1)) = K (B x) := by
    simp_rw [hVD]
    change F (B x) * ((∑ i, x i*V x i)/(v : ℝ) -
      circleMeshTrace m (B x) θ circleDilationGeneratorSecond) = _
    rw [show (v : ℝ) = sig/m from Real.coe_toNNReal _ (div_nonneg hSig.le hM.le)]
    have hPair := dilationTangent_mesh_pairing hm hSig θ x
    change (∑ i, x i*V x i)/(sig/m) = -(dilationEnergyPairing θ (B x))/sig at hPair
    rw [hPair]
  have hMeasL : Measurable L := ((hF.continuous_fderiv (by norm_num)).clm_apply
    (J.continuous.comp (continuous_dilationTangent θ))).measurable
  have hMeasK : Measurable K := by
    have hTrace := continuous_circleMeshTrace m θ circleDilationGeneratorSecond_lipschitz.continuous
    exact (hF.continuous.mul (((continuous_dilationEnergyPairing θ).neg.div_const sig).sub hTrace)).measurable
  change (∫ η, L (J η) ∂Q) = ∫ η, K (J η) ∂Q
  rw [← integral_map J.continuous.measurable.aemeasurable hMeasL.aestronglyMeasurable,
    ← integral_map J.continuous.measurable.aemeasurable hMeasK.aestronglyMeasurable,← hMap,
    integral_map B.continuous.measurable.aemeasurable hMeasL.aestronglyMeasurable,
    integral_map B.continuous.measurable.aemeasurable hMeasK.aestronglyMeasurable]
  change (∫ x, fderiv ℝ f x (V x) ∂P) =
    ∫ x, f x * ((∑ i, x i*V x i)/(v : ℝ) -
      ∑ i, fderiv ℝ (fun y => V y i) x (Pi.single i 1)) ∂P at hGauss
  simp_rw [hEqL,hEqK] at hGauss
  exact hGauss

private theorem tendsto_circleMeshInterpolation_of_tendsto {ηn : ℕ → Profile} {η : Profile}
    (hη : Tendsto ηn atTop (𝓝 η)) :
    Tendsto (fun n => circleMeshInterpolation n (ηn n)) atTop (𝓝 η) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_gt_atTop (0 : ℕ), (Metric.tendsto_nhds.mp hη) (ε/6) (by positivity),
    (Metric.tendsto_nhds.mp (tendsto_circleMeshInterpolation η)) (ε/2) (half_pos hε)]
    with n hn hNear hFixed
  have h := circleMeshInterpolation_norm_le hn (ηn n-η)
  change ‖circleMeshInterpolationCLM n (ηn n-η)‖ ≤ _ at h
  rw [map_sub, ← dist_eq_norm, ← dist_eq_norm] at h
  change dist (circleMeshInterpolation n (ηn n)) (circleMeshInterpolation n η) ≤ _ at h
  exact (dist_triangle _ (circleMeshInterpolation n η) _).trans_lt (by linarith)

set_option maxHeartbeats 1200000 in
/-- The bridge integration-by-parts identity in the direction of the circle dilation. -/
theorem integral_dilationTangent_bridge {sig : ℝ} (hSig : 0 < sig) (θ : ℝ)
    {F : Profile → ℝ} (hF : ContDiff ℝ 1 F) {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hBound : ∀ η, ‖F η‖ ≤ C)
    (hDeriv : ∀ η h, ‖fderiv ℝ F η h‖ ≤ C*Real.exp (R*‖η‖)*‖h‖) :
    (∫ η, fderiv ℝ F η (dilationTangent θ η) ∂bridgeLaw 1 sig 0) =
      ∫ η, F η*(-dilationEnergyPairing θ η/sig+circleDilationGeneratorFirst θ) ∂bridgeLaw 1 sig 0 := by
  let P := bridgeLaw 1 sig 0
  let L (n : ℕ) (η : Profile) := fderiv ℝ F (circleMeshInterpolation n η)
    (circleMeshInterpolation n (dilationTangent θ (circleMeshInterpolation n η)))
  let K (n : ℕ) (η : Profile) := F (circleMeshInterpolation n η) *
    (-dilationEnergyPairing θ (circleMeshInterpolation n η)/sig -
      circleMeshTrace n (circleMeshInterpolation n η) θ circleDilationGeneratorSecond)
  have hEq : (fun n => ∫ η, L n η ∂P) =ᶠ[atTop] fun n => ∫ η, K n η ∂P := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    cases n with
    | zero => omega
    | succ n => exact circleMesh_dilationBalance hSig θ n hF hC hR hBound hDeriv
  have hLeft :
      Tendsto (fun n => ∫ η, L n η ∂P) atTop
        (𝓝 (∫ η, fderiv ℝ F η (dilationTangent θ η) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun η => 6*C*Real.exp ((3*R)*‖η‖))
      ?_ ?_ ((bridgeLaw_integrable_exp_norm 1 sig 0 (3*R)).const_mul _) ?_
    · exact Eventually.of_forall fun n =>
        (((hF.continuous_fderiv (by norm_num)).comp (circleMeshInterpolationCLM n).continuous).clm_apply
          ((circleMeshInterpolationCLM n).continuous.comp ((continuous_dilationTangent θ).comp
            (circleMeshInterpolationCLM n).continuous))).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      exact ae_of_all _ fun η => by
        have hNorm := circleMeshInterpolation_norm_le hn η
        have hExp : Real.exp (R*‖circleMeshInterpolation n η‖) ≤ Real.exp ((3*R)*‖η‖) :=
          Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hNorm hR])
        have hT : ‖circleMeshInterpolation n (dilationTangent θ (circleMeshInterpolation n η))‖ ≤ 6 :=
          (circleMeshInterpolation_norm_le hn _).trans (by
            linarith [norm_dilationTangent_le θ (circleMeshInterpolation n η)])
        exact (hDeriv _ _).trans ((mul_le_mul (mul_le_mul_of_nonneg_left hExp hC) hT
          (norm_nonneg _) (by positivity)).trans_eq (by ring))
    · exact ae_of_all _ fun η => by
        have hD := ((hF.continuous_fderiv (by norm_num)).tendsto η).comp (tendsto_circleMeshInterpolation η)
        have hT := tendsto_circleMeshInterpolation_of_tendsto
          (((continuous_dilationTangent θ).tendsto η).comp (tendsto_circleMeshInterpolation η))
        exact ((continuous_fst.clm_apply continuous_snd :
          Continuous (fun p : (Profile →L[ℝ] ℝ) × Profile => p.1 p.2)).tendsto _).comp
            (hD.prodMk_nhds hT)
  have hRight :
      Tendsto (fun n => ∫ η, K n η ∂P) atTop
        (𝓝 (∫ η, F η*(-dilationEnergyPairing θ η/sig+circleDilationGeneratorFirst θ) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun η => (C*(2*Real.pi)^2/sig)*Real.exp (12*‖η‖) + C*(2*Real.pi)) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun n =>
        ((hF.continuous.mul (((continuous_dilationEnergyPairing θ).neg.div_const sig).sub
          (continuous_circleMeshTrace n θ circleDilationGeneratorSecond_lipschitz.continuous))).comp
          (circleMeshInterpolationCLM n).continuous).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      exact ae_of_all _ fun η => by
        let x := circleMeshInterpolation n η
        have hNorm := circleMeshInterpolation_norm_le hn η
        have hE : ‖dilationEnergyPairing θ x‖ ≤ (2*Real.pi)^2*Real.exp (12*‖η‖) :=
          (norm_dilationEnergyPairing_le θ x).trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg _))
        have hT := norm_circleMeshTrace_le hn x θ (by positivity) norm_circleDilationGeneratorSecond
        change ‖F x*(-dilationEnergyPairing θ x/sig - circleMeshTrace n x θ circleDilationGeneratorSecond)‖ ≤ _
        rw [norm_mul]
        have hI := norm_sub_le (-dilationEnergyPairing θ x/sig)
          (circleMeshTrace n x θ circleDilationGeneratorSecond)
        rw [norm_div,norm_neg,Real.norm_of_nonneg hSig.le] at hI
        exact (mul_le_mul (hBound _) (hI.trans (add_le_add
          (div_le_div_of_nonneg_right hE hSig.le) hT)) (norm_nonneg _) hC).trans_eq (by ring)
    · exact ((bridgeLaw_integrable_exp_norm 1 sig 0 12).const_mul _).add (integrable_const _)
    · exact ae_of_all _ fun η => by
        have hη := tendsto_circleMeshInterpolation η
        have hT := tendsto_circleMeshTrace circleDilationGenerator_hasDerivAt
          circleDilationGeneratorFirst_hasDerivAt circleDilationGeneratorSecond_lipschitz
          circleDilationGenerator_periodic circleDilationGeneratorFirst_periodic θ hη
        have h := ((hF.continuous.tendsto η).comp hη).mul
          ((((continuous_dilationEnergyPairing θ).tendsto η).comp hη).neg.div_const sig |>.sub hT)
        simpa only [K, Function.comp_apply, sub_neg_eq_add] using h
  exact tendsto_nhds_unique (hLeft.congr' hEq) hRight

end KPZJT.Geometry
