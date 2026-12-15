import KPZJT.Proofs.GeometryCircleWeights
import PaperLib.Probability.FunctionalLimit.BrokenLine
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace KPZJT.Geometry

/-- Equally spaced sample at index k, clamped outside the mesh. -/
def circleMeshPoint (n k : ℕ) : unitInterval := clampUnit ((k : ℝ)/n)

theorem circleMeshPoint_coe {n k : ℕ} (hkn : k ≤ n) :
    (circleMeshPoint n k : ℝ) = (k : ℝ)/n := by
  unfold circleMeshPoint clampUnit
  have h : (k : ℝ)/n ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity,?_⟩
    by_cases hn : n = 0
    · simp [hn]
    · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr (by exact_mod_cast hkn)
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one h)

theorem circleMeshPoint_mono (n : ℕ) : Monotone (circleMeshPoint n) := by
  intro k l hkl
  exact (Set.monotone_projIcc zero_le_one) (div_le_div_of_nonneg_right (by exact_mod_cast hkl) (by positivity))

@[simp] theorem circleMeshPoint_zero (n : ℕ) : circleMeshPoint n 0 = 0 := by
  apply Subtype.ext
  simp [circleMeshPoint_coe]

theorem circleMeshPoint_last {n : ℕ} (hn : 0 < n) : circleMeshPoint n n = 1 := by
  apply Subtype.ext
  simp [circleMeshPoint_coe, Nat.ne_of_gt hn]

/-- Successive path increments on an equally spaced mesh. -/
def circleMeshIncrement (n : ℕ) (η : Profile) (k : ℕ) : ℝ :=
  η (circleMeshPoint n (k+1)) - η (circleMeshPoint n k)

theorem continuous_circleMeshIncrement (n k : ℕ) : Continuous (fun η => circleMeshIncrement n η k) := by
  unfold circleMeshIncrement
  fun_prop

/-- Interpolation that retains the initial value of the sampled path. -/
def circleMeshInterpolation (n : ℕ) (η : Profile) : Profile :=
  ContinuousMap.const _ (η 0) + brokenLine n (circleMeshIncrement n η)

theorem circleMeshInterpolation_at_node {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (η : Profile) :
    circleMeshInterpolation n η (circleMeshPoint n k) = η (circleMeshPoint n k) := by
  simp only [circleMeshInterpolation, ContinuousMap.add_apply, ContinuousMap.const_apply]
  rw [brokenLine_of_coe_eq_div hn _ (circleMeshPoint_coe hk)]
  unfold circleMeshIncrement
  rw [Finset.sum_range_sub (fun j => η (circleMeshPoint n j)), circleMeshPoint_zero]
  ring

theorem circleMeshInterpolation_norm_sub_le {n : ℕ} (hn : 0 < n) (η : Profile)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hOsc : ∀ s t : unitInterval, dist s t ≤ (n : ℝ)⁻¹ → dist (η s) (η t) ≤ ε) :
    ‖circleMeshInterpolation n η - η‖ ≤ ε := by
  refine (ContinuousMap.norm_le (circleMeshInterpolation n η - η) hε).mpr fun t => ?_
  by_cases h : t = 1
  · subst t
    have hh := circleMeshInterpolation_at_node hn (le_rfl (a := n)) η
    rw [circleMeshPoint_last hn] at hh
    simp [hh,hε]
  let k := ⌊(n : ℝ)*(t : ℝ)⌋₊
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hNonneg : 0 ≤ (n : ℝ)*(t : ℝ) := mul_nonneg hN.le t.2.1
  have hLo : (k : ℝ) / n ≤ (t : ℝ) :=
    (div_le_iff₀ hN).mpr (by rw [mul_comm]; exact Nat.floor_le hNonneg)
  have hHi : (t : ℝ) ≤ ((k : ℝ)+1)/n :=
    (le_div_iff₀ hN).mpr (by rw [mul_comm]; exact (Nat.lt_floor_add_one ((n : ℝ)*(t : ℝ))).le)
  have hk : k < n := by
    apply (Nat.floor_lt hNonneg).mpr
    have ht : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun he => h (Subtype.ext he))
    simpa only [mul_one] using mul_lt_mul_of_pos_left ht hN
  obtain ⟨hθ₀,hθ₁,hθ⟩ := brokenLine_convex_on_subinterval hk (circleMeshIncrement n η) hLo hHi
  have hP (m : ℕ) : (∑ j ∈ Finset.range m, circleMeshIncrement n η j) =
      η (circleMeshPoint n m) - η 0 := by
    unfold circleMeshIncrement
    rw [Finset.sum_range_sub (fun j => η (circleMeshPoint n j)),circleMeshPoint_zero]
  rw [hP,hP] at hθ
  let θ : ℝ := (n : ℝ)*(t : ℝ)-k
  have h₀ : dist (circleMeshPoint n k) t ≤ (n : ℝ)⁻¹ := by
    change |(circleMeshPoint n k : ℝ) - (t : ℝ)| ≤ _
    rw [circleMeshPoint_coe hk.le,abs_of_nonpos (sub_nonpos.mpr hLo)]
    rw [← one_div]
    linarith [hHi,add_div (k : ℝ) 1 n]
  have h₁ : dist (circleMeshPoint n (k+1)) t ≤ (n : ℝ)⁻¹ := by
    change |(circleMeshPoint n (k+1) : ℝ) - (t : ℝ)| ≤ _
    rw [circleMeshPoint_coe hk, Nat.cast_succ, abs_of_nonneg (sub_nonneg.mpr hHi)]
    rw [← one_div]
    linarith [hLo,add_div (k : ℝ) 1 n]
  change ‖η 0 + brokenLine n (circleMeshIncrement n η) t - η t‖ ≤ ε
  rw [hθ]
  have hConvex :
      η 0 + ((1-θ)*(η (circleMeshPoint n k)-η 0) +
        θ*(η (circleMeshPoint n (k+1))-η 0)) - η t =
      (1-θ)*(η (circleMeshPoint n k)-η t) + θ*(η (circleMeshPoint n (k+1))-η t) := by ring
  simp only [smul_eq_mul]
  rw [hConvex]
  have hA := hOsc _ _ h₀
  have hB := hOsc _ _ h₁
  rw [Real.dist_eq] at hA hB
  calc
    _ ≤ ‖(1-θ)*(η (circleMeshPoint n k)-η t)‖ + ‖θ*(η (circleMeshPoint n (k+1))-η t)‖ := norm_add_le _ _
    _ ≤ (1-θ)*ε+θ*ε := by
      rw [norm_mul,norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr hθ₁),Real.norm_of_nonneg hθ₀]
      exact add_le_add (mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hθ₁))
        (mul_le_mul_of_nonneg_left hB hθ₀)
    _ = ε := by ring

theorem tendsto_circleMeshInterpolation (η : Profile) :
    Tendsto (fun n : ℕ => circleMeshInterpolation n η) atTop (𝓝 η) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hU⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous η.continuous) (ε/2) (half_pos hε)
  have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ), hInv.eventually (Iio_mem_nhds hδ)]
    with n hn hSmall
  rw [dist_eq_norm]
  refine (circleMeshInterpolation_norm_sub_le hn η (half_pos hε).le
    (fun s t h => (hU (h.trans_lt hSmall)).le)).trans_lt (half_lt_self hε)

theorem circleMeshInterpolation_norm_le {n : ℕ} (hn : 0 < n) (η : Profile) :
    ‖circleMeshInterpolation n η‖ ≤ 3*‖η‖ := by
  have h := circleMeshInterpolation_norm_sub_le hn η (mul_nonneg two_pos.le (norm_nonneg _))
    (fun s t _ => η.dist_le_two_norm s t)
  have h' := norm_add_le (circleMeshInterpolation n η-η) η
  rw [sub_add_cancel] at h'
  linarith

/-- The uniform interpolation operator on continuous paths. -/
def circleMeshInterpolationCLM (n : ℕ) : Profile →L[ℝ] Profile := by
  let T : Profile →ₗ[ℝ] Profile :=
    { toFun := circleMeshInterpolation n
      map_add' := by
        intro f g
        have h : circleMeshIncrement n (f+g) = circleMeshIncrement n f+circleMeshIncrement n g := by
          funext k
          change f (circleMeshPoint n (k+1)) + g (circleMeshPoint n (k+1)) -
            (f (circleMeshPoint n k) + g (circleMeshPoint n k)) = _
          unfold circleMeshIncrement
          simp only [Pi.add_apply]
          ring
        simp only [circleMeshInterpolation,ContinuousMap.add_apply,h,brokenLine_add]
        ext t
        simp only [ContinuousMap.add_apply,ContinuousMap.const_apply]
        ring
      map_smul' := by
        intro c f
        have h : circleMeshIncrement n (c • f) = c • circleMeshIncrement n f := by
          funext k
          change c*f (circleMeshPoint n (k+1)) - c*f (circleMeshPoint n k) = _
          unfold circleMeshIncrement
          simp only [Pi.smul_apply,smul_eq_mul]
          ring
        simp only [circleMeshInterpolation,ContinuousMap.smul_apply,h,brokenLine_smul]
        ext t
        simp only [ContinuousMap.add_apply,ContinuousMap.const_apply,ContinuousMap.smul_apply,smul_eq_mul]
        change c*f 0 + c*brokenLine n (circleMeshIncrement n f) t =
          c*(f 0+brokenLine n (circleMeshIncrement n f) t)
        ring }
  refine T.mkContinuous 3 fun η => ?_
  change ‖circleMeshInterpolation n η‖ ≤ 3*‖η‖
  rcases n with _ | n
  · simp only [circleMeshInterpolation,brokenLine_zero_left,add_zero]
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    change ‖η 0‖ ≤ 3*‖η‖
    linarith [η.norm_coe_le_norm 0,norm_nonneg η]
  · exact circleMeshInterpolation_norm_le (Nat.succ_pos _) η

theorem circleMeshIncrement_hasLaw {sig : ℝ} (hSig : 0 ≤ sig) {n : ℕ} (i : Fin n) :
    HasLaw (fun η => circleMeshIncrement n η i) (gaussianReal 0 (sig/n).toNNReal)
      (wienerLaw 1 sig) := by
  have hMono := circleMeshPoint_mono n (Nat.le_succ i.val)
  have h := hasLaw_sub_eval_wienerMeasure sig.toNNReal hMono
  have hN : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hVar : sig.toNNReal *
      ⟨(circleMeshPoint n (i.val+1) : ℝ) - circleMeshPoint n i.val, sub_nonneg.mpr hMono⟩ =
      (sig/n).toNNReal := by
    apply NNReal.eq
    change (sig.toNNReal : ℝ) *
      ((circleMeshPoint n (i.val+1) : ℝ) - circleMeshPoint n i.val) = ((sig/n).toNNReal : ℝ)
    simp only [Real.coe_toNNReal _ hSig,
      Real.coe_toNNReal _ (div_nonneg hSig hN.le), circleMeshPoint_coe i.isLt, circleMeshPoint_coe i.isLt.le,
      Nat.cast_succ]
    ring
  simpa only [circleMeshIncrement, wienerLaw, mul_one,hVar] using h

set_option maxHeartbeats 850000 in
private theorem circleMeshIncrement_product_character {sig : ℝ} (hSig : 0 ≤ sig)
    {n : ℕ} (F : Fin n → ℝ → ℂ) (hF : ∀ i, Measurable (F i)) (s : Finset (Fin n)) :
    (∫ η, ∏ i ∈ s, F i (circleMeshIncrement n η i) ∂wienerLaw 1 sig) =
      ∏ i ∈ s, ∫ x, F i x ∂gaussianReal 0 (sig/n).toNNReal := by
  classical
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert i s hs ih =>
    let J := (Finset.range (i.val+1)).image (circleMeshPoint n)
    have hj (k : ℕ) (hk : k ≤ i.val) : circleMeshPoint n k ∈ J :=
      Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le hk),rfl⟩
    have hJ (t : unitInterval) (ht : t ∈ J) : t ≤ circleMeshPoint n i.val := by
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ht
      exact circleMeshPoint_mono n (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    let prev (j : s) : J := ⟨circleMeshPoint n j.val.val, hj _ ((hs j.val j.property).le)⟩
    let next (j : s) : J := ⟨circleMeshPoint n (j.val.val+1), hj _ (hs j.val j.property)⟩
    let G (x : J → ℝ) := ∏ j : s, F j.val (x (next j) - x (prev j))
    have hG : Measurable G :=
      Finset.measurable_prod _ (fun j _ => (hF j.val).comp
        ((measurable_pi_apply (next j)).sub (measurable_pi_apply (prev j))))
    have hGComp : G ∘ (ContinuousMap.evalFinset J : Profile → J → ℝ) =
        fun η => ∏ j ∈ s, F j (circleMeshIncrement n η j) := by
      funext η
      unfold G
      simp only [Function.comp_apply,ContinuousMap.evalFinset_apply,prev,next,circleMeshIncrement]
      exact Finset.prod_attach s (fun j => F j (η (circleMeshPoint n (j.val+1))-η (circleMeshPoint n j.val)))
    have h := (indepFun_sub_eval_evalFinset_wienerMeasure sig.toNNReal
      (circleMeshPoint_mono n (Nat.le_succ i.val)) J hJ).comp (hF i) hG
    rw [hGComp] at h
    have hi : i ∉ s := fun hi => (lt_irrefl _) (hs i hi)
    simp_rw [Finset.prod_insert hi]
    have hX : (∫ f, F i (circleMeshIncrement n f i) ∂wienerLaw 1 sig) =
        ∫ x, F i x ∂gaussianReal 0 (sig/n).toNNReal :=
      (circleMeshIncrement_hasLaw hSig i).integral_comp (hF i).aestronglyMeasurable
    rw [← hX, ← ih]
    have hW : (wienerMeasure sig.toNNReal : Measure Profile) = wienerLaw 1 sig := by simp [wienerLaw]
    rw [hW] at h
    have h₁ : Measurable (fun η => F i (circleMeshIncrement n η i)) :=
      (hF i).comp (continuous_circleMeshIncrement n i).measurable
    have h₂ : Measurable (fun η => ∏ j ∈ s, F j (circleMeshIncrement n η j)) :=
      Finset.measurable_prod _ (fun j _ => (hF j).comp (continuous_circleMeshIncrement n j).measurable)
    exact h.integral_fun_mul_eq_mul_integral h₁.aestronglyMeasurable h₂.aestronglyMeasurable

theorem circleMeshIncrement_jointLaw {sig : ℝ} (hSig : 0 ≤ sig) (n : ℕ) :
    (wienerLaw 1 sig).map (fun η (i : Fin n) => circleMeshIncrement n η i) =
      Measure.pi (fun _ : Fin n => gaussianReal 0 (sig/n).toNNReal) := by
  classical
  apply charFunDual_eq_pi_iff.mp
  intro L
  have hm : Measurable (fun η (i : Fin n) => circleMeshIncrement n η i) :=
    Measurable.of_eval (fun i => (continuous_circleMeshIncrement n i).measurable)
  simp only [charFunDual_apply]
  rw [integral_map hm.aemeasurable (by fun_prop)]
  simp_rw [← L.sum_comp_single, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  let F (i : Fin n) (x : ℝ) := Complex.exp
    ((↑((L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => ℝ) i)) x) : ℂ) * Complex.I)
  have hF (i : Fin n) : Measurable (F i) := by unfold F; fun_prop
  exact circleMeshIncrement_product_character hSig F hF Finset.univ

end KPZJT.Geometry
