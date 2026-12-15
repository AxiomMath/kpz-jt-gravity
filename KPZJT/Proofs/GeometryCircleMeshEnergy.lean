import KPZJT.Proofs.GeometryCircleMesh

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology

namespace KPZJT.Geometry

private theorem clampUnit_coe_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (clampUnit t : ℝ) = t :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ht)

private theorem circleMeshInterpolation_hasDerivAt {n k : ℕ} (hk : k < n) (η : Profile)
    {x : ℝ} (hx : x ∈ Ioo ((k : ℝ)/n) (((k : ℝ)+1)/n)) :
    HasDerivAt (fun t => circleMeshInterpolation n η (clampUnit t))
      ((n : ℝ)*circleMeshIncrement n η k) x := by
  let f (t : ℝ) := η 0 + ((∑ j ∈ Finset.range k, circleMeshIncrement n η j) +
    ((n : ℝ)*t-k)*circleMeshIncrement n η k)
  have hF : HasDerivAt f ((n : ℝ)*circleMeshIncrement n η k) x := by
    unfold f
    simpa only [id_eq,mul_one] using
      (((((hasDerivAt_id x).const_mul (n : ℝ)).sub_const (k : ℝ)).mul_const (circleMeshIncrement n η k)
        ).const_add (∑ j ∈ Finset.range k, circleMeshIncrement n η j)).const_add (η 0)
  apply hF.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  have hUV : ((k : ℝ)+1)/n ≤ 1 := by
    apply (div_le_one hN).mpr
    exact_mod_cast hk
  have hct := clampUnit_coe_of_mem ⟨(by positivity : 0 ≤ (k : ℝ)/n).trans ht.1.le, ht.2.le.trans hUV⟩
  unfold circleMeshInterpolation f
  simp only [ContinuousMap.add_apply,ContinuousMap.const_apply]
  rw [brokenLine_eq_affine_on_subinterval hk _ (by rw [hct]; exact ht.1.le)
    (by rw [hct]; exact ht.2.le),hct,smul_eq_mul]

/-- A real lift of the cumulative clock with initial angle θ. -/
def circleMeshLift (η : Profile) (θ t : ℝ) : ℝ :=
  θ + (∫ s in (0 : ℝ)..t, Real.exp (η (clampUnit s))) /
    unitPrimitive (exponentialVelocity η) 1

def circleMeshVelocity (η : Profile) (t : ℝ) : ℝ :=
  Real.exp (η (clampUnit t)) / unitPrimitive (exponentialVelocity η) 1

theorem continuous_circleMeshVelocity (η : Profile) : Continuous (circleMeshVelocity η) := by
  unfold circleMeshVelocity
  exact (Real.continuous_exp.comp (η.continuous.comp continuous_projIcc)).div_const _

theorem circleMeshLift_hasDerivAt (η : Profile) (θ t : ℝ) :
    HasDerivAt (circleMeshLift η θ) (circleMeshVelocity η t) t := by
  have h : Continuous (fun s => Real.exp (η (clampUnit s))) :=
    Real.continuous_exp.comp (η.continuous.comp continuous_projIcc)
  have hD := intervalIntegral.integral_hasDerivAt_right
    (h.intervalIntegrable 0 t) h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  exact (hD.div_const _).const_add θ

theorem circleMeshLift_zero (η : Profile) (θ : ℝ) : circleMeshLift η θ 0 = θ := by
  simp [circleMeshLift]

theorem circleMeshLift_one (η : Profile) (θ : ℝ) : circleMeshLift η θ 1 = θ+1 := by
  unfold circleMeshLift
  have h := exponentialUnitArea_pos η
  change θ + (unitPrimitive (exponentialVelocity η) 1) /
    unitPrimitive (exponentialVelocity η) 1 = _
  rw [div_self h.ne']

private theorem circleMeshEnergy_cell {n k : ℕ} (hk : k < n) (η : Profile)
    (θ : ℝ) {v₁ v₂ v₃ : ℝ → ℝ} (h₁ : ∀ x, HasDerivAt v₁ (v₂ x) x)
    (h₂ : ∀ x, HasDerivAt v₂ (v₃ x) x) (h₃ : Continuous v₃) :
    let f := circleMeshInterpolation n η
    let φ := circleMeshLift f θ
    let p := circleMeshVelocity f
    let a := (k : ℝ)/n
    let b := ((k : ℝ)+1)/n
    p b*v₂ (φ b) - p a*v₂ (φ a) =
      (n : ℝ) * circleMeshIncrement n η k * (v₁ (φ b)-v₁ (φ a)) +
        ∫ t in a..b, v₃ (φ t)*(p t)^2 := by
  intro f φ p a b
  have hp := continuous_circleMeshVelocity f
  have hφ : Continuous φ := continuous_iff_continuousAt.mpr (fun t => (circleMeshLift_hasDerivAt f θ t).continuousAt)
  have hv₂ : Continuous v₂ := continuous_iff_continuousAt.mpr (fun x => (h₂ x).continuousAt)
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hN.le
  let c := (n : ℝ)*circleMeshIncrement n η k
  have hP (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt p (c*p t) t := by
    refine ((circleMeshInterpolation_hasDerivAt hk η ht).exp.div_const _).congr_deriv ?_
    change Real.exp (f (clampUnit t))*c / unitPrimitive (exponentialVelocity f) 1 = c*p t
    unfold p circleMeshVelocity
    ring
  have hFTC₁ : (∫ t in a..b, v₂ (φ t)*p t) = v₁ (φ b)-v₁ (φ a) := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      ((continuous_iff_continuousAt.mpr fun x => (h₁ x).continuousAt).comp hφ).continuousOn
      (fun t _ => (h₁ (φ t)).comp t (circleMeshLift_hasDerivAt f θ t))
      (((hv₂.comp hφ).mul hp).intervalIntegrable _ _)
  have hFTC₂ : (∫ t in a..b, c*(v₂ (φ t)*p t) + v₃ (φ t)*(p t)^2) =
      p b*v₂ (φ b) - p a*v₂ (φ a) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hp.mul (hv₂.comp hφ)).continuousOn
      (fun t ht => ?_) ?_
    · refine ((hP t ht).mul ((h₂ (φ t)).comp t (circleMeshLift_hasDerivAt f θ t))).congr_deriv ?_
      change c*p t*v₂ (φ t) + p t*(v₃ (φ t)*p t) = _
      ring
    · exact ((((hv₂.comp hφ).mul hp).const_mul c).add ((h₃.comp hφ).mul (hp.pow 2))).intervalIntegrable _ _
  have hI₁ : IntervalIntegrable (fun t => c*(v₂ (φ t)*p t)) volume a b :=
    (((hv₂.comp hφ).mul hp).const_mul c).intervalIntegrable _ _
  have hI₂ : IntervalIntegrable (fun t => v₃ (φ t)*(p t)^2) volume a b :=
    ((h₃.comp hφ).mul (hp.pow 2)).intervalIntegrable _ _
  rw [← hFTC₂,intervalIntegral.integral_add hI₁ hI₂,intervalIntegral.integral_const_mul,hFTC₁]

/-- An exact Gaussian energy pairing for the logarithmic mesh interpolation.
The clock is obtained by integrating the exponential of the affine logarithm on every cell. -/
theorem circleMeshEnergy_pairing {n : ℕ} (hn : 0 < n) (η : Profile) (hη : η 0 = η 1)
    (θ : ℝ) {v₁ v₂ v₃ : ℝ → ℝ} (h₁ : ∀ x, HasDerivAt v₁ (v₂ x) x)
    (h₂ : ∀ x, HasDerivAt v₂ (v₃ x) x) (h₃ : Continuous v₃)
    (hPer : Function.Periodic v₂ 1) :
    let f := circleMeshInterpolation n η
    let φ := circleMeshLift f θ
    let p := circleMeshVelocity f
    (∑ k ∈ Finset.range n, (n : ℝ)*circleMeshIncrement n η k *
      (v₁ (φ (((k : ℝ)+1)/n))-v₁ (φ ((k : ℝ)/n)))) =
      -(∫ t in (0 : ℝ)..1, v₃ (φ t)*(p t)^2) := by
  intro f φ p
  let A (k : ℕ) : ℝ := (k : ℝ)/n
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h₀ : A 0 = 0 := by simp [A]
  have hLast : A n = 1 := div_self hN.ne'
  have hφ : Continuous φ := continuous_iff_continuousAt.mpr (fun t => (circleMeshLift_hasDerivAt f θ t).continuousAt)
  have hC : Continuous (fun t => v₃ (φ t)*(p t)^2) :=
    (h₃.comp hφ).mul ((continuous_circleMeshVelocity f).pow 2)
  have hCells' :
      (∑ k ∈ Finset.range n, (p (A (k+1))*v₂ (φ (A (k+1))) - p (A k)*v₂ (φ (A k)))) =
        (∑ k ∈ Finset.range n, (n : ℝ)*circleMeshIncrement n η k *
          (v₁ (φ (A (k+1)))-v₁ (φ (A k)))) +
        ∫ t in A 0..A n, v₃ (φ t)*(p t)^2 := by
    rw [← intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hC.intervalIntegrable (A k) (A (k+1))),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k hk => by
      simpa only [A,Nat.cast_add,Nat.cast_one] using circleMeshEnergy_cell (Finset.mem_range.mp hk) η θ h₁ h₂ h₃)
  rw [Finset.sum_range_sub (fun k => p (A k)*v₂ (φ (A k))),h₀,hLast] at hCells'
  have hp01 : p 0 = p 1 := by
    have hf₀ := circleMeshInterpolation_at_node hn (Nat.zero_le n) η
    have hf₁ := circleMeshInterpolation_at_node hn (le_rfl (a := n)) η
    rw [circleMeshPoint_zero] at hf₀
    rw [circleMeshPoint_last hn] at hf₁
    have hc0 : clampUnit 0 = 0 := by apply Subtype.ext; exact clampUnit_coe_of_mem ⟨le_rfl,zero_le_one⟩
    have hc1 : clampUnit 1 = 1 := by apply Subtype.ext; exact clampUnit_coe_of_mem ⟨zero_le_one,le_rfl⟩
    unfold p circleMeshVelocity f
    rw [hc0,hc1,hf₀,hf₁,hη]
  have hφ₀ : φ 0 = θ := circleMeshLift_zero f θ
  have hφ₁ : φ 1 = θ+1 := circleMeshLift_one f θ
  rw [hp01,hφ₀,hφ₁,hPer,sub_self] at hCells'
  simpa only [A,Nat.cast_add,Nat.cast_one] using (eq_neg_of_add_eq_zero_left hCells'.symm)

end KPZJT.Geometry
