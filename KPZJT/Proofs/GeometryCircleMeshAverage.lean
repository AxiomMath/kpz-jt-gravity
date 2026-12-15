import KPZJT.Proofs.GeometryCircleMesh

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace KPZJT.Geometry

def circleMeshWeight (left : Bool) (n k : ℕ) (t : ℝ) : ℝ :=
  if left then 1-((n : ℝ)*t-k) else (n : ℝ)*t-k

def circleMeshSample (left : Bool) (n k : ℕ) : unitInterval :=
  circleMeshPoint n (if left then k else k+1)

private theorem circleMeshWeight_bounds {n k : ℕ} (hn : 0 < n) (left : Bool) {t : ℝ}
    (ht : t ∈ Icc ((k : ℝ)/n) (((k : ℝ)+1)/n)) :
    0 ≤ circleMeshWeight left n k t ∧ circleMeshWeight left n k t ≤ 1 := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlo : (k : ℝ) ≤ (n : ℝ)*t := by linarith [(div_le_iff₀ hN).mp ht.1]
  have hhi : (n : ℝ)*t ≤ (k : ℝ)+1 := by linarith [(le_div_iff₀ hN).mp ht.2]
  unfold circleMeshWeight
  split <;> constructor <;> linarith

private theorem intervalIntegral_circleMeshWeight {n k : ℕ} (hn : 0 < n) (left : Bool) :
    (∫ t in ((k : ℝ)/n)..(((k : ℝ)+1)/n), circleMeshWeight left n k t) =
      1/(2*(n : ℝ)) := by
  have hN : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  let f (t : ℝ) := ((n : ℝ)*t-k)^2/(2*n)
  have hf (t : ℝ) : HasDerivAt f ((n : ℝ)*t-k) t := by
    unfold f
    refine (((((hasDerivAt_id t).const_mul (n : ℝ)).sub_const (k : ℝ)).pow 2).div_const
      (2*(n : ℝ))).congr_deriv ?_
    simp only [id_eq,Nat.reduceSub,pow_one,mul_one,Nat.cast_ofNat]
    field_simp [hN]
  have hFTC : (∫ t in ((k : ℝ)/n)..(((k : ℝ)+1)/n), (n : ℝ)*t-k) = 1/(2*(n : ℝ)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t)
      ((show Continuous (fun t : ℝ => (n : ℝ)*t-k) by fun_prop).intervalIntegrable _ _)]
    unfold f
    field_simp [hN]
    ring
  cases left
  · exact hFTC
  · unfold circleMeshWeight
    simp only [Bool.true_eq, if_true]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((show Continuous (fun t : ℝ => (n : ℝ)*t-k) by fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_const, hFTC]
    simp only [smul_eq_mul,mul_one]
    ring

/-- Weighted cell integrals with either linear endpoint weight. -/
def circleMeshAverage (left : Bool) (n : ℕ) (f g : Profile) : ℝ :=
  ∑ k ∈ Finset.range n, ∫ t in ((k : ℝ)/n)..(((k : ℝ)+1)/n),
    circleMeshWeight left n k t * f (clampUnit t) * g (circleMeshSample left n k)

private theorem circleMeshSample_dist {n k : ℕ} (hk : k < n) (left : Bool) {t : ℝ}
    (ht : t ∈ Icc ((k : ℝ)/n) (((k : ℝ)+1)/n)) :
    dist (clampUnit t) (circleMeshSample left n k) ≤ (n : ℝ)⁻¹ := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  have hT : t ∈ Icc (0 : ℝ) 1 := ⟨(by positivity : 0 ≤ (k : ℝ)/n).trans ht.1,
    ht.2.trans ((div_le_one hN).mpr (by exact_mod_cast hk))⟩
  have hct : (clampUnit t : ℝ) = t :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hT)
  change |(clampUnit t : ℝ)-(circleMeshSample left n k : ℝ)| ≤ _
  rw [hct]
  cases left
  · unfold circleMeshSample
    simp only [Bool.false_eq_true, if_false]
    rw [circleMeshPoint_coe hk,Nat.cast_succ,abs_of_nonpos (sub_nonpos.mpr ht.2),← one_div]
    linarith [ht.1, add_div (k : ℝ) 1 n]
  · unfold circleMeshSample
    simp only [Bool.true_eq, if_true]
    rw [circleMeshPoint_coe hk.le,abs_of_nonneg (sub_nonneg.mpr ht.1),← one_div]
    linarith [ht.2, add_div (k : ℝ) 1 n]

set_option maxHeartbeats 1300000 in
/-- In the uniform-mesh limit each linear endpoint weight contributes half of the integral. -/
theorem tendsto_circleMeshAverage (left : Bool) {f g : ℕ → Profile} {F G : Profile}
    (hf : Tendsto f atTop (𝓝 F)) (hg : Tendsto g atTop (𝓝 G)) :
    Tendsto (fun n => circleMeshAverage left n (f n) (g n)) atTop
      (𝓝 ((1/2 : ℝ)*(∫ t in (0 : ℝ)..1, F (clampUnit t)*G (clampUnit t)))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let B := 1+‖F‖+‖G‖
  let e := min 1 (ε/(8*B))
  have hB : 0 < B := by unfold B; positivity
  have he : 0 < e := by unfold e; positivity
  have he₁ : e ≤ 1 := min_le_left _ _
  have hSmall : (3*B+1)*e < ε := by
    have hBe : 1 ≤ B := by unfold B; linarith [norm_nonneg F,norm_nonneg G]
    have hBE : B*e ≤ ε/8 := by
      have h := mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) (ε/(8*B))) hB.le
      change B*e ≤ _ at h
      calc
        _ ≤ _ := h
        _ = _ := by field_simp [hB.ne']
    have heB := mul_le_mul_of_nonneg_right hBe he.le
    nlinarith
  have hUF := CompactSpace.uniformContinuous_of_continuous F.continuous
  have hUP := CompactSpace.uniformContinuous_of_continuous (F*G).continuous
  obtain ⟨δF,hδF,hUF⟩ := Metric.uniformContinuous_iff.mp hUF e he
  obtain ⟨δP,hδP,hUP⟩ := Metric.uniformContinuous_iff.mp hUP e he
  have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ), (Metric.tendsto_nhds.mp hf) e he,
    (Metric.tendsto_nhds.mp hg) e he,hInv.eventually (Iio_mem_nhds hδF),
    hInv.eventually (Iio_mem_nhds hδP)] with n hn hFn hGn hNF hNP
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let a (k : ℕ) : ℝ := (k : ℝ)/n
  let w := circleMeshWeight left n
  let x := circleMeshSample left n
  have hA (k : ℕ) : a k ≤ a (k+1) := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hN.le
  have hA' (k : ℕ) : a (k+1) = ((k : ℝ)+1)/n := by simp [a]
  have hI (k : ℕ) : IntervalIntegrable (fun t => F (clampUnit t)*G (clampUnit t)) volume (a k) (a (k+1)) :=
    ((F*G).continuous.comp continuous_projIcc).intervalIntegrable _ _
  have hCell (k : ℕ) (hk : k < n) :
      ‖(∫ t in a k..a (k+1), w k t*f n (clampUnit t)*g n (x k)) -
          (1/2 : ℝ)*(∫ t in a k..a (k+1), F (clampUnit t)*G (clampUnit t))‖ ≤
        ((3*B+1)*e)*((a (k+1))-(a k)) := by
    let C := F (x k)*G (x k)
    have hC₁ : (∫ t in a k..a (k+1), w k t*C) = C*(1/(2*(n : ℝ))) := by
      rw [intervalIntegral.integral_mul_const,hA']
      change (∫ t in ((k : ℝ)/n)..(((k : ℝ)+1)/n), circleMeshWeight left n k t)*C = _
      rw [intervalIntegral_circleMeshWeight hn left]
      ring
    have hC₂ : (1/2 : ℝ)*(∫ _ in a k..a (k+1), C) = C*(1/(2*(n : ℝ))) := by
      rw [intervalIntegral.integral_const,hA']
      simp only [smul_eq_mul]
      ring
    have hW : Continuous (w k) := by unfold w circleMeshWeight; split <;> fun_prop
    have hFi : Continuous (fun t => f n (clampUnit t)) := (f n).continuous.comp continuous_projIcc
    have h₁ : IntervalIntegrable (fun t => w k t*f n (clampUnit t)*g n (x k)) volume (a k) (a (k+1)) :=
      ((hW.mul hFi).mul_const _).intervalIntegrable _ _
    have h₂ : IntervalIntegrable (fun t => w k t*C) volume (a k) (a (k+1)) := (hW.mul_const C).intervalIntegrable _ _
    have hu (t : ℝ) (ht : t ∈ Ioc (a k) (a (k+1))) :
        ‖f n (clampUnit t)*g n (x k)-C‖ ≤ 3*B*e := by
      have hh : t ∈ Icc ((k : ℝ)/n) (((k : ℝ)+1)/n) := by
        rw [← hA']
        exact ⟨ht.1.le,ht.2⟩
      have hDist := circleMeshSample_dist hk left hh
      have hb : ‖g n (x k)‖ ≤ B := by
        have hNorm := (g n-G).norm_coe_le_norm (x k)
        change ‖g n (x k)-G (x k)‖ ≤ _ at hNorm
        have hSmall' : ‖g n (x k)-G (x k)‖ ≤ e := hNorm.trans (by simpa [dist_eq_norm] using hGn.le)
        have hCut := norm_add_le (g n (x k)-G (x k)) (G (x k))
        rw [sub_add_cancel] at hCut
        linarith [G.norm_coe_le_norm (x k),norm_nonneg F]
      have hf' : ‖f n (clampUnit t)-F (x k)‖ ≤ 2*e := by
        have hNorm := (f n-F).norm_coe_le_norm (clampUnit t)
        change ‖f n (clampUnit t)-F (clampUnit t)‖ ≤ _ at hNorm
        have hSmall' : ‖f n (clampUnit t)-F (clampUnit t)‖ ≤ e := hNorm.trans (by simpa [dist_eq_norm] using hFn.le)
        have hosc := (hUF (hDist.trans_lt hNF)).le
        rw [dist_eq_norm] at hosc
        rw [show f n (clampUnit t)-F (x k) = (f n (clampUnit t)-F (clampUnit t))+
          (F (clampUnit t)-F (x k)) by ring]
        exact (norm_add_le _ _).trans (by linarith)
      have hg' : ‖g n (x k)-G (x k)‖ ≤ e :=
        ((g n-G).norm_coe_le_norm (x k)).trans (by simpa [dist_eq_norm] using hGn.le)
      unfold C
      rw [show f n (clampUnit t)*g n (x k)-F (x k)*G (x k) =
        (f n (clampUnit t)-F (x k))*g n (x k) + F (x k)*(g n (x k)-G (x k)) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul]
      have hFb : ‖F (x k)‖ ≤ B := (F.norm_coe_le_norm _).trans (by unfold B; linarith [norm_nonneg G])
      linarith [mul_le_mul hf' hb (norm_nonneg _) (by positivity : 0 ≤ 2*e),
        mul_le_mul hFb hg' (norm_nonneg _) hB.le]
    have hErr₁ : ‖(∫ t in a k..a (k+1), w k t*f n (clampUnit t)*g n (x k)) -
        (∫ t in a k..a (k+1), w k t*C)‖ ≤ 3*B*e*(a (k+1)-a k) := by
      rw [← intervalIntegral.integral_sub h₁ h₂]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 3*B*e)
        (a := a k) (b := a (k+1)) (f := fun t => w k t*f n (clampUnit t)*g n (x k)-w k t*C)
        (fun t ht => by
          rw [uIoc_of_le (hA k)] at ht
          have hh : t ∈ Icc ((k : ℝ)/n) (((k : ℝ)+1)/n) := by
            rw [← hA']
            exact ⟨ht.1.le,ht.2⟩
          obtain ⟨hw0,hw1⟩ := circleMeshWeight_bounds hn left hh
          rw [mul_assoc,← mul_sub,norm_mul,Real.norm_of_nonneg hw0]
          exact (mul_le_of_le_one_left (norm_nonneg _) hw1).trans (hu t ht))
      simpa only [abs_of_nonneg (sub_nonneg.mpr (hA k))] using h
    have hErr₂ : ‖(∫ t in a k..a (k+1), F (clampUnit t)*G (clampUnit t)) -
        (∫ _ in a k..a (k+1), C)‖ ≤ e*(a (k+1)-a k) := by
      rw [← intervalIntegral.integral_sub (hI k) intervalIntegrable_const]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := e)
        (a := a k) (b := a (k+1)) (f := fun t => F (clampUnit t)*G (clampUnit t)-C) (fun t ht => by
          rw [uIoc_of_le (hA k)] at ht
          have hh : t ∈ Icc ((k : ℝ)/n) (((k : ℝ)+1)/n) := by
            rw [← hA']
            exact ⟨ht.1.le,ht.2⟩
          exact (by simpa only [dist_eq_norm,ContinuousMap.mul_apply,C] using
            (hUP ((circleMeshSample_dist hk left hh).trans_lt hNP)).le))
      simpa only [abs_of_nonneg (sub_nonneg.mpr (hA k))] using h
    rw [show (∫ t in a k..a (k+1), w k t*f n (clampUnit t)*g n (x k)) -
        (1/2 : ℝ)*(∫ t in a k..a (k+1), F (clampUnit t)*G (clampUnit t)) =
        ((∫ t in a k..a (k+1), w k t*f n (clampUnit t)*g n (x k)) -
          (∫ t in a k..a (k+1), w k t*C)) -
        (1/2 : ℝ)*((∫ t in a k..a (k+1), F (clampUnit t)*G (clampUnit t)) -
          (∫ _ in a k..a (k+1), C)) by rw [hC₁, ← hC₂]; ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
    have hI₀ : 0 ≤ e*(a (k+1)-a k) := mul_nonneg he.le (sub_nonneg.mpr (hA k))
    nlinarith [mul_le_mul_of_nonneg_left hErr₂ (by norm_num : (0 : ℝ) ≤ 1/2)]
  rw [dist_eq_norm]
  unfold circleMeshAverage
  have hSum : (∫ t in (0 : ℝ)..1, F (clampUnit t)*G (clampUnit t)) =
      ∑ k ∈ Finset.range n, ∫ t in a k..a (k+1), F (clampUnit t)*G (clampUnit t) := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hI k)]
    simp [a, hN.ne']
  rw [hSum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine ((norm_sum_le _ _).trans ?_).trans_lt hSmall
  have hTotal : (∑ k ∈ Finset.range n, ((3*B+1)*e)*(a (k+1)-a k)) = ((3*B+1)*e) := by
    rw [← Finset.mul_sum,Finset.sum_range_sub]
    simp [a,hN.ne']
  rw [← hTotal]
  exact Finset.sum_le_sum fun k hk => by
    simpa only [a,w,x,Nat.cast_add,Nat.cast_one] using hCell k (Finset.mem_range.mp hk)

end KPZJT.Geometry
