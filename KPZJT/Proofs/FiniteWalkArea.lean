import KPZJT.Proofs.FiniteWalkBounds
import KPZJT.Proofs.Brownian
import Mathlib.MeasureTheory.Constructions.UnitInterval

open Set MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace KPZJT

private noncomputable def walkCell (N : ℕ) (i : Fin N) : Set unitInterval :=
  Ico (walkGridPoint N i.val) (walkGridPoint N (i.val+1))

private theorem walkCell_floor {N : ℕ} (hN : 0 < N) (i : Fin N) {t : unitInterval} :
    t ∈ walkCell N i ↔ ⌊(N:ℝ)*(t:ℝ)⌋₊ = i.val := by
  change ((walkGridPoint N i.val:ℝ) ≤ (t:ℝ) ∧ (t:ℝ) < (walkGridPoint N (i.val+1):ℝ)) ↔ _
  rw [walkGridPoint_val hN i.isLt.le, walkGridPoint_val hN (Nat.succ_le_of_lt i.isLt)]
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  rw [div_le_iff₀ hN',lt_div_iff₀ hN', mul_comm (t:ℝ)]
  simpa only [Nat.cast_succ] using
    (Nat.floor_eq_iff (mul_nonneg hN'.le t.2.1) (n := i.val)).symm

private theorem walkCell_disjoint {N : ℕ} (hN : 0 < N) : Pairwise (fun i j => Disjoint (walkCell N i) (walkCell N j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro t hi hj
  exact hij (Fin.ext (((walkCell_floor hN i).mp hi).symm.trans ((walkCell_floor hN j).mp hj)))

private theorem walkCell_union {N : ℕ} (hN : 0 < N) : ⋃ i : Fin N, walkCell N i = Iio 1 := by
  ext t
  constructor
  · intro ht
    obtain ⟨i,hi⟩ := mem_iUnion.mp ht
    have hh : t < walkGridPoint N (i.val+1) := hi.2
    exact hh.trans_le (show walkGridPoint N (i.val+1) ≤ (1:unitInterval) from (walkGridPoint N (i.val+1)).2.2)
  · intro ht
    have ht' : (t:ℝ) < 1 := ht
    have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
    let k := ⌊(N:ℝ)*(t:ℝ)⌋₊
    have hk : k < N := by
      rw [Nat.floor_lt (mul_nonneg hN'.le t.2.1)]
      exact mul_lt_of_lt_one_right hN' ht'
    exact mem_iUnion.mpr ⟨⟨k,hk⟩,(walkCell_floor hN _).mpr rfl⟩

private theorem walkCell_volume {N : ℕ} (hN : 0 < N) (i : Fin N) :
    (volume : Measure unitInterval).real (walkCell N i) = (N:ℝ)⁻¹ := by
  rw [Measure.real,walkCell,unitInterval.volume_Ico,walkGridPoint_val hN i.isLt.le,
    walkGridPoint_val hN (Nat.succ_le_of_lt i.isLt),← sub_div,Nat.cast_succ,add_sub_cancel_left,
    ENNReal.toReal_ofReal (by positivity),one_div]

private theorem walkCell_exp_gap_bounds {L : ℝ} {N : ℕ} (hN : 0 < N)
    (x : Configuration N × Configuration N) (i : Fin N) (t : unitInterval) (ht : t ∈ walkCell N i) :
    Real.exp (-epsilonN L N) * Real.exp (-gap (walkLayers L x) (walkGridPoint N i.val)) ≤
        Real.exp (-gap (walkLayers L x) t) ∧
    Real.exp (-gap (walkLayers L x) t) ≤
        Real.exp (epsilonN L N) * Real.exp (-gap (walkLayers L x) (walkGridPoint N i.val)) := by
  have hf := (walkCell_floor hN i).mp ht
  have he (τ : Configuration N) :
      |interpolatedHeight L τ t - interpolatedHeight L τ (walkGridPoint N i.val)| ≤ epsilonN L N/2 := by
    rw [interpolatedHeight_at_grid hN i.isLt.le,← hf]
    exact abs_interpolatedHeight_sub_floor τ t
  have hgap₁ := abs_le.mp (he x.1)
  have hgap₂ := abs_le.mp (he x.2)
  simp only [walkLayers,gap,ContinuousMap.sub_apply]
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp,Real.exp_le_exp]
  exact ⟨by linarith [hgap₁.2,hgap₂.1], by linarith [hgap₁.1,hgap₂.2]⟩

noncomputable def leftWalkArea (L : ℝ) {N : ℕ} (x : Configuration N × Configuration N) : ℝ :=
  (L/N) * ∑ i : Fin N, Real.exp (-gap (walkLayers L x) (walkGridPoint N i.val))

theorem walkArea_eq_leftWalkArea_add {L : ℝ} {N : ℕ} (hN : 0 < N) (x : Configuration N × Configuration N) :
    walkArea L x = leftWalkArea L x + (L/N) * Real.exp (-pathEnd (gap (walkLayers L x))) := by
  have he : (1:unitInterval) = walkGridPoint N N := by
    apply Subtype.ext
    rw [walkGridPoint_val hN le_rfl,div_self (Nat.cast_ne_zero.mpr hN.ne')]
    rfl
  rw [walkArea,leftWalkArea,Fin.sum_univ_castSucc,mul_add,pathEnd,he]
  rfl

theorem pathArea_walkLayers_bounds {L : ℝ} {N : ℕ} (hL : 0 < L) (hN : 0 < N)
    (x : Configuration N × Configuration N) :
    Real.exp (-epsilonN L N) * leftWalkArea L x ≤ pathArea L (-gap (walkLayers L x)) ∧
    pathArea L (-gap (walkLayers L x)) ≤ Real.exp (epsilonN L N) * leftWalkArea L x := by
  let g := gap (walkLayers L x)
  let f (t : unitInterval) := Real.exp (-g t)
  have hf : Integrable f := (Real.continuous_exp.comp (ContinuousMap.continuous g).neg).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hu : ⋃ i : Fin N, walkCell N i =ᵐ[(volume : Measure unitInterval)] univ := by
    rw [walkCell_union hN]
    filter_upwards [(volume : Measure unitInterval).ae_ne (1:unitInterval)] with t ht
    have hle : t ≤ (1:unitInterval) := t.2.2
    simp only [mem_Iio,mem_univ,iff_true]
    exact lt_of_le_of_ne hle ht
  have hsum : ∫ t, f t = ∑ i : Fin N, ∫ t in walkCell N i, f t := by
    rw [← setIntegral_univ,← setIntegral_congr_set hu]
    exact integral_iUnion_fintype (fun _ => measurableSet_Ico) (walkCell_disjoint hN) (fun _ => hf.integrableOn)
  have hb (i : Fin N) :
      Real.exp (-epsilonN L N) * f (walkGridPoint N i.val) * (N:ℝ)⁻¹ ≤ ∫ t in walkCell N i, f t ∧
      ∫ t in walkCell N i, f t ≤ Real.exp (epsilonN L N) * f (walkGridPoint N i.val) * (N:ℝ)⁻¹ := by
    constructor
    · rw [mul_comm _ ((N:ℝ)⁻¹),← walkCell_volume hN i,← smul_eq_mul,← setIntegral_const]
      exact setIntegral_mono_on (integrable_const _).integrableOn hf.integrableOn measurableSet_Ico
        (fun t ht => (walkCell_exp_gap_bounds hN x i t ht).1)
    · rw [mul_comm _ ((N:ℝ)⁻¹),← walkCell_volume hN i,← smul_eq_mul,← setIntegral_const]
      exact setIntegral_mono_on hf.integrableOn (integrable_const _).integrableOn measurableSet_Ico
        (fun t ht => (walkCell_exp_gap_bounds hN x i t ht).2)
  change _ ≤ L * (∫ t, f t) ∧ L * (∫ t, f t) ≤ _
  rw [hsum,leftWalkArea]
  have hmul (a : ℝ) : Real.exp a * (L/N * ∑ i : Fin N, f (walkGridPoint N i.val)) =
      L * ∑ i : Fin N, Real.exp a * f (walkGridPoint N i.val) * (N:ℝ)⁻¹ := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  change Real.exp (-epsilonN L N) * (L/N * ∑ i : Fin N, f (walkGridPoint N i.val)) ≤ _ ∧
    _ ≤ Real.exp (epsilonN L N) * (L/N * ∑ i : Fin N, f (walkGridPoint N i.val))
  rw [hmul,hmul]
  exact ⟨mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hb i).1) hL.le,
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hb i).2) hL.le⟩

theorem pathArea_exp_norm_lower {L : ℝ} (hL : 0 < L) (f : Profile) :
    L * Real.exp (-‖f‖) ≤ pathArea L f := by
  have hi : Integrable (fun t : unitInterval => Real.exp (f t)) :=
    (Real.continuous_exp.comp f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hb (t : unitInterval) : Real.exp (-‖f‖) ≤ Real.exp (f t) :=
    Real.exp_le_exp.mpr (abs_le.mp (f.norm_coe_le_norm t)).1
  have h := integral_mono (integrable_const (Real.exp (-‖f‖))) hi hb
  simp only [integral_const,probReal_univ,one_smul] at h
  exact mul_le_mul_of_nonneg_left h hL.le

theorem walkArea_log_sub_pathArea_log_le {L : ℝ} {N : ℕ} (hL : 0 < L) (hN : 0 < N)
    (x : Configuration N × Configuration N) :
    |Real.log (walkArea L x) - Real.log (pathArea L (-gap (walkLayers L x)))| ≤
      epsilonN L N + Real.exp (2 * ‖gap (walkLayers L x)‖)/(N:ℝ) := by
  let b := walkLayers L x
  let A := pathArea L (-gap b)
  let a := leftWalkArea L x
  let T := (L/N) * Real.exp (-pathEnd (gap b))
  let ε := epsilonN L N
  let R := ‖gap b‖
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hA : 0 < A := area_pos hL _
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hε : 0 ≤ ε := by dsimp [ε,epsilonN]; positivity
  have hR : |pathEnd (gap b)| ≤ R := (gap b).norm_coe_le_norm 1
  have ha₀ : A * Real.exp (-ε) ≤ a := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm]
    exact (pathArea_walkLayers_bounds hL hN x).2
  have ha₁ : a ≤ A * Real.exp ε := by
    rw [← neg_neg ε,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),mul_comm]
    exact (pathArea_walkLayers_bounds hL hN x).1
  have hA' : L * Real.exp (-R) ≤ A := by
    simpa only [A,R,norm_neg] using pathArea_exp_norm_lower hL (-gap b)
  have hT' : T ≤ A * (Real.exp (2*R)/(N:ℝ)) := by
    calc
      T ≤ (L/N)*Real.exp R := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hR).1])) (by positivity)
      _ = (L/N)*(Real.exp (-R)*Real.exp (2*R)) := by
        rw [← Real.exp_add, show -R+2*R = R by ring]
      _ = L * Real.exp (-R) * (Real.exp (2*R)/(N:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hA' (by positivity)
  let c := Real.exp (2*R)/(N:ℝ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hR₀ : A * Real.exp (-ε) ≤ walkArea L x := by
    rw [walkArea_eq_leftWalkArea_add hN]
    exact ha₀.trans (le_add_of_nonneg_right hT)
  have hR₁ : walkArea L x ≤ A * Real.exp (ε+c) := by
    rw [walkArea_eq_leftWalkArea_add hN]
    calc
      _ ≤ A*Real.exp ε + A*c := add_le_add ha₁ hT'
      _ = A*(Real.exp ε + c) := by ring
      _ ≤ _ := by
        rw [Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ hA.le
        have h₁ : 1 ≤ Real.exp ε := Real.one_le_exp hε
        have h₂ : 1+c ≤ Real.exp c := by linarith [Real.add_one_le_exp c]
        calc
          _ ≤ Real.exp ε + Real.exp ε*c := add_le_add_right (le_mul_of_one_le_left hc h₁) _
          _ = Real.exp ε*(1+c) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le
  have hlo := Real.log_le_log (mul_pos hA (Real.exp_pos _)) hR₀
  have hhi := Real.log_le_log (walkArea_pos hL hN x) hR₁
  rw [Real.log_mul hA.ne' (Real.exp_ne_zero _),Real.log_exp] at hlo hhi
  change |Real.log (walkArea L x)-Real.log A| ≤ ε+c
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end KPZJT
