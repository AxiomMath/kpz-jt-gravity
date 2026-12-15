import KPZJT.Proofs.GeometryCircleMesh
import KPZJT.Proofs.GeometryGaussianIntegration

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace KPZJT.Geometry

private def extensionOfMeshVector {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  if hk : k < n then x ⟨k,hk⟩ else 0

def circleMeshGaussianPath (n : ℕ) (x : Fin n → ℝ) : Profile :=
  brokenLine n (extensionOfMeshVector x)

theorem circleMeshGaussianPath_at_node {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k ≤ n)
    (x : Fin n → ℝ) :
    circleMeshGaussianPath n x (circleMeshPoint n k) =
      ∑ j ∈ Finset.range k, extensionOfMeshVector x j :=
  brokenLine_of_coe_eq_div hn _ (circleMeshPoint_coe hk)

private theorem brokenLine_congr_lt {n : ℕ} {x y : ℕ → ℝ} (h : ∀ k < n, x k = y k) :
    brokenLine n x = brokenLine n y := by
  ext t
  let k := ⌊(n : ℝ)*(t : ℝ)⌋₊
  have hN : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hkn : k ≤ n := by
    simpa only [k, Nat.floor_natCast] using Nat.floor_mono (mul_le_of_le_one_right hN t.2.2)
  simp only [brokenLine_apply]
  change (∑ j ∈ Finset.range k, x j) + ((n : ℝ)*(t : ℝ)-(k : ℝ))*x k =
    (∑ j ∈ Finset.range k, y j) + ((n : ℝ)*(t : ℝ)-(k : ℝ))*y k
  rw [Finset.sum_congr rfl (fun j hj => h j ((Finset.mem_range.mp hj).trans_le hkn))]
  rcases hkn.eq_or_lt with he | hl
  · have hFloor : (k : ℝ) ≤ (n : ℝ)*(t : ℝ) := Nat.floor_le (mul_nonneg hN t.2.1)
    have hx : (n : ℝ) ≤ (n : ℝ)*(t : ℝ) := by simpa only [he] using hFloor
    rw [he, le_antisymm (mul_le_of_le_one_right hN t.2.2) hx, sub_self,zero_mul,zero_mul]
  · rw [h k hl]

/-- The affine bridge is a linear image of the product-Gaussian mesh increments. -/
def circleMeshGaussianBridge (n : ℕ) (x : Fin n → ℝ) : Profile :=
  bridgeChart 0 (circleMeshGaussianPath n x)

private theorem zeroBridgeChart_add (f g : Profile) :
    bridgeChart 0 (f+g) = bridgeChart 0 f + bridgeChart 0 g := by
  ext t
  change f t+g t-(t : ℝ)*(f 1+g 1)+(t : ℝ)*0 =
    f t-(t : ℝ)*f 1+(t : ℝ)*0+(g t-(t : ℝ)*g 1+(t : ℝ)*0)
  ring

private theorem zeroBridgeChart_smul (a : ℝ) (f : Profile) :
    bridgeChart 0 (a • f) = a • bridgeChart 0 f := by
  ext t
  change a*f t-(t : ℝ)*(a*f 1)+(t : ℝ)*0 = a*(f t-(t : ℝ)*f 1+(t : ℝ)*0)
  ring

def circleMeshGaussianBridgeCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] Profile := by
  let L : (Fin n → ℝ) →ₗ[ℝ] Profile :=
    { toFun := circleMeshGaussianBridge n
      map_add' := by
        intro f g
        have h : extensionOfMeshVector (f+g) = extensionOfMeshVector f + extensionOfMeshVector g := by
          funext k
          by_cases hk : k < n <;> simp [extensionOfMeshVector,hk]
        simp only [circleMeshGaussianBridge,circleMeshGaussianPath,h,brokenLine_add,zeroBridgeChart_add]
      map_smul' := by
        intro a f
        have h : extensionOfMeshVector (a • f) = a • extensionOfMeshVector f := by
          funext k
          by_cases hk : k < n <;> simp [extensionOfMeshVector,hk]
        simp only [circleMeshGaussianBridge,circleMeshGaussianPath,h,brokenLine_smul,zeroBridgeChart_smul,
          RingHom.id_apply] }
  exact L.toContinuousLinearMap

theorem circleMeshGaussianBridge_endpoints (n : ℕ) (x : Fin n → ℝ) :
    circleMeshGaussianBridge n x 0 = 0 ∧ circleMeshGaussianBridge n x 1 = 0 := by
  simp [circleMeshGaussianBridge,circleMeshGaussianPath,bridgeChart]

private def unitTimeProfile : Profile := ⟨Subtype.val,continuous_subtype_val⟩

private theorem circleMeshInterpolation_time {n : ℕ} (hn : 0 < n) :
    circleMeshInterpolationCLM n unitTimeProfile = unitTimeProfile := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hConst : ∀ k < n, circleMeshIncrement n unitTimeProfile k = (n : ℝ)⁻¹ := by
    intro k hk
    change (circleMeshPoint n (k+1) : ℝ)-(circleMeshPoint n k : ℝ) = (n : ℝ)⁻¹
    rw [circleMeshPoint_coe hk,circleMeshPoint_coe hk.le,Nat.cast_succ]
    ring
  ext t
  change unitTimeProfile 0 + brokenLine n (circleMeshIncrement n unitTimeProfile) t = (t : ℝ)
  rw [brokenLine_congr_lt hConst]
  change 0 + brokenLine n (fun _ => (n : ℝ)⁻¹) t = (t : ℝ)
  rw [brokenLine_apply, zero_add]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,smul_eq_mul]
  field_simp [hN.ne']
  ring

theorem circleMeshInterpolation_bridgeChart {n : ℕ} (hn : 0 < n) (η : Profile) :
    circleMeshInterpolation n (bridgeChart 0 η) = bridgeChart 0 (circleMeshInterpolation n η) := by
  have h (f : Profile) : bridgeChart 0 f = f-f 1 • unitTimeProfile := by
    ext t
    change f t-(t : ℝ)*f 1+(t : ℝ)*0 = f t-f 1*(t : ℝ)
    ring
  have h₁ := circleMeshInterpolation_at_node hn (le_rfl (a := n)) η
  rw [circleMeshPoint_last hn] at h₁
  rw [h η,h (circleMeshInterpolation n η)]
  change circleMeshInterpolationCLM n (η-η 1 • unitTimeProfile) = _
  rw [map_sub,map_smul,circleMeshInterpolation_time hn,h₁]
  rfl

theorem circleMeshGaussianBridge_jointLaw {sig : ℝ} (hSig : 0 ≤ sig) {n : ℕ} (hn : 0 < n) :
    (bridgeLaw 1 sig 0).map (circleMeshInterpolation n) =
      (Measure.pi fun _ : Fin n => gaussianReal 0 (sig/n).toNNReal).map (circleMeshGaussianBridge n) := by
  let I := fun η (i : Fin n) => circleMeshIncrement n η i
  have hI : Measurable I := Measurable.of_eval (fun i => (continuous_circleMeshIncrement n i).measurable)
  have hMeasB : Measurable (circleMeshGaussianBridge n) := (circleMeshGaussianBridgeCLM n).continuous.measurable
  have hMeasM : Measurable (circleMeshInterpolation n) := (circleMeshInterpolationCLM n).continuous.measurable
  have hB : Measurable (bridgeChart 0) := by
    apply Continuous.measurable
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : Profile × unitInterval => p.1 p.2 - (p.2 : ℝ)*p.1 1 + (p.2 : ℝ)*0)
    fun_prop
  change ((wienerLaw 1 sig).map (bridgeChart 0)).map (circleMeshInterpolation n) = _
  rw [Measure.map_map hMeasM hB, ← circleMeshIncrement_jointLaw hSig n]
  change (wienerLaw 1 sig).map (circleMeshInterpolation n ∘ bridgeChart 0) =
    ((wienerLaw 1 sig).map I).map (circleMeshGaussianBridge n)
  rw [Measure.map_map hMeasB hI]
  apply Measure.map_congr
  have h₀ : ∀ᵐ η ∂wienerLaw 1 sig, η 0 = 0 := by
    simpa only [wienerLaw,mul_one] using ae_eval_zero_wienerMeasure sig.toNNReal
  filter_upwards [h₀] with η hη
  simp only [Function.comp_apply,circleMeshInterpolation_bridgeChart hn,circleMeshGaussianBridge]
  congr 1
  unfold circleMeshInterpolation circleMeshGaussianPath
  rw [hη,show ContinuousMap.const unitInterval (0 : ℝ) = 0 from rfl,zero_add]
  exact brokenLine_congr_lt (fun k hk => by simp [extensionOfMeshVector,I,hk])

theorem circleMeshGaussianPath_increment {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    circleMeshIncrement n (circleMeshGaussianPath n x) i = x i := by
  have hn := Nat.zero_lt_of_lt i.isLt
  unfold circleMeshIncrement
  rw [circleMeshGaussianPath_at_node hn i.isLt, circleMeshGaussianPath_at_node hn i.isLt.le,
    Finset.sum_range_succ,add_sub_cancel_left]
  simp [extensionOfMeshVector,i.isLt]

theorem circleMeshGaussianBridge_increment {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    circleMeshIncrement n (circleMeshGaussianBridge n x) i =
      x i - (circleMeshGaussianPath n x 1)/n := by
  change (circleMeshGaussianPath n x (circleMeshPoint n (i.val+1)) -
    (circleMeshPoint n (i.val+1) : ℝ)*circleMeshGaussianPath n x 1 +
      (circleMeshPoint n (i.val+1) : ℝ)*0) -
    (circleMeshGaussianPath n x (circleMeshPoint n i.val) -
      (circleMeshPoint n i.val : ℝ)*circleMeshGaussianPath n x 1 +
        (circleMeshPoint n i.val : ℝ)*0) = _
  have h := circleMeshGaussianPath_increment x i
  unfold circleMeshIncrement at h
  rw [circleMeshPoint_coe i.isLt,circleMeshPoint_coe i.isLt.le,Nat.cast_succ]
  linear_combination h

theorem circleMeshInterpolation_gaussianBridge {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    circleMeshInterpolation n (circleMeshGaussianBridge n x) = circleMeshGaussianBridge n x := by
  have h : circleMeshInterpolation n (circleMeshGaussianPath n x) = circleMeshGaussianPath n x := by
    unfold circleMeshInterpolation
    have h₀ : circleMeshGaussianPath n x 0 = 0 := brokenLine_apply_zero n _
    rw [h₀,show ContinuousMap.const unitInterval (0 : ℝ) = 0 from rfl,zero_add]
    unfold circleMeshGaussianPath
    apply brokenLine_congr_lt
    intro k hk
    have h' := circleMeshGaussianPath_increment x ⟨k,hk⟩
    unfold circleMeshGaussianPath at h'
    simpa only [extensionOfMeshVector,hk,dite_true] using h'
  unfold circleMeshGaussianBridge
  rw [circleMeshInterpolation_bridgeChart hn,h]

theorem circleMeshGaussianBridge_of_increments {n : ℕ} (hn : 0 < n) (η : Profile)
    (hη₀ : η 0 = 0) (hη₁ : η 1 = 0) :
    circleMeshGaussianBridge n (fun i => circleMeshIncrement n η i) = circleMeshInterpolation n η := by
  have h : circleMeshGaussianPath n (fun i => circleMeshIncrement n η i) = circleMeshInterpolation n η := by
    unfold circleMeshGaussianPath circleMeshInterpolation
    rw [hη₀,show ContinuousMap.const unitInterval (0 : ℝ) = 0 from rfl,zero_add]
    exact brokenLine_congr_lt (fun k hk => by simp [extensionOfMeshVector,hk])
  have hEnd := circleMeshInterpolation_at_node hn (le_rfl (a := n)) η
  rw [circleMeshPoint_last hn,hη₁] at hEnd
  unfold circleMeshGaussianBridge
  rw [h]
  ext t
  change circleMeshInterpolation n η t-(t : ℝ)*circleMeshInterpolation n η 1+(t : ℝ)*0 = _
  simp [hEnd]

theorem circleMeshGaussianBridge_basis_on_cell {n k : ℕ} (hk : k < n) (i : Fin n)
    {t : unitInterval} (hLo : (k : ℝ)/n ≤ (t : ℝ)) (hHi : (t : ℝ) ≤ ((k : ℝ)+1)/n) :
    circleMeshGaussianBridge n (Pi.single i (1 : ℝ)) t =
      (if i.val < k then 1 else 0) +
        ((n : ℝ)*(t : ℝ)-(k : ℝ))*(if i.val = k then 1 else 0) - t.val := by
  let b := extensionOfMeshVector (Pi.single i (1 : ℝ))
  have hBasis (j : ℕ) (hj : j < n) : b j = if i.val = j then 1 else 0 := by
    unfold b extensionOfMeshVector
    by_cases he : i.val = j
    · simp only [hj,dite_true,he,ite_true]
      have : (⟨j,hj⟩ : Fin n) = i := Fin.ext he.symm
      rw [this,Pi.single_eq_same]
    · simp only [hj,dite_true,he,ite_false]
      exact Pi.single_eq_of_ne (fun h => he (congrArg Fin.val h).symm) _
  have hSum (m : ℕ) (hm : m ≤ n) : (∑ j ∈ Finset.range m, b j) = if i.val < m then 1 else 0 := by
    have h0 : ∀ j ∈ Finset.range m, b j = if j = i.val then 1 else 0 := fun j hj => by
      rw [hBasis j ((Finset.mem_range.mp hj).trans_le hm)]
      simp only [eq_comm]
    rw [Finset.sum_congr rfl h0,Finset.sum_ite_eq']
    simp only [Finset.mem_range]
  change brokenLine n b t-(t : ℝ)*brokenLine n b 1+(t : ℝ)*0 = _
  rw [brokenLine_eq_affine_on_subinterval hk _ hLo hHi,brokenLine_apply_one,hSum k hk.le,hSum n le_rfl,
    if_pos i.isLt,hBasis k hk,smul_eq_mul,mul_one,mul_zero,add_zero]

end KPZJT.Geometry
