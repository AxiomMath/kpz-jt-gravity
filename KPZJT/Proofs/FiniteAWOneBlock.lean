import KPZJT.Proofs.FiniteAWCircleValue
import KPZJT.Proofs.FiniteAWMomentBasis
import KPZJT.Proofs.FiniteUSW

open Set MeasureTheory
open scoped Topology BigOperators Interval

namespace KPZJT

private theorem aw_fin1_prod (f : Fin (0+1) → ℂ) : (∏ i, f i) = f 0 :=
  Fin.prod_univ_one f

theorem awMomentTiltProduct_block_eq_usw {N d : ℕ} (p : FinitePartition N d)
    {q : ℝ} (hq : 0 < q) {R : BoundaryRoots} (hR : physicalRoots q R) (hA : R.A ≠ 0)
    (hres : (R.A : ℂ)*R.B*R.C*R.D ∉ qCollision q) (t : Fin d → ℂ) :
    awMomentTiltProduct q R (blockTiltWord (blockSize p.k) t) (awMomentBoundary q R) 0 =
      (1 - (q : ℂ))^N * uswMatrixElement N q R (blockSize p.k) t := by
  rw [awMomentTiltProduct_eq_wordWeight hR.2.1.ne R _ (blockTiltWord_length p t),
    uswMatrixElement_eq_dehp_word_sum p hR hres t _ (awMomentWordWeight_nil q R)
      (awMomentWordWeight_bulk hq hR hA) (awMomentWordWeight_left hq hR hA hres)
      (awMomentWordWeight_right hR hA)]
  apply congrArg (fun z : ℂ => (1 - (q : ℂ))^N * z)
  apply Finset.sum_congr rfl
  intro τ _
  rw [occupationWordFactor_blockTiltWord, mul_comm]

theorem awIntegrand_oneBlock_eq_moment (q : ℝ) (R : BoundaryRoots) (N : ℕ)
    (t z : Fin 1 → ℂ) (ht : t 0 ≠ 0) :
    awIntegrand (d := 0) q R (fun _ => N) t z =
      awMomentNormalization q ((R.A : ℂ)*t 0) ((R.B : ℂ)*t 0) ((R.C : ℂ)/t 0) ((R.D : ℂ)/t 0) *
        awMomentWeight (qPochhammer q) ![(R.A : ℂ)*t 0,(R.B : ℂ)*t 0,(R.C : ℂ)/t 0,(R.D : ℂ)/t 0]
          (fun x => awEigenvalue (t 0) x ^ N) (z 0) := by
  let a := (R.A : ℂ)*t 0
  let b := (R.B : ℂ)*t 0
  let c := (R.C : ℂ)/t 0
  let d := (R.D : ℂ)/t 0
  have hAC : a*c = (R.A : ℂ)*R.C := by dsimp [a,c]; field_simp
  have hAD : a*d = (R.A : ℂ)*R.D := by dsimp [a,d]; field_simp
  have hBC : b*c = (R.B : ℂ)*R.C := by dsimp [b,c]; field_simp
  have hBD : b*d = (R.B : ℂ)*R.D := by dsimp [b,d]; field_simp
  have hABCD : a*b*c*d = (R.A : ℂ)*R.B*R.C*R.D := by dsimp [a,b,c,d]; field_simp
  have hl : (Fin.last 0 : Fin 1) = 0 := rfl
  change _ = awMomentNormalization q a b c d * awMomentWeight (qPochhammer q) ![a,b,c,d]
    (fun x => awEigenvalue (t 0) x^N) (z 0)
  simp only [awIntegrand, awMomentNormalization, awMomentWeight, awRho, awPsi, hl, hAC, hAD,
    hBC, hBD, hABCD, Finset.univ_eq_empty, Finset.prod_empty, mul_one, aw_fin1_prod,
    Fin.prod_univ_four]
  have h₀ : (![a,b,c,d] : Fin 4 → ℂ) 0 = a := rfl
  have h₁ : (![a,b,c,d] : Fin 4 → ℂ) 1 = b := rfl
  have h₂ : (![a,b,c,d] : Fin 4 → ℂ) 2 = c := rfl
  have h₃ : (![a,b,c,d] : Fin 4 → ℂ) 3 = d := rfl
  rw [h₀,h₁,h₂,h₃]
  simp only [a,b,c,d, div_eq_mul_inv, mul_inv_rev]
  ring

set_option maxHeartbeats 400000 in
private theorem awIntegral_oneBlock_eq_slice {q : ℝ} {R : BoundaryRoots}
    (N : ℕ) (t : Fin 1 → ℂ) (ht : t 0 ≠ 0) (C : AWFamily 1) :
    awIntegral (d := 0) q R (fun _ => N) t C =
      awMomentNormalization q ((R.A : ℂ)*t 0) ((R.B : ℂ)*t 0) ((R.C : ℂ)/t 0) ((R.D : ℂ)/t 0) *
      (∫ θ in Icc (0 : ℝ) 1, awDerivative C 0 (fun j => Fin.elim0 j) θ *
        awMomentWeight (qPochhammer q)
          ![(R.A : ℂ)*t 0,(R.B : ℂ)*t 0,(R.C : ℂ)/t 0,(R.D : ℂ)/t 0]
          (fun z => awEigenvalue (t 0) z ^ N) (C.γ 0 (fun j => Fin.elim0 j) θ)) := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : e.symm ⁻¹' {θ | inUnitCube θ} = Icc (0 : ℝ) 1 := by
    ext θ
    simp only [mem_preimage, mem_ofPred_eq, inUnitCube]
    exact ⟨fun h => h 0, fun h _ => h⟩
  have hM : MeasurePreserving e.symm volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm e
  unfold awIntegral
  rw [← hM.setIntegral_preimage_emb e.symm.measurableEmbedding, he, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro θ _
  simp only [awPulledBack, aw_fin1_prod]
  let p : Fin 0 → ℝ := fun j => Fin.elim0 j
  have hprefix (i : Fin 1) : i = 0 := Subsingleton.elim i 0
  have hargs : (fun i => C.γ i (fun j => e.symm θ ⟨j.val, j.isLt.trans i.isLt⟩) (e.symm θ i)) =
      (fun _ => C.γ 0 p θ) := by
    funext i
    rw [hprefix i]
    exact congrArg (fun z => C.γ 0 z θ) (funext fun j => Fin.elim0 j)
  rw [hargs, awIntegrand_oneBlock_eq_moment q R N t _ ht]
  have hd : awDerivative C 0 (fun j => e.symm θ ⟨j.val, j.isLt.trans (Fin.isLt 0)⟩) θ =
      awDerivative C 0 p θ := congrArg (fun z => awDerivative C 0 z θ) (funext fun j => Fin.elim0 j)
  change _ * awDerivative C 0 (fun j => e.symm θ ⟨j.val, j.isLt.trans (Fin.isLt 0)⟩) θ = _
  rw [hd]
  dsimp only [p]
  ac_rfl

theorem awIntegral_oneBlock_eq_matrixElement_of_chamber
    {N : ℕ} (p : FinitePartition N 1) {q : ℝ} (hq : 0 < q) {R : BoundaryRoots}
    (hR : physicalRoots q R) (hA : R.A ≠ 0)
    (hres : (R.A : ℂ)*R.B*R.C*R.D ∉ qCollision q) (t : Fin 1 → ℂ) (ht : t 0 ≠ 0)
    (ha : ‖(R.A : ℂ)*t 0‖ < 1) (hb : ‖(R.B : ℂ)*t 0‖ < 1)
    (hc : ‖(R.C : ℂ)/t 0‖ < 1) (hd : ‖(R.D : ℂ)/t 0‖ < 1)
    (C : AWFamily 1) (hC : AWAdmissible q R t C) :
    awIntegral q R (blockSize p.k) t C =
      (1 - (q : ℂ))^N * uswMatrixElement N q R (blockSize p.k) t := by
  have hm : blockSize p.k = fun _ => N := by
    funext j
    fin_cases j
    change p.k (Fin.last 1) - p.k 0 = N
    rw [p.last, p.first, Nat.sub_zero]
  let a := (R.A : ℂ)*t 0
  let b := (R.B : ℂ)*t 0
  let c := (R.C : ℂ)/t 0
  let d := (R.D : ℂ)/t 0
  let ρ := max (1/2 : ℝ) (max (max ‖a‖ ‖b‖) (max ‖c‖ ‖d‖))
  have hρ₀ : 0 < ρ := (by norm_num : 0 < (1/2 : ℝ)).trans_le (le_max_left _ _)
  have hρ₁ : ρ < 1 := max_lt (by norm_num) (max_lt (max_lt ha hb) (max_lt hc hd))
  have hi (i : Fin 1) : i = 0 := Subsingleton.elim i 0
  have hunit : AWAdmissible q R t (awUnitCircleFamily 1) :=
    awUnitCircleFamily_admissible_of_chamber (d := 0) hq.le hR.2.1
      (fun i => by simpa only [hi i] using ht) hρ₀ hρ₁
      (fun i => by
        rw [hi i]
        exact ((le_max_left ‖a‖ ‖b‖).trans (le_max_left _ _)).trans (le_max_right _ _))
      (fun i => by
        rw [hi i]
        exact ((le_max_right ‖a‖ ‖b‖).trans (le_max_left _ _)).trans (le_max_right _ _))
      (((le_max_left ‖c‖ ‖d‖).trans (le_max_right _ _)).trans (le_max_right _ _))
      (((le_max_right ‖c‖ ‖d‖).trans (le_max_right _ _)).trans (le_max_right _ _)) (fun i => Fin.elim0 i)
  let empty : Fin 0 → ℝ := fun j => Fin.elim0 j
  let g (z : ℂ) := awEigenvalue (t 0) z ^ N
  have hg (z : ℂ) (hz : z ≠ 0) : AnalyticAt ℂ g z := by
    unfold g awEigenvalue
    fun_prop
  have hmer : MeromorphicAt g 0 := by
    unfold g awEigenvalue
    fun_prop
  rw [hm, awIntegral_oneBlock_eq_slice N t ht]
  -- The first quartet is independent of the contour family.
  have hqC : awQuartet R t C 0 empty = ![a,b,c,d] := by simp [awQuartet,a,b,c,d]
  have hqU : awQuartet R t (awUnitCircleFamily 1) 0 empty = ![a,b,c,d] := by simp [awQuartet,a,b,c,d]
  have h := sliceIntegrals_awMomentWeight_eq (a := ![a,b,c,d]) (g := g)
    hq.le hR.2.1 hC hunit 0 empty (fun j => Fin.elim0 j) 0 empty (fun j => Fin.elim0 j)
    hqC hqU hg hmer
  change awMomentNormalization q a b c d * (∫ θ in Icc (0 : ℝ) 1,
    awDerivative C 0 empty θ * awMomentWeight (qPochhammer q) ![a,b,c,d] g (C.γ 0 empty θ)) = _
  rw [h, awUnitCircleFamily_sliceIntegral]
  change awCircleMoment q a b c d g = _
  have htilt : (R.A : ℂ)*R.B*(t 0)^2 ∉ qCollision q := by
    intro H
    have hn : ‖(R.A : ℂ)*R.B*(t 0)^2‖ < 1 := by
      rw [show (R.A : ℂ)*R.B*(t 0)^2 = a*b by dsimp [a,b]; ring, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hb.le).trans_lt ha
    exact qPochhammer_ne_zero_small hq.le hR.2.1 hn
      ((qPochhammer_product_and_zeros hq hR.2.1 _).2.mpr H)
  have ePow := awCircleMoment_eigenvalue_pow_basis hq hR.2.1 ha hb hc hd hA (t 0) htilt N 0
  change awCircleMoment q a b c d _ = _ at ePow
  simp only [awMomentBasis_zero, mul_one] at ePow
  rw [show g = (fun z => awEigenvalue (t 0) z ^ N) from rfl, ePow]
  have hM : (fun n => awCircleMoment q a b c d (fun z => awMomentBasis q R (t 0) z n)) =
      awMomentBoundary q R := funext (awCircleMoment_basis_initial hq hR.2.1 R (t 0) ht ha hb hc hd)
  rw [hM, ← awMomentTiltProduct_replicate]
  have hword : blockTiltWord (blockSize p.k) t = List.replicate N (t 0) := by
    simp [hm, blockTiltWord, List.ofFn_succ]
  rw [← hword]
  exact (awMomentTiltProduct_block_eq_usw p hq hR hA hres t).trans (by rw [hm])

end KPZJT
