import KPZJT.Proofs.FiniteAWSliceProjection
import KPZJT.Proofs.FiniteAWFactorization
import KPZJT.Proofs.FiniteAWOneBlock

open Set MeasureTheory
open scoped Topology BigOperators Interval

namespace KPZJT

noncomputable def awPrefixMoment {d : ℕ} (q : ℝ) (R : BoundaryRoots)
    (m : Fin (d+1) → ℕ) (t : Fin (d+1) → ℂ) (C : AWFamily (d+1)) (n : ℕ) : ℂ :=
  ∫ θ in {θ | inUnitCube θ}, awPulledBack q R m t C θ *
    awMomentBasis q R (t (Fin.last d)) (awPoint C θ (Fin.last d)) n

theorem awMomentBasis_measurable (q : ℝ) (R : BoundaryRoots) (t : ℂ) (n : ℕ) :
    Measurable (fun z => awMomentBasis q R t z n) := by
  unfold awMomentBasis TauCeti.qPochhammer
  apply Measurable.div_const
  apply Measurable.mul
  · exact Finset.measurable_prod _ (fun j hj => by fun_prop)
  · exact Finset.measurable_prod _ (fun j hj => by fun_prop)

theorem AWAdmissible.integrableOn_prefixMoment {d : ℕ} {q : ℝ} {R : BoundaryRoots}
    {t : Fin (d+1) → ℂ} {C : AWFamily (d+1)} (hC : AWAdmissible q R t C)
    (hq : 0 ≤ q) (hq₁ : q < 1) (m : Fin (d+1) → ℕ) (n : ℕ) :
    IntegrableOn (fun θ => awPulledBack q R m t C θ *
      awMomentBasis q R (t (Fin.last d)) (awPoint C θ (Fin.last d)) n) {θ | inUnitCube θ} := by
  let f (z : ℂ) := awMomentBasis q R (t (Fin.last d)) z n
  have hf : Measurable f := awMomentBasis_measurable q R (t (Fin.last d)) n
  obtain ⟨K,hK,hK₀,hTrace⟩ := hC.2.2.2.1
  have hfK : ContinuousOn f K := fun z hz =>
    (awMomentBasis_analyticAt q R _ n (fun h => hK₀ (h ▸ hz))).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := (hK.image_of_continuousOn hfK).isBounded.exists_norm_le
  apply (hC.integrableOn_pulledBack hq hq₁ m).mul_bdd
    (hf.comp_aemeasurable (hC.aemeasurable_point (Fin.last d))).aestronglyMeasurable
  apply ae_restrict_of_forall_mem (measurableSet_inUnitCube (d+1))
  intro θ hθ
  apply hB
  refine mem_image_of_mem _ (hTrace (Fin.last d) (awEarlier θ (Fin.last d)) ?_ ?_)
  · exact fun j => hθ ⟨j.val,j.isLt.trans (Fin.last d).isLt⟩
  · exact ⟨θ (Fin.last d), hθ _, rfl⟩

theorem awPrefixMoment_zero {d : ℕ} (q : ℝ) (R : BoundaryRoots)
    (m : Fin (d+1) → ℕ) (t : Fin (d+1) → ℂ) (C : AWFamily (d+1)) :
    awPrefixMoment q R m t C 0 = awIntegral q R m t C := by
  simp only [awPrefixMoment,awMomentBasis_zero,mul_one,awIntegral]

private theorem awMomentTiltOperator_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (q : ℝ) (R : BoundaryRoots) (t : ℂ) {F : Ω → ℕ → ℂ}
    (hf : ∀ n, Integrable (fun θ => F θ n) μ) (n : ℕ) :
    Integrable (fun θ => awMomentTiltOperator q R t (F θ) n) μ := by
  unfold awMomentTiltOperator
  exact ((hf n).const_mul _).add ((hf (n+1)).const_mul _)

private theorem integral_awMomentTiltOperator_once {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (q : ℝ) (R : BoundaryRoots) (t : ℂ) {F : Ω → ℕ → ℂ}
    (hf : ∀ n, Integrable (fun θ => F θ n) μ) (n : ℕ) :
    (∫ θ, awMomentTiltOperator q R t (F θ) n ∂μ) =
      awMomentTiltOperator q R t (fun n => ∫ θ, F θ n ∂μ) n := by
  unfold awMomentTiltOperator
  simp only []
  rw [integral_add ((hf n).const_mul _) ((hf (n+1)).const_mul _),
    integral_const_mul, integral_const_mul]

theorem integral_awMomentTiltOperator {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (q : ℝ) (R : BoundaryRoots) (t : ℂ) {F : Ω → ℕ → ℂ}
    (hf : ∀ n, Integrable (fun θ => F θ n) μ) (m n : ℕ) :
    (∫ θ, (awMomentTiltOperator q R t)^[m] (F θ) n ∂μ) =
      (awMomentTiltOperator q R t)^[m] (fun n => ∫ θ, F θ n ∂μ) n := by
  have hFi (j k : ℕ) : Integrable (fun θ => (awMomentTiltOperator q R t)^[j] (F θ) k) μ := by
    induction j generalizing k with
    | zero => exact hf k
    | succ j ih =>
      simpa only [Function.iterate_succ_apply'] using
        awMomentTiltOperator_integrable q R t (F := fun θ => (awMomentTiltOperator q R t)^[j] (F θ)) ih k
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    rw [integral_awMomentTiltOperator_once q R t (F := fun θ => (awMomentTiltOperator q R t)^[m] (F θ))
      (hFi m) n]
    simp_rw [ih]

theorem awMomentTiltOperator_iterate_mul (q : ℝ) (R : BoundaryRoots) (t c : ℂ)
    (m : ℕ) (f : ℕ → ℂ) (n : ℕ) :
    (awMomentTiltOperator q R t)^[m] (fun n => c*f n) n =
      c * (awMomentTiltOperator q R t)^[m] f n := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    rw [show (awMomentTiltOperator q R t)^[m] (fun k => c*f k) =
      (fun k => c*(awMomentTiltOperator q R t)^[m] f k) from funext ih]
    unfold awMomentTiltOperator
    ring

set_option maxHeartbeats 800000 in
private theorem awPrefixMoment_last_slice {d : ℕ} {q : ℝ} {R : BoundaryRoots}
    {t : Fin (d+2) → ℂ} {C : AWFamily (d+2)}
    (hC : AWAdmissible q R t C) (hq : 0 < q) (hR : physicalRoots q R) (hA : R.A ≠ 0)
    (ht : ∀ i, t i ≠ 0) (m : Fin (d+2) → ℕ)
    (p : Fin (d+1) → ℝ) (hp : inUnitCube p) (n : ℕ) :
    let f (k : ℕ) := awPulledBack q R (m ∘ Fin.castSucc) (t ∘ Fin.castSucc) C.prefix p *
      awMomentBasis q R (t (Fin.last d).castSucc) (awPoint C.prefix p (Fin.last d)) k
    (∫ θ in Icc (0 : ℝ) 1,
      awPulledBack q R m t C (Fin.snoc p θ) *
        awMomentBasis q R (t (Fin.last (d+1))) (awPoint C (Fin.snoc p θ) (Fin.last (d+1))) n) =
      (awMomentTiltOperator q R (t (Fin.last (d+1))))^[m (Fin.last (d+1))] f n := by
  intro f
  let s := t (Fin.last d).castSucc
  let u := t (Fin.last (d+1))
  let x := awPoint C.prefix p (Fin.last d)
  let a : Fin 4 → ℂ := ![(R.A : ℂ)*u,(R.B : ℂ)*u,s*x/u,s/(u*x)]
  let prev := awPulledBack q R (m ∘ Fin.castSucc) (t ∘ Fin.castSucc) C.prefix p
  let g (y : ℂ) := awEigenvalue u y ^ m (Fin.last (d+1)) * awMomentBasis q R u y n
  have hq₁ := hR.2.1
  have hquartet : awQuartet R t C (Fin.last (d+1)) p = a := awQuartet_last_of_prefix R t C p
  have haReg : awSeparatedQuartet q a := hquartet ▸ hC.quartet_regular_of_winding hq.le hq₁ (Fin.last (d+1)) p hp
  have hx₀ : x ≠ 0 := by
    obtain ⟨K,hK,hK₀,hTrace⟩ := hC.prefix.2.2.2.1
    have hxK : x ∈ K := hTrace (Fin.last d) (awEarlier p (Fin.last d))
      (fun j => hp ⟨j.val,j.isLt.trans (Fin.last d).isLt⟩)
      ⟨p (Fin.last d),hp _,rfl⟩
    exact fun h => hK₀ (h ▸ hxK)
  have hproj : awSliceProjection q C (Fin.last (d+1)) p a g =
      (awMomentTiltOperator q R u)^[m (Fin.last (d+1))]
        (fun k => awMomentBasis q R s x k) n := by
    have hSol := hC.sliceProjection_eq hq.le hq₁ (Fin.last (d+1)) p hp hquartet haReg
      (g := g) (fun z hz => ((awEigenvalue_analyticAt (t := u) hz).pow _).mul
        (awMomentBasis_analyticAt q R u n hz))
      (((awEigenvalue_meromorphicAt_zero u).fun_pow _).fun_mul
        (awMomentBasis_meromorphicAt_zero q R u n))
    rw [hSol]
    change awMomentProjection q a
      (fun y => awEigenvalue u y ^ m (Fin.last (d+1)) * awMomentBasis q R u y n) = _
    rw [awMomentProjection_eigenvalue_pow_basis hq hq₁ a haReg hA u
      (hC.pair_regular_of_winding hq.le hq₁ (Fin.last (d+1)))]
    have hbasis : (fun k => awMomentProjection q a (fun y => awMomentBasis q R u y k)) =
        (fun k => awMomentBasis q R s x k) := funext fun k =>
      awMomentProjection_basis_transition hq.le hq₁ R s u x (ht _) hx₀ haReg
        (hC.pair_regular_of_winding hq.le hq₁ ((Fin.last d).castSucc)) k
    rw [hbasis]
  calc
    _ = prev * awSliceProjection q C (Fin.last (d+1)) p a g := by
      unfold awSliceProjection
      rw [← mul_assoc, ← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Icc
      intro θ hθ
      dsimp only []
      rw [awPulledBack_factor_last hC hq.le hq₁ ht m p hp θ, awPoint_snoc_last]
      unfold awTransitionDensity
      change prev * (awMomentNormalization q (a 0) (a 1) (a 2) (a 3) *
          awMomentWeight (qPochhammer q) a (fun _ => 1) (C.γ (Fin.last (d+1)) p θ)) *
        awEigenvalue u (C.γ (Fin.last (d+1)) p θ) ^ m (Fin.last (d+1)) *
        awDerivative C (Fin.last (d+1)) p θ * awMomentBasis q R u (C.γ (Fin.last (d+1)) p θ) n =
          _
      have he (y : ℂ) : awMomentWeight (qPochhammer q) a g y =
          (awEigenvalue u y ^ m (Fin.last (d+1)) * awMomentBasis q R u y n) *
            awMomentWeight (qPochhammer q) a (fun _ => 1) y := by
        unfold awMomentWeight
        simp only [g,one_mul,mul_div_assoc]
      rw [he]
      ac_rfl
    _ = _ := by
      rw [hproj]
      exact (awMomentTiltOperator_iterate_mul q R u prev (m (Fin.last (d+1)))
        (fun k => awMomentBasis q R s x k) n).symm

theorem awPrefixMoment_succ {d : ℕ} {q : ℝ} {R : BoundaryRoots}
    {t : Fin (d+2) → ℂ} {C : AWFamily (d+2)}
    (hC : AWAdmissible q R t C) (hq : 0 < q) (hR : physicalRoots q R) (hA : R.A ≠ 0)
    (ht : ∀ i, t i ≠ 0) (m : Fin (d+2) → ℕ) (n : ℕ) :
    awPrefixMoment q R m t C n =
      (awMomentTiltOperator q R (t (Fin.last (d+1))))^[m (Fin.last (d+1))]
        (awPrefixMoment q R (m ∘ Fin.castSucc) (t ∘ Fin.castSucc) C.prefix) n := by
  let F (p : Fin (d+1) → ℝ) (k : ℕ) :=
    awPulledBack q R (m ∘ Fin.castSucc) (t ∘ Fin.castSucc) C.prefix p *
      awMomentBasis q R (t (Fin.last d).castSucc) (awPoint C.prefix p (Fin.last d)) k
  have hF (k : ℕ) : IntegrableOn (fun p => F p k) {p | inUnitCube p} :=
    hC.prefix.integrableOn_prefixMoment hq.le hR.2.1 (m ∘ Fin.castSucc) k
  unfold awPrefixMoment
  rw [integral_awCube_last _ (hC.integrableOn_prefixMoment hq.le hR.2.1 m n)]
  calc
    _ = ∫ p in {p | inUnitCube p},
      (awMomentTiltOperator q R (t (Fin.last (d+1))))^[m (Fin.last (d+1))] (F p) n := by
      apply setIntegral_congr_fun (measurableSet_inUnitCube (d+1))
      intro p hp
      exact awPrefixMoment_last_slice hC hq hR hA ht m p hp n
    _ = _ := integral_awMomentTiltOperator q R (t (Fin.last (d+1))) hF _ _

set_option maxHeartbeats 700000 in
private theorem awPrefixMoment_one_eq_slice {q : ℝ} {R : BoundaryRoots}
    (N : ℕ) (t : Fin 1 → ℂ) (ht : t 0 ≠ 0) (C : AWFamily 1) (n : ℕ) :
    awPrefixMoment (d := 0) q R (fun _ => N) t C n =
      awSliceProjection q C 0 (fun j => Fin.elim0 j)
        ![(R.A : ℂ)*t 0,(R.B : ℂ)*t 0,(R.C : ℂ)/t 0,(R.D : ℂ)/t 0]
        (fun z => awEigenvalue (t 0) z ^ N * awMomentBasis q R (t 0) z n) := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : e.symm ⁻¹' {θ | inUnitCube θ} = Icc (0 : ℝ) 1 := by
    ext θ
    exact ⟨fun h => h 0, fun h _ => h⟩
  have hM : MeasurePreserving e.symm volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm e
  unfold awPrefixMoment awSliceProjection
  rw [← hM.setIntegral_preimage_emb e.symm.measurableEmbedding, he, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro θ _
  let p : Fin 0 → ℝ := fun j => Fin.elim0 j
  have h₀ (i : Fin 1) : i = 0 := Subsingleton.elim i 0
  have hpoint : awPoint C (e.symm θ) = fun _ => C.γ 0 p θ := by
    funext i
    rw [h₀ i]
    exact congrArg (fun p => C.γ 0 p θ) (funext (fun j => Fin.elim0 j))
  have hd : awDerivative C 0 (awEarlier (e.symm θ) 0) θ = awDerivative C 0 p θ :=
    congrArg (fun p => awDerivative C 0 p θ) (funext (fun j => Fin.elim0 j))
  dsimp only []
  rw [awPulledBack_eq_integrand_mul, Fin.prod_univ_one]
  change awIntegrand q R (fun _ => N) t (awPoint C (e.symm θ)) *
    awDerivative C 0 (awEarlier (e.symm θ) 0) θ *
      awMomentBasis q R (t 0) (awPoint C (e.symm θ) 0) n = _
  rw [hpoint, hd, awIntegrand_oneBlock_eq_moment q R N t _ ht]
  let a : Fin 4 → ℂ := ![(R.A : ℂ)*t 0,(R.B : ℂ)*t 0,(R.C : ℂ)/t 0,(R.D : ℂ)/t 0]
  let z := C.γ 0 p θ
  let U := awMomentNormalization q (a 0) (a 1) (a 2) (a 3)
  change U * awMomentWeight (qPochhammer q) a (fun y => awEigenvalue (t 0) y ^ N) z *
        awDerivative C 0 p θ * awMomentBasis q R (t 0) z n =
    U * (awDerivative C 0 p θ * awMomentWeight (qPochhammer q) a
      (fun y => awEigenvalue (t 0) y ^ N * awMomentBasis q R (t 0) y n) z)
  simp only [awMomentWeight,div_eq_mul_inv]
  ac_rfl

theorem awPrefixMoment_one {q : ℝ} {R : BoundaryRoots} {t : Fin 1 → ℂ} {C : AWFamily 1}
    (hC : AWAdmissible q R t C) (hq : 0 < q) (hR : physicalRoots q R) (hA : R.A ≠ 0)
    (hres : (R.A : ℂ)*R.B*R.C*R.D ∉ qCollision q) (ht : ∀ i, t i ≠ 0) (m : Fin 1 → ℕ) (n : ℕ) :
    awPrefixMoment (d := 0) q R m t C n =
      (awMomentTiltOperator q R (t 0))^[m 0] (awMomentBoundary q R) n := by
  have hm : m = fun _ => m 0 := funext (fun j => congrArg m (Subsingleton.elim j 0))
  let p : Fin 0 → ℝ := fun j => Fin.elim0 j
  let a : Fin 4 → ℂ := awInitialQuartet R t
  let g (z : ℂ) := awEigenvalue (t 0) z ^ m 0 * awMomentBasis q R (t 0) z n
  have hquartet : awQuartet R t C 0 p = a := rfl
  have hreg : awSeparatedQuartet q a := hquartet ▸ hC.quartet_regular_of_winding hq.le hR.2.1 0 p (fun j => Fin.elim0 j)
  calc
    awPrefixMoment q R m t C n = awSliceProjection q C 0 p a g := by
      conv_lhs => rw [hm]
      exact awPrefixMoment_one_eq_slice (m 0) t (ht 0) C n
    _ = awMomentProjection q a g := hC.sliceProjection_eq hq.le hR.2.1 0 p
      (fun j => Fin.elim0 j) hquartet hreg
      (fun z hz => ((awEigenvalue_analyticAt (t := t 0) hz).pow _).mul
        (awMomentBasis_analyticAt q R (t 0) n hz))
      (((awEigenvalue_meromorphicAt_zero (t 0)).fun_pow _).fun_mul
        (awMomentBasis_meromorphicAt_zero q R (t 0) n))
    _ = _ := by
      unfold g
      rw [awMomentProjection_eigenvalue_pow_basis hq hR.2.1 a hreg hA (t 0)
        (hC.pair_regular_of_winding hq.le hR.2.1 0)]
      have hb : (fun k => awMomentProjection q a (fun z => awMomentBasis q R (t 0) z k)) =
          awMomentBoundary q R := funext (fun k =>
        awMomentProjection_basis_initial hq.le hR.2.1 R (t 0) (ht 0) hreg hres k)
      rw [hb]

private theorem blockTiltWord_prefix {d : ℕ} (m : Fin (d+2) → ℕ) (t : Fin (d+2) → ℂ) :
    blockTiltWord m t = blockTiltWord (m ∘ Fin.castSucc) (t ∘ Fin.castSucc) ++
      List.replicate (m (Fin.last (d+1))) (t (Fin.last (d+1))) := by
  unfold blockTiltWord
  conv_lhs => rw [List.ofFn_succ_last]
  simp

theorem awPrefixMoment_eq_tiltProduct {d : ℕ} {q : ℝ} {R : BoundaryRoots}
    {t : Fin (d+1) → ℂ} {C : AWFamily (d+1)}
    (hC : AWAdmissible q R t C) (hq : 0 < q) (hR : physicalRoots q R) (hA : R.A ≠ 0)
    (hres : (R.A : ℂ)*R.B*R.C*R.D ∉ qCollision q) (ht : ∀ i, t i ≠ 0) (m : Fin (d+1) → ℕ) (n : ℕ) :
    awPrefixMoment q R m t C n =
      awMomentTiltProduct q R (blockTiltWord m t) (awMomentBoundary q R) n := by
  induction d generalizing n with
  | zero =>
    rw [awPrefixMoment_one hC hq hR hA hres ht m n]
    have he : blockTiltWord m t = List.replicate (m 0) (t 0) := by simp [blockTiltWord]
    rw [he, awMomentTiltProduct_replicate]
  | succ d ih =>
    rw [awPrefixMoment_succ hC hq hR hA ht m n, blockTiltWord_prefix]
    have he : awPrefixMoment q R (m ∘ Fin.castSucc) (t ∘ Fin.castSucc) C.prefix =
        awMomentTiltProduct q R
          (blockTiltWord (m ∘ Fin.castSucc) (t ∘ Fin.castSucc)) (awMomentBoundary q R) :=
      funext (fun k => ih hC.prefix (fun i => ht i.castSucc) _ k)
    rw [he]
    rw [show awMomentTiltProduct q R
      (blockTiltWord (m ∘ Fin.castSucc) (t ∘ Fin.castSucc) ++
        List.replicate (m (Fin.last (d+1))) (t (Fin.last (d+1)))) (awMomentBoundary q R) =
      awMomentTiltProduct q R (List.replicate (m (Fin.last (d+1))) (t (Fin.last (d+1))))
        (awMomentTiltProduct q R (blockTiltWord (m ∘ Fin.castSucc) (t ∘ Fin.castSucc)) (awMomentBoundary q R))
      by simp only [awMomentTiltProduct, List.foldl_append] ]
    rw [awMomentTiltProduct_replicate]

theorem awIntegral_eq_matrixElement_of_positive {N d : ℕ} (p : FinitePartition N (d+1))
    {q : ℝ} {R : BoundaryRoots} {t : Fin (d+1) → ℂ} {C : AWFamily (d+1)}
    (hC : AWAdmissible q R t C) (hq : 0 < q) (hR : physicalRoots q R) (hA : R.A ≠ 0)
    (hres : (R.A : ℂ)*R.B*R.C*R.D ∉ qCollision q) (ht : ∀ i, t i ≠ 0) :
    awIntegral q R (blockSize p.k) t C =
      (1-(q : ℂ))^N * uswMatrixElement N q R (blockSize p.k) t := by
  rw [← awPrefixMoment_zero, awPrefixMoment_eq_tiltProduct hC hq hR hA hres ht]
  exact awMomentTiltProduct_block_eq_usw p hq hR hA hres t

end KPZJT
