import KPZJT.Proofs.FiniteAWPerturbation
import KPZJT.Proofs.FiniteAWJointPochhammer
import KPZJT.Proofs.FiniteAWFactorization

open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace KPZJT

private theorem awVertex_eq_psi {q : ℝ} (κ z w : ℂ) (hz : z ≠ 0) :
    awVertex q κ z w = awPsi q (κ*z) (κ/z) w := by
  have he : (κ*z)*(κ/z) = κ^2 := by field_simp
  rw [awVertex,awPsi,he]

private theorem awQuartetAt_left {d : ℕ} (R : BoundaryRoots) (t : Fin (d+1) → ℂ)
    (z : Fin (d+1) → ℂ) :
    awQuartetAt R t 0 z 2 = (R.C : ℂ)/t 0 ∧ awQuartetAt R t 0 z 3 = (R.D : ℂ)/t 0 := by
  exact ⟨rfl,rfl⟩

private theorem awQuartetAt_right {d : ℕ} (R : BoundaryRoots) (t : Fin (d+1) → ℂ)
    (z : Fin (d+1) → ℂ) (i : Fin (d+1)) :
    awQuartetAt R t i z 0 = (R.A : ℂ)*t i ∧ awQuartetAt R t i z 1 = (R.B : ℂ)*t i := by
  unfold awQuartetAt
  split <;> exact ⟨rfl,rfl⟩

private theorem awQuartetAt_transition {d : ℕ} (R : BoundaryRoots) (t : Fin (d+1) → ℂ)
    (z : Fin (d+1) → ℂ) (i : Fin d) :
    awQuartetAt R t i.succ z 2 = (t i.castSucc/t i.succ)*z i.castSucc ∧
      awQuartetAt R t i.succ z 3 = (t i.castSucc/t i.succ)/z i.castSucc := by
  unfold awQuartetAt
  rw [dite_eq_right (by simp)]
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 700000 in
theorem continuousOn_awIntegrand_withA {X : Type*} [TopologicalSpace X] {d : ℕ}
    (R : BoundaryRoots) (m : Fin (d+1) → ℕ) (t : Fin (d+1) → ℂ) {S : Set X}
    {q A : X → ℝ} {z : X → Fin (d+1) → ℂ}
    (hq : ContinuousOn q S) (hA : ContinuousOn A S) (hz : ContinuousOn z S)
    (hq₀ : ∀ x ∈ S, 0 ≤ q x ∧ q x < 1) (hz₀ : ∀ x ∈ S, ∀ i, z x i ≠ 0)
    (hprod : ∀ x ∈ S, qPochhammer (q x) ((A x : ℂ)*R.B*R.C*R.D) ≠ 0)
    (hreg : ∀ x ∈ S, ∀ i j,
      let b := awQuartetAt (awRootsWithA R (A x)) t i (z x) j
      qPochhammer (q x) (b*z x i) ≠ 0 ∧ qPochhammer (q x) (b/z x i) ≠ 0) :
    ContinuousOn (fun x => awIntegrand (q x) (awRootsWithA R (A x)) m t (z x)) S := by
  let P (f : X → ℂ) (x : X) := qPochhammer (q x) (f x)
  have hP {f : X → ℂ} (hf : ContinuousOn f S) : ContinuousOn (P f) S := by
    change ContinuousOn ((fun p : ℝ × ℂ => qPochhammer p.1 p.2) ∘ (fun x => (q x,f x))) S
    refine continuousOn_qPochhammer_joint.comp (hq.prodMk hf) (fun x hx => ?_)
    change |q x| < 1
    rw [abs_of_nonneg (hq₀ x hx).1]
    exact (hq₀ x hx).2
  have hZ (i : Fin (d+1)) : ContinuousOn (fun x => z x i) S := (continuous_apply i).comp_continuousOn hz
  let ac (x : X) : ℂ := A x
  have hcA : ContinuousOn ac S := Complex.continuous_ofReal.comp_continuousOn hA
  have hψ (a b : X → ℂ) (i : Fin (d+1)) (ha : ContinuousOn a S) (hb : ContinuousOn b S)
      (h₁ : ∀ x ∈ S, P (fun x => a x*z x i) x ≠ 0)
      (h₂ : ∀ x ∈ S, P (fun x => a x/z x i) x ≠ 0)
      (h₃ : ∀ x ∈ S, P (fun x => b x*z x i) x ≠ 0)
      (h₄ : ∀ x ∈ S, P (fun x => b x/z x i) x ≠ 0) :
      ContinuousOn (fun x => awPsi (q x) (a x) (b x) (z x i)) S := by
    have hn (x : X) (hx : x ∈ S) : z x i ≠ 0 := hz₀ x hx i
    exact (hP (ha.mul hb)).div₀ ((((hP (ha.mul (hZ i))).mul
      (hP (ha.div₀ (hZ i) hn))).mul (hP (hb.mul (hZ i)))).mul (hP (hb.div₀ (hZ i) hn)))
      (fun x hx => mul_ne_zero (mul_ne_zero (mul_ne_zero (h₁ x hx) (h₂ x hx)) (h₃ x hx)) (h₄ x hx))
  have hleft : ContinuousOn (fun x => awPsi (q x) ((R.C : ℂ)/t 0) ((R.D : ℂ)/t 0) (z x 0)) S := by
    refine hψ (fun _ => (R.C : ℂ)/t 0) (fun _ => (R.D : ℂ)/t 0) 0 continuousOn_const
      continuousOn_const (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
    · exact (hreg x hx 0 2).1
    · exact (hreg x hx 0 2).2
    · exact (hreg x hx 0 3).1
    · exact (hreg x hx 0 3).2
  have hright : ContinuousOn (fun x => awPsi (q x) (ac x*t (Fin.last d)) ((R.B : ℂ)*t (Fin.last d))
      (z x (Fin.last d))) S := by
    refine hψ (fun x => ac x*t (Fin.last d)) (fun _ => (R.B : ℂ)*t (Fin.last d)) (Fin.last d)
      (hcA.mul continuousOn_const) continuousOn_const
      (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
    · have h := (hreg x hx (Fin.last d) 0).1
      rw [(awQuartetAt_right (awRootsWithA R (A x)) t (z x) (Fin.last d)).1] at h
      exact h
    · have h := (hreg x hx (Fin.last d) 0).2
      rw [(awQuartetAt_right (awRootsWithA R (A x)) t (z x) (Fin.last d)).1] at h
      exact h
    · have h := (hreg x hx (Fin.last d) 1).1
      rw [(awQuartetAt_right (awRootsWithA R (A x)) t (z x) (Fin.last d)).2] at h
      exact h
    · have h := (hreg x hx (Fin.last d) 1).2
      rw [(awQuartetAt_right (awRootsWithA R (A x)) t (z x) (Fin.last d)).2] at h
      exact h
  have hver (i : Fin d) : ContinuousOn (fun x => awVertex (q x) (t i.castSucc / t i.succ)
      (z x i.castSucc) (z x i.succ)) S := by
    let κ := t i.castSucc/t i.succ
    let a (x : X) := κ * z x i.castSucc
    let b (x : X) := κ / z x i.castSucc
    have hc := hψ a b i.succ (continuousOn_const.mul (hZ i.castSucc))
      (continuousOn_const.div₀ (hZ i.castSucc) (fun x hx => hz₀ x hx _))
      (fun x hx => (hreg x hx i.succ 2).1) (fun x hx => (hreg x hx i.succ 2).2)
      (fun x hx => (hreg x hx i.succ 3).1) (fun x hx => (hreg x hx i.succ 3).2)
    exact hc.congr (fun x hx => awVertex_eq_psi κ (z x i.castSucc) (z x i.succ) (hz₀ x hx _))
  have hρ (i : Fin (d+1)) : ContinuousOn (fun x => awRho (q x) (z x i)) S := by
    refine (((hP (Complex.continuous_ofReal.comp_continuousOn hq)).mul
      (hP ((hZ i).pow 2))).mul (hP (((hZ i).pow 2).inv₀ (fun x hx =>
      pow_ne_zero _ (hz₀ x hx i))))).div₀ (continuousOn_const.mul (hZ i)) ?_
    exact fun x hx => mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero) (hz₀ x hx i)
  have hEig (i : Fin (d+1)) : ContinuousOn (fun x => awEigenvalue (t i) (z x i) ^ m i) S := by
    unfold awEigenvalue
    exact ((continuousOn_const.add (continuousOn_const.mul (hZ i))).mul
      (continuousOn_const.add (continuousOn_const.div₀ (hZ i) (fun x h => hz₀ x h i)))).pow _
  have hpref : ContinuousOn (fun x => (P (fun x => ac x*R.C) x * P (fun x => ac x*R.D) x *
      P (fun _ => (R.B : ℂ)*R.C) x * P (fun _ => (R.B : ℂ)*R.D) x) /
        P (fun x => ac x*R.B*R.C*R.D) x) S :=
    ((((hP (hcA.mul continuousOn_const)).mul (hP (hcA.mul continuousOn_const))).mul
      (hP continuousOn_const)).mul (hP continuousOn_const)).div₀
      (hP (((hcA.mul continuousOn_const).mul continuousOn_const).mul continuousOn_const)) hprod
  unfold awIntegrand
  exact ((((hpref.mul hleft).mul (continuousOn_finsetProd _ (fun i _ => hver i))).mul hright).mul
    (continuousOn_finsetProd _ (fun i _ => (hEig i).mul (hρ i))))

set_option maxHeartbeats 1000000 in
theorem awIntegral_tendsto_withA {d : ℕ} {q : ℝ} {R : BoundaryRoots}
    {t : Fin (d+1) → ℂ} {C : AWFamily (d+1)} (hC : AWAdmissible q R t C)
    (hq : 0 ≤ q) (hq₁ : q < 1) (hX : (R.A : ℂ)*R.B*R.C*R.D ∉ qCollision q)
    (m : Fin (d+1) → ℕ) (qN AN : ℕ → ℝ)
    (hNq : ∀ n, 0 ≤ qN n ∧ qN n < 1)
    (hNX : ∀ n, (AN n : ℂ)*R.B*R.C*R.D ∉ qCollision (qN n))
    (hNC : ∀ n, AWAdmissible (qN n) (awRootsWithA R (AN n)) t C)
    (hlim : Tendsto (fun n => (qN n,AN n)) atTop (𝓝 (q,R.A))) :
    Tendsto (fun n => awIntegral (qN n) (awRootsWithA R (AN n)) m t C) atTop
      (𝓝 (awIntegral q R m t C)) := by
  let Q := insert (q,R.A) (range fun n => (qN n,AN n))
  let Z := awConfigurations C
  let S := Q ×ˢ Z
  have hQ : IsCompact Q := hlim.isCompact_insert_range
  obtain ⟨hZ,hZ₀,hReg₀⟩ := hC.configurations hq hq₁
  have hS : IsCompact S := hQ.prod hZ
  have hData (u : ℝ × ℝ) (hu : u ∈ Q) : (0 ≤ u.1 ∧ u.1 < 1) ∧
      (u.2 : ℂ)*R.B*R.C*R.D ∉ qCollision u.1 ∧
      ∀ z ∈ Z, ∀ i j, let b := awQuartetAt (awRootsWithA R u.2) t i z j
        qPochhammer u.1 (b*z i) ≠ 0 ∧ qPochhammer u.1 (b/z i) ≠ 0 := by
    rcases mem_insert_iff.mp hu with rfl | ⟨n,rfl⟩
    · exact ⟨⟨hq,hq₁⟩,hX,by simpa only [awRootsWithA_same] using hReg₀⟩
    · exact ⟨hNq n,hNX n,((hNC n).configurations (hNq n).1 (hNq n).2).2.2⟩
  let F (x : (ℝ × ℝ) × (Fin (d+1) → ℂ)) :=
    awIntegrand x.1.1 (awRootsWithA R x.1.2) m t x.2
  have hF : ContinuousOn F S :=
    continuousOn_awIntegrand_withA R m t (S := S) (q := fun x => x.1.1) (A := fun x => x.1.2) (z := Prod.snd)
      (continuous_fst.comp continuous_fst).continuousOn
      (continuous_snd.comp continuous_fst).continuousOn continuous_snd.continuousOn
      (fun x hx => (hData x.1 hx.1).1) (fun x hx => hZ₀ x.2 hx.2)
      (fun x hx => (qPochhammer_eq_zero_iff_mem_qCollision (hData x.1 hx.1).1.1
        (hData x.1 hx.1).1.2 _).not.mpr (hData x.1 hx.1).2.1)
      (fun x hx => (hData x.1 hx.1).2.2 x.2 hx.2)
  obtain ⟨M,hM⟩ := (hS.image_of_continuousOn hF).isBounded.exists_norm_le
  let μ := (volume : Measure (Fin (d+1) → ℝ)).restrict {θ | inUnitCube θ}
  let D (θ : Fin (d+1) → ℝ) := ∏ i, ‖awDerivative C i (awEarlier θ i) (θ i)‖
  have hFn (n : ℕ) : Integrable (awPulledBack (qN n) (awRootsWithA R (AN n)) m t C) μ :=
    (hNC n).integrableOn_pulledBack (hNq n).1 (hNq n).2 m
  have hDb : Integrable (fun θ => M * D θ) μ :=
    hC.integrableOn_derivative_norm_product.const_mul M
  unfold awIntegral
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (μ := μ) (fun θ => M*D θ)
    (fun n => (hFn n).aestronglyMeasurable) hDb ?_ ?_
  · intro n
    apply ae_restrict_of_forall_mem (measurableSet_inUnitCube (d+1))
    intro θ hθ
    have hpoint : ((qN n,AN n),awPoint C θ) ∈ S :=
      ⟨Or.inr (mem_range_self n),awPoint_mem_awConfigurations C θ hθ⟩
    have hMn : ‖F ((qN n,AN n),awPoint C θ)‖ ≤ M := hM _ (mem_image_of_mem F hpoint)
    rw [awPulledBack_eq_integrand_mul, norm_mul, norm_prod]
    exact mul_le_mul_of_nonneg_right hMn (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  · apply ae_restrict_of_forall_mem (measurableSet_inUnitCube (d+1))
    intro θ hθ
    have hpoint : ((q,R.A),awPoint C θ) ∈ S :=
      ⟨mem_insert _ _,awPoint_mem_awConfigurations C θ hθ⟩
    have hT : Tendsto (fun n => ((qN n,AN n),awPoint C θ)) atTop
        (𝓝[S] ((q,R.A),awPoint C θ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hlim.prodMk_nhds tendsto_const_nhds, .of_forall ?_⟩
      intro n
      exact ⟨Or.inr (mem_range_self n),hpoint.2⟩
    have hEq := (hF _ hpoint).tendsto.comp hT
    simp only [awPulledBack_eq_integrand_mul]
    simpa only [F,Function.comp_def,awRootsWithA_same] using
      hEq.mul_const (∏ i, awDerivative C i (awEarlier θ i) (θ i))

end KPZJT
