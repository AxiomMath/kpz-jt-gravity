import KPZJT.Proofs.FiniteAWParameterContinuity
import KPZJT.Proofs.FiniteUSWContinuity
import KPZJT.Proofs.FiniteAWPrefixMoment
import KPZJT.Proofs.FiniteAWStages

open Set Filter
open scoped Topology

namespace KPZJT

private theorem exists_positive_approximation {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) :
    ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 x) ∧
      ∀ n, 0 < f n ∧ (f n = x ∨ x = 0 ∧ f n ≤ ε) := by
  rcases hx.eq_or_lt with rfl | hx
  · let f (n : ℕ) := ε / ((n : ℝ)+1)
    have ht : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    refine ⟨f,?_ ,fun n => ⟨div_pos hε (by positivity),Or.inr ⟨rfl,?_⟩⟩⟩
    · simpa only [f,div_eq_mul_inv,mul_zero,Function.comp_def] using (tendsto_inv_atTop_zero.comp ht).const_mul ε
    · exact div_le_self hε.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  · exact ⟨fun _ => x,tendsto_const_nhds,fun _ => ⟨hx,Or.inl rfl⟩⟩

set_option maxHeartbeats 700000 in
private theorem exists_admissible_positive_approximation {d : ℕ} {q : ℝ} {R : BoundaryRoots}
    {t : Fin (d+1) → ℂ} {C : AWFamily (d+1)} (hC : AWAdmissible q R t C)
    (hR : physicalRoots q R) (hX : (R.A : ℂ)*R.B*R.C*R.D ∉ qCollision q) (ht : ∀ i, t i ≠ 0) :
    ∃ qN aN : ℕ → ℝ, Tendsto (fun n => (qN n,aN n)) atTop (𝓝 (q,R.A)) ∧
      ∀ n, 0 < qN n ∧ 0 < aN n ∧ physicalRoots (qN n) (awRootsWithA R (aN n)) ∧
        ((aN n : ℂ)*R.B*R.C*R.D ∉ qCollision (qN n)) ∧
        AWAdmissible (qN n) (awRootsWithA R (aN n)) t C := by
  obtain ⟨εq,hεq,εA,hεA,hPert⟩ := hC.perturb_zero_parameters hR.1 hR.2.1 ht
  obtain ⟨Q,hQ,hQpos⟩ := exists_positive_approximation hR.1 (lt_min hεq (by norm_num : (0 : ℝ) < 1/2))
  obtain ⟨A,hA,hApos⟩ := exists_positive_approximation hR.2.2.1 hεA
  have hQlt (n : ℕ) : Q n < 1 := (hQpos n).2.elim
    (fun h => h ▸ hR.2.1) (fun h => (h.2.trans (min_le_right _ _)).trans_lt (by norm_num))
  have hNc (n : ℕ) : AWAdmissible (Q n) (awRootsWithA R (A n)) t C := by
    apply hPert _ _ (hQpos n).1.le (hQlt n)
    · exact (hQpos n).2.imp id (fun h => ⟨h.1,h.2.trans (min_le_left _ _)⟩)
    · exact (hApos n).2.imp id (fun h => by simpa only [abs_of_nonneg (hApos n).1.le] using h.2)
  have hRpos (n : ℕ) : physicalRoots (Q n) (awRootsWithA R (A n)) :=
    ⟨(hQpos n).1.le,hQlt n,(hApos n).1.le,hR.2.2.2⟩
  have hX₀ := (qPochhammer_eq_zero_iff_mem_qCollision hR.1 hR.2.1 _).not.mpr hX
  let X (a : ℝ) : ℂ := (a : ℂ)*R.B*R.C*R.D
  have hXc : Continuous X := by unfold X; fun_prop
  let P (z : ℝ × ℂ) := qPochhammer z.1 z.2
  let D : Set (ℝ × ℂ) := {z | |z.1| < 1}
  have hD : IsOpen D := isOpen_lt continuous_fst.abs continuous_const
  have hzD : (q,X R.A) ∈ D := by
    change |q| < 1
    rw [abs_of_nonneg hR.1]
    exact hR.2.1
  have hc : ContinuousWithinAt P D (q,X R.A) := continuousOn_qPochhammer_joint _ hzD
  have hc' : ContinuousAt P (q,X R.A) := hc.continuousAt (hD.mem_nhds hzD)
  have hf : Tendsto (fun n => (Q n,X (A n))) atTop (𝓝 (q,X R.A)) :=
    hQ.prodMk_nhds (hXc.continuousAt.tendsto.comp hA)
  have hXP : Tendsto (P ∘ fun n => (Q n,X (A n))) atTop (𝓝 (P (q,X R.A))) :=
    hc'.tendsto.comp hf
  have hP₀ : P (q,X R.A) ∈ ({0} : Set ℂ)ᶜ := hX₀
  have hE : ∀ᶠ n in atTop, P (Q n,X (A n)) ∈ ({0} : Set ℂ)ᶜ :=
    hXP.eventually_mem (isOpen_compl_singleton.mem_nhds hP₀)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hE
  let qN (n : ℕ) := Q (n+N₀)
  let aN (n : ℕ) := A (n+N₀)
  have hXN (n : ℕ) : X (aN n) ∉ qCollision (qN n) :=
    (qPochhammer_eq_zero_iff_mem_qCollision (hQpos (n+N₀)).1.le (hQlt (n+N₀)) _).not.mp
      (hN₀ (n+N₀) (by omega))
  have hQA : Tendsto (fun n => (qN n,aN n)) atTop (𝓝 (q,R.A)) :=
    (hQ.prodMk_nhds hA).comp (tendsto_add_atTop_nat N₀)
  exact ⟨qN,aN,hQA,fun n => ⟨(hQpos (n+N₀)).1,(hApos (n+N₀)).1,
    hRpos (n+N₀),hXN n,hNc (n+N₀)⟩⟩

set_option maxHeartbeats 900000 in
theorem awIntegral_eq_matrixElement {N d : ℕ} (p : FinitePartition N (d+1))
    {q : ℝ} {R : BoundaryRoots} {t : Fin (d+1) → ℂ} {C : AWFamily (d+1)}
    (hC : AWAdmissible q R t C) (hR : physicalRoots q R)
    (hX : (R.A : ℂ)*R.B*R.C*R.D ∉ qCollision q) (ht : ∀ i, t i ≠ 0) :
    awIntegral q R (blockSize p.k) t C =
      (1-(q : ℂ))^N * uswMatrixElement N q R (blockSize p.k) t := by
  obtain ⟨qN,aN,hQA,hReg⟩ := exists_admissible_positive_approximation hC hR hX ht
  have hI := awIntegral_tendsto_withA hC hR.1 hR.2.1 hX (blockSize p.k) qN aN
    (fun n => ⟨(hReg n).1.le,(hReg n).2.2.1.2.1⟩)
    (fun n => (hReg n).2.2.2.1) (fun n => (hReg n).2.2.2.2) hQA
  have hM : Tendsto (fun n => uswMatrixElement N (qN n) (awRootsWithA R (aN n)) (blockSize p.k) t)
      atTop (𝓝 (uswMatrixElement N q R (blockSize p.k) t)) := by
    simpa only [Function.comp_def,awRootsWithA_same] using
      (continuousAt_uswMatrixElement_withA hR.1 hR.2.1 hX (blockSize p.k) t).tendsto.comp hQA
  have hP : Tendsto (fun n => (1-(qN n : ℂ))^N) atTop (𝓝 ((1-(q : ℂ))^N)) := by
    have hh : Tendsto (fun n => (qN n : ℂ)) atTop (𝓝 (q : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hQA)
    exact (tendsto_const_nhds.sub hh).pow N
  refine tendsto_nhds_unique hI ((hP.mul hM).congr fun n => ?_)
  exact (awIntegral_eq_matrixElement_of_positive p (hReg n).2.2.2.2 (hReg n).1
    (hReg n).2.2.1 (hReg n).2.1.ne' (hReg n).2.2.2.1 ht).symm

theorem mainQContour : MainQContourClaim := by
  apply mainQContour_of_scalarProduct exists_aw_admissible
  intro N d hN p q R t hR ha ht C hC
  exact awIntegral_eq_matrixElement p hC hR ha.2.2.2 ht.1

theorem awRemovableRatio : AWRemovableRatioClaim := awRemovableRatio_of_mainQContour mainQContour

end KPZJT
