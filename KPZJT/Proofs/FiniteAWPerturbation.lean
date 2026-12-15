import KPZJT.Proofs.FiniteAWBounds
import KPZJT.Proofs.FiniteAWFinitePoles

open Set
open scoped BigOperators Topology

namespace KPZJT

def awRootsWithA (R : BoundaryRoots) (A : ℝ) : BoundaryRoots := { R with A := A }

theorem awRootsWithA_same (R : BoundaryRoots) : awRootsWithA R R.A = R := by cases R; rfl

private theorem awQuartet_withA_of_ne_zero {d : ℕ} (R : BoundaryRoots) (A : ℝ)
    (t : Fin (d+1) → ℂ) (C : AWFamily (d+1)) (i : Fin (d+1)) (p : Fin i.val → ℝ)
    (j : Fin 4) (hj : j ≠ 0) :
    awQuartet (awRootsWithA R A) t C i p j = awQuartet R t C i p j := by
  unfold awQuartet
  split <;> fin_cases j <;> first | exact False.elim (hj rfl) | rfl

private theorem awQuartet_withA_zero {d : ℕ} (R : BoundaryRoots) (A : ℝ)
    (t : Fin (d+1) → ℂ) (C : AWFamily (d+1)) (i : Fin (d+1)) (p : Fin i.val → ℝ) :
    awQuartet (awRootsWithA R A) t C i p 0 = (A : ℂ)*t i := by
  unfold awQuartet
  split <;> rfl

private theorem awPoleString_parameter_subset {q q' τ B : ℝ}
    (_hτ : 0 ≤ τ) (hq' : 0 ≤ q') (hq'₁ : q' < 1)
    (hQ : q' = q ∨ q = 0 ∧ q'*B ≤ τ) (a a' : ℂ)
    (hA : (a' = a ∧ ‖a‖ ≤ B) ∨ ‖a'‖ ≤ τ) :
    qPoleString q' a' ⊆ qPoleString q a ∪ {w | ‖w‖ ≤ τ} := by
  intro z hz
  rcases hA with ⟨rfl,haB⟩ | hsmall
  · rcases hQ with rfl | ⟨rfl,hsmall⟩
    · exact Or.inl hz
    · obtain ⟨n,hn,rfl⟩ := qPoleString_mem_iff.mp hz
      cases n with
      | zero => exact Or.inl (mul_pow_mem_qPoleString a' (n := 0) (Or.inr rfl))
      | succ n =>
        right
        change ‖a' * (q' : ℂ)^(n+1)‖ ≤ τ
        rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hq']
        have hpow : q'^(n+1) ≤ q' := by
          rw [pow_succ]
          exact mul_le_of_le_one_left hq' (pow_le_one₀ hq' hq'₁.le)
        calc
          ‖a'‖ * q'^(n+1) ≤ B * q' :=
            mul_le_mul haB hpow (pow_nonneg hq' _) ((norm_nonneg _).trans haB)
          _ ≤ τ := by simpa only [mul_comm] using hsmall
  · exact Or.inr ((norm_le_of_mem_qPoleString hq' hq'₁ hz).trans hsmall)

private theorem awReciprocalString_parameter_subset {q q' τ M B : ℝ}
    (hτ : 0 ≤ τ) (hM : 0 < M+1) (hτM : τ ≤ (M+1)⁻¹)
    (hq' : 0 ≤ q') (hq'₁ : q' < 1) (hQ : q' = q ∨ q = 0 ∧ q'*B ≤ τ) (a a' : ℂ)
    (hA : (a' = a ∧ ‖a‖ ≤ B) ∨ ‖a'‖ ≤ τ) :
    qReciprocalString q' a' ⊆ qReciprocalString q a ∪ {w | M+1 ≤ ‖w‖} := by
  rintro z ⟨v,⟨hv,hv₀⟩,rfl⟩
  rcases awPoleString_parameter_subset hτ hq' hq'₁ hQ a a' hA hv with hi | hf
  · exact Or.inl ⟨v,⟨hi,hv₀⟩,rfl⟩
  · right
    change M+1 ≤ ‖v⁻¹‖
    rw [norm_inv, le_inv_comm₀ hM (norm_pos_iff.mpr hv₀)]
    exact hf.trans hτM

set_option maxHeartbeats 700000 in
theorem AWAdmissible.perturb_zero_parameters {d : ℕ} {q : ℝ} {R : BoundaryRoots}
    {t : Fin (d+1) → ℂ} {C : AWFamily (d+1)} (hC : AWAdmissible q R t C)
    (hq : 0 ≤ q) (hq₁ : q < 1) (ht : ∀ i, t i ≠ 0) :
    ∃ εq > 0, ∃ εA > 0, ∀ q' A', 0 ≤ q' → q' < 1 →
      (q' = q ∨ q = 0 ∧ q' ≤ εq) → (A' = R.A ∨ |A'| ≤ εA) →
      AWAdmissible q' (awRootsWithA R A') t C := by
  classical
  obtain ⟨r,hr,M,hM,hB⟩ := hC.trace_norm_bounds
  let τ := min r (M+1)⁻¹
  have hM₀ : 0 < M+1 := by linarith
  have hτ : 0 < τ := lt_min hr (inv_pos.mpr hM₀)
  obtain ⟨hK,hK₀,_⟩ := hC.configurations hq hq₁
  let S := ⋃ i : Fin (d+1), ⋃ j : Fin 4, (fun z => awQuartetAt R t i z j) '' awConfigurations C
  have hS : IsCompact S := isCompact_iUnion fun i : Fin (d+1) => isCompact_iUnion fun j : Fin 4 =>
    hK.image_of_continuousOn (continuousOn_awQuartetAt R t i j hK₀)
  obtain ⟨Bq,hBq⟩ := hS.isBounded.exists_norm_le
  let Sv := range (fun i : Fin d => t i.castSucc / t i.succ)
  obtain ⟨Bv,hBv⟩ := (finite_range (fun i : Fin d => t i.castSucc / t i.succ)).isBounded.exists_norm_le
  let B := max 1 (max Bq Bv)
  have hB₀ : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hBu (i : Fin (d+1)) (p : Fin i.val → ℝ) (hp : inUnitCube p) (j : Fin 4) :
      ‖awQuartet R t C i p j‖ ≤ B := by
    let θ (k : Fin (d+1)) : ℝ := if h : k.val < i.val then p ⟨k.val,h⟩ else 0
    have hθ : inUnitCube θ := by
      intro k
      unfold θ
      split_ifs with h
      · exact hp ⟨k.val,h⟩
      · simp
    have hEq : awEarlier θ i = p := by
      funext k
      simp only [awEarlier, θ, dite_eq_left k.isLt]
    have hmem : awQuartet R t C i p j ∈ S := by
      refine mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,awPoint C θ,awPoint_mem_awConfigurations C θ hθ,?_⟩⟩
      change awQuartetAt R t i (awPoint C θ) j = awQuartet R t C i p j
      rw [awQuartetAt_awPoint,hEq]
    exact (hBq _ hmem).trans ((le_max_left _ _).trans (le_max_right _ _))
  let T := 1 + ∑ i, ‖t i‖
  have hT₀ : 0 < T := by positivity
  have hT (i : Fin (d+1)) : ‖t i‖ ≤ T :=
    (Finset.single_le_sum (fun j _ => norm_nonneg (t j)) (Finset.mem_univ i)).trans
      (by dsimp only [T]; linarith)
  let σ := τ / B
  have hσ : 0 < σ := div_pos hτ hB₀
  refine ⟨min σ (σ^2),lt_min hσ (sq_pos_of_pos hσ),τ/T,div_pos hτ hT₀,?_⟩
  intro q' A' hq' hq'₁ hQ hA
  have hQ' : q' = q ∨ q = 0 ∧ q'*B ≤ τ := hQ.imp id (fun ⟨h₀,h⟩ =>
    ⟨h₀,(le_div_iff₀ hB₀).mp (h.trans (min_le_left _ _))⟩)
  have hSqrt : Real.sqrt q' = Real.sqrt q ∨ Real.sqrt q = 0 ∧ Real.sqrt q'*B ≤ τ := by
    rcases hQ with he | ⟨hq₀,h⟩
    · exact Or.inl (congrArg Real.sqrt he)
    · refine Or.inr ⟨by rw [hq₀,Real.sqrt_zero], (le_div_iff₀ hB₀).mp ?_⟩
      exact (Real.sqrt_le_sqrt (h.trans (min_le_right _ _))).trans_eq (Real.sqrt_sq hσ.le)
  have ha (i : Fin (d+1)) (p : Fin i.val → ℝ) (hp : inUnitCube p) (j : Fin 4) :
      (awQuartet (awRootsWithA R A') t C i p j = awQuartet R t C i p j ∧
        ‖awQuartet R t C i p j‖ ≤ B) ∨ ‖awQuartet (awRootsWithA R A') t C i p j‖ ≤ τ := by
    by_cases hj : j = 0
    · subst j
      rcases hA with rfl | ha
      · exact Or.inl ⟨by rw [awRootsWithA_same],hBu i p hp 0⟩
      · right
        rw [awQuartet_withA_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact ((mul_le_mul_of_nonneg_left (hT i) (abs_nonneg A')).trans ((le_div_iff₀ hT₀).mp ha))
    · exact Or.inl ⟨awQuartet_withA_of_ne_zero R A' t C i p j hj,hBu i p hp j⟩
  apply hC.change_parameters hr hB
  · intro i p hp z hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    exact (awPoleString_parameter_subset hτ.le hq' hq'₁ hQ' _ _ (ha i p hp j) hj).elim
      (fun hh => Or.inl (mem_iUnion.mpr ⟨j,hh⟩))
      (fun hh => Or.inr (show ‖z‖ ≤ r from (show ‖z‖ ≤ τ from hh).trans (min_le_left _ _)))
  · intro i p hp z hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    exact (awReciprocalString_parameter_subset hτ.le hM₀ (min_le_right _ _) hq' hq'₁ hQ' _ _
      (ha i p hp j) hj).elim (fun hh => Or.inl (mem_iUnion.mpr ⟨j,hh⟩)) Or.inr
  · intro i
    by_cases hi : i.val < d
    · let j : Fin d := ⟨i.val,hi⟩
      have hij : j.castSucc = i := rfl
      rw [← hij, awAvoidance_as_strings hq' ht, awAvoidance_as_strings hq ht]
      let a := t j.castSucc / t j.succ
      have hn : ‖a‖ ≤ B := (hBv _ (mem_range_self j)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
      have hn' : ‖-a‖ ≤ B := by simpa only [norm_neg] using hn
      have hs₀ : 0 ≤ Real.sqrt q' := Real.sqrt_nonneg _
      have hs₁ : Real.sqrt q' < 1 := by simpa using Real.sqrt_lt_sqrt hq' hq'₁
      have hi' (u : ℂ) (hu : ‖u‖ ≤ B) := awPoleString_parameter_subset hτ.le hs₀ hs₁
        hSqrt u u (Or.inl ⟨rfl,hu⟩)
      have he' (u : ℂ) (hu : ‖u‖ ≤ B) := awReciprocalString_parameter_subset
        hτ.le hM₀ (min_le_right _ _) hs₀ hs₁ hSqrt u u (Or.inl ⟨rfl,hu⟩)
      rintro z ((h | h) | (h | h))
      · exact (he' a hn h).elim (fun h => Or.inl (Or.inl (Or.inl h))) (fun h => Or.inr (Or.inr h))
      · exact (he' (-a) hn' h).elim (fun h => Or.inl (Or.inl (Or.inr h))) (fun h => Or.inr (Or.inr h))
      · exact (hi' a hn h).elim (fun h => Or.inl (Or.inr (Or.inl h)))
          (fun h => Or.inr (Or.inl (show ‖z‖ ≤ r from (show ‖z‖ ≤ τ from h).trans (min_le_left _ _))))
      · exact (hi' (-a) hn' h).elim (fun h => Or.inl (Or.inr (Or.inr h)))
          (fun h => Or.inr (Or.inl (show ‖z‖ ≤ r from (show ‖z‖ ≤ τ from h).trans (min_le_left _ _))))
    · rw [awAvoidance, dite_eq_right hi]
      exact empty_subset _

end KPZJT
