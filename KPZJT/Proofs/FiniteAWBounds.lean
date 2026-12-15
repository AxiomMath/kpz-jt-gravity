import KPZJT.Proofs.FiniteAWSeparator

open Set
open scoped Topology

namespace KPZJT

theorem AWAdmissible.trace_norm_bounds {d : ℕ} {q : ℝ} {R : BoundaryRoots} {t : Fin (d+1) → ℂ}
    {C : AWFamily (d+1)} (hC : AWAdmissible q R t C) :
    ∃ r > 0, ∃ M ≥ 1, ∀ i p, inUnitCube p → ∀ z ∈ awTrace C i p, 2*r ≤ ‖z‖ ∧ ‖z‖ ≤ M := by
  obtain ⟨K,hK,hK₀,hTrace⟩ := hC.2.2.2.1
  obtain ⟨ε,hε,hεK⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl 0 hK₀
  obtain ⟨B,hB⟩ := hK.isBounded.exists_norm_le
  refine ⟨ε/2,half_pos hε,max B 1,le_max_right _ _,?_⟩
  intro i p hp z hz
  have hzK := hTrace i p hp hz
  refine ⟨?_,(hB z hzK).trans (le_max_left _ _)⟩
  have hn : ε ≤ ‖z‖ := not_lt.mp (fun h => hεK (by simpa only [Metric.mem_ball,dist_zero_right] using h) hzK)
  linarith

theorem AWAdmissible.change_parameters {d : ℕ} {q q' : ℝ} {R R' : BoundaryRoots}
    {t t' : Fin (d+1) → ℂ} {C : AWFamily (d+1)} (hC : AWAdmissible q R t C)
    {r M : ℝ} (hr : 0 < r)
    (hB : ∀ i p, inUnitCube p → ∀ z ∈ awTrace C i p, 2*r ≤ ‖z‖ ∧ ‖z‖ ≤ M)
    (hI : ∀ i p, inUnitCube p →
      awInteriorStrings q' (awQuartet R' t' C i p) ⊆
        awInteriorStrings q (awQuartet R t C i p) ∪ {w | ‖w‖ ≤ r})
    (hE : ∀ i p, inUnitCube p →
      awExteriorStrings q' (awQuartet R' t' C i p) ⊆
        awExteriorStrings q (awQuartet R t C i p) ∪ {w | M+1 ≤ ‖w‖})
    (hV : ∀ i, awAvoidance q' t' i ⊆ awAvoidance q t i ∪
        ({w | ‖w‖ ≤ r} ∪ {w | M+1 ≤ ‖w‖})) : AWAdmissible q' R' t' C := by
  have hOriginal : AWAdmissible q R t C := hC
  obtain ⟨hγ,hD,hLength,hK,hSlice,δ,hδ,hSep⟩ := hC
  refine ⟨hγ,hD,hLength,hK,?_,?_⟩
  · intro i p hp
    obtain ⟨hc,hclosed,hinj,hsmooth,hpos,h₀,hIn,hOut⟩ := hSlice i p hp
    have hpc := hOriginal.isPiecewiseC1On i p hp
    refine ⟨hc,hclosed,hinj,hsmooth,hpos,h₀,?_,?_⟩
    · intro z hz
      rcases hI i p hp hz with hi | hsmall
      · exact hIn z hi
      have hlt (θ : ℝ) (hθ : θ ∈ Icc 0 1) : ‖z‖ < ‖C.γ i p θ‖ :=
        lt_of_le_of_lt hsmall ((by linarith : r < 2*r).trans_le (hB i p hp _ ⟨θ,hθ,rfl⟩).1)
      have hoff : z ∉ awTrace C i p := fun ⟨θ,hθ,he⟩ => (hlt θ hθ).ne (congrArg norm he.symm)
      have hoff₀ : 0 ∉ awTrace C i p := fun hz₀ => by
        have hh := (hB i p hp 0 hz₀).1
        simp only [norm_zero] at hh
        linarith
      rw [hOriginal.winding_eq_tauCeti i p hp hoff, aw_winding_near_zero hpc hclosed z hlt,
        ← hOriginal.winding_eq_tauCeti i p hp hoff₀]
      exact h₀
    · intro z hz
      rcases hE i p hp hz with he | hlarge
      · exact hOut z he
      have hlt (θ : ℝ) (hθ : θ ∈ Icc 0 1) : ‖C.γ i p θ‖ < ‖z‖ :=
        (hB i p hp _ ⟨θ,hθ,rfl⟩).2.trans_lt ((by linarith : M < M+1).trans_le hlarge)
      have hoff : z ∉ awTrace C i p := fun ⟨θ,hθ,he⟩ => (hlt θ hθ).ne (congrArg norm he)
      rw [hOriginal.winding_eq_tauCeti i p hp hoff]
      exact aw_winding_far_from_trace hpc hclosed z hlt
  · refine ⟨min δ (min r 1),lt_min hδ (lt_min hr zero_lt_one),?_⟩
    intro i p hp z hz w hw
    have hOld : min δ (min r 1) ≤ δ := min_le_left _ _
    have hNear : ‖w‖ ≤ r → min δ (min r 1) ≤ dist z w := by
      intro hn
      apply ((min_le_right _ _).trans (min_le_left _ _)).trans
      rw [dist_eq_norm]
      have hh := norm_sub_norm_le z w
      linarith [(hB i p hp z hz).1]
    have hFar : M+1 ≤ ‖w‖ → min δ (min r 1) ≤ dist z w := by
      intro hn
      apply ((min_le_right _ _).trans (min_le_right _ _)).trans
      rw [dist_comm, dist_eq_norm]
      have hh := norm_sub_norm_le w z
      linarith [(hB i p hp z hz).2]
    rcases hw with (hi | he) | hv
    · exact (hI i p hp hi).elim (fun h => hOld.trans (hSep i p hp z hz w (Or.inl (Or.inl h)))) hNear
    · exact (hE i p hp he).elim (fun h => hOld.trans (hSep i p hp z hz w (Or.inl (Or.inr h)))) hFar
    · exact (hV i hv).elim (fun h => hOld.trans (hSep i p hp z hz w (Or.inr h)))
        (fun h => h.elim hNear hFar)

end KPZJT
