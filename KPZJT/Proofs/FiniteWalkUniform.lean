import KPZJT.Proofs.FiniteWalkMass
import KPZJT.Proofs.FiniteQMellinLimit

open Set Filter
open scoped Topology

namespace KPZJT

/-- The regularized zero mode converges to one after extracting the power of
its walk-dependent mass. The convergence is uniform in the microscopic walk. -/
theorem walkMellin_eventually_uniform {L : ℝ} (hL : 0 < L) {K : Set ℂ} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ ω : ASEPWalk (N+1), ∀ s ∈ K,
      dist (((epsilonN L (N+1):ℝ):ℂ) *
        positiveComplexPow (walkRealPoles (qN L (N+1)) ω).sum s *
        regularizedQMellin (qN L (N+1)) (walkPole (qN L (N+1)) ω) s) 1 < ε := by
  by_contra! h
  have h' (n : ℕ) : ∃ (N : ℕ) (ω : ASEPWalk (N+1)) (z : ℂ), n ≤ N ∧ z ∈ K ∧ ε ≤ dist
      (((epsilonN L (N+1):ℝ):ℂ) * positiveComplexPow (walkRealPoles (qN L (N+1)) ω).sum z *
        regularizedQMellin (qN L (N+1)) (walkPole (qN L (N+1)) ω) z) 1 := by
    obtain ⟨N,hN,ω,z,hz,hbad⟩ := frequently_atTop.mp h n
    exact ⟨N,ω,z,hN,hz,hbad⟩
  choose N ω s hN hmem hbad using h'
  obtain ⟨z,hz,φ,hφ,hs⟩ := hK.tendsto_subseq hmem
  let n (k : ℕ) := N (φ k)
  let q (k : ℕ) := qN L (n k+1)
  let p (k : ℕ) := walkRealPoles (q k) (ω (φ k))
  have hn : Tendsto n atTop atTop := ((tendsto_atTop_atTop.mpr fun n => ⟨n, fun k hk =>
    hk.trans (hN k)⟩) : Tendsto N atTop atTop).comp hφ.tendsto_atTop
  have hq : Tendsto q atTop (𝓝 1) := (qN_tendsto_one L).comp ((tendsto_add_atTop_nat 1).comp hn)
  have hq₀ (k : ℕ) : 0 < q k := Real.exp_pos _
  have hq₁ (k : ℕ) : q k < 1 :=
    (scaledRoots_physical (u := 0) (v := 0) hL (Nat.succ_pos (n k)) zero_lt_one zero_lt_one).2.1
  have hpf (k : ℕ) (a : ℝ) (ha : a ∈ p k) : 0 ≤ a ∧ a ≤ 1 :=
    let h := walkRealPoles_mem (hq₀ k) (hq₁ k).le ha
    ⟨h.1.le,h.2⟩
  have hP (k : ℕ) : 0 < (p k).sum := zero_lt_one.trans_le (walkRealPoles_sum_ge_one (hq₀ k).le _)
  have hM : Tendsto (fun k => (p k).sum) atTop atTop := by
    refine tendsto_atTop.mpr (fun C => ?_)
    exact (hn.eventually (walkRealPoles_sum_eventually_ge L hL C)).mono fun k hk => hk (ω (φ k))
  have ht := qMellinNormalized_tendsto hq hq₀ hq₁ hpf hP hM hs
  have he := (Metric.tendsto_nhds.mp ht) ε hε
  have he' (k : ℕ) : qMellinMesh (q k) = epsilonN L (n k+1) := by
    simp only [qMellinMesh,q,n,qN,Real.log_exp,neg_neg]
  obtain ⟨k,hk⟩ := he.exists
  rw [he' k, walkListRegularized_realPoles (hq₀ k) (hq₁ k) (ω (φ k))] at hk
  exact (not_lt.mpr (hbad (φ k))) hk

end KPZJT
