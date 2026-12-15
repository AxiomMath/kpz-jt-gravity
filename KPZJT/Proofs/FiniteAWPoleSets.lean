import KPZJT.Proofs.FiniteAWUnitCircle

open Set Filter
open scoped Topology

namespace KPZJT

theorem qPoleString_mem_iff {q : ℝ} {a z : ℂ} :
    z ∈ qPoleString q a ↔ ∃ n : ℕ, (q ≠ 0 ∨ n = 0) ∧ z = a * (q : ℂ)^n := by
  by_cases hq : q = 0
  · simp [qPoleString, hq]
  · rw [qPoleString, ite_eq_right hq, mem_range]
    refine exists_congr fun _ => ?_
    rw [and_iff_right (Or.inl hq), eq_comm]

theorem qPochhammer_eq_zero_iff_mem_qCollision {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) (w : ℂ) :
    qPochhammer q w = 0 ↔ w ∈ qCollision q := by
  rcases hq.eq_or_lt with rfl | hq
  · rw [qPochhammer_tasep, sub_eq_zero, qCollision, ite_eq_left rfl, mem_singleton_iff, eq_comm]
  · exact (qPochhammer_product_and_zeros hq hq₁ w).2

theorem isCompact_insert_zero_qPoleString {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) (a : ℂ) :
    IsCompact (insert 0 (qPoleString q a)) := by
  by_cases hq₀ : q = 0
  · simp [qPoleString, hq₀]
  · rw [qPoleString, ite_eq_right hq₀]
    have hn : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq] using hq₁
    have ht : Tendsto (fun n : ℕ => a * (q : ℂ)^n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn).const_mul a
    exact ht.isCompact_insert_range

theorem isClosed_qReciprocalString {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) (a : ℂ) :
    IsClosed (qReciprocalString q a) := by
  let ε := (‖a‖+1)⁻¹
  have hε : 0 < ε := inv_pos.mpr (by positivity)
  let s : Set ℂ := {z | ε ≤ ‖z‖}
  have hs : IsClosed s := isClosed_le continuous_const continuous_norm
  have hs0 : ∀ z ∈ s, z ≠ 0 := fun z hz he => by
    change ε ≤ ‖z‖ at hz
    simp only [he, norm_zero] at hz
    exact hε.not_ge hz
  let K := insert 0 (qPoleString q a)
  have hK : IsClosed K := (isCompact_insert_zero_qPoleString hq hq₁ a).isClosed
  have hEq : qReciprocalString q a = {z ∈ s | z⁻¹ ∈ K} := by
    ext z
    constructor
    · rintro ⟨w, ⟨hw,hw₀⟩,rfl⟩
      have hw0 : w ≠ 0 := hw₀
      refine ⟨?_, Or.inr (by simpa only [inv_inv] using hw)⟩
      change ε ≤ ‖w⁻¹‖
      rw [norm_inv]
      exact inv_anti₀ (norm_pos_iff.mpr hw0)
        ((norm_le_of_mem_qPoleString hq hq₁ hw).trans (le_add_of_nonneg_right zero_le_one))
    · rintro ⟨hz, hw⟩
      have hz₀ := hs0 z hz
      have hzinv : z⁻¹ ≠ 0 := inv_ne_zero hz₀
      refine ⟨z⁻¹, ⟨?_, hzinv⟩, inv_inv z⟩
      exact (mem_insert_iff.mp hw).resolve_left hzinv
  rw [hEq]
  exact (continuousOn_id.inv₀ hs0).preimage_isClosed_of_isClosed hs hK

theorem isCompact_awInteriorStrings_with_zero {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (a : Fin 4 → ℂ) : IsCompact (insert 0 (awInteriorStrings q a)) := by
  have he : insert 0 (awInteriorStrings q a) = ⋃ j : Fin 4, insert 0 (qPoleString q (a j)) := by
    ext z
    simp only [awInteriorStrings, mem_insert_iff, mem_iUnion]
    exact ⟨fun h => h.elim (fun hz => ⟨0, Or.inl hz⟩) (fun ⟨i,hi⟩ => ⟨i, Or.inr hi⟩),
      fun ⟨i,hi⟩ => hi.elim Or.inl (fun hz => Or.inr ⟨i,hz⟩)⟩
  rw [he]
  exact isCompact_iUnion fun j => isCompact_insert_zero_qPoleString hq hq₁ (a j)

theorem isClosed_awExteriorStrings {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (a : Fin 4 → ℂ) : IsClosed (awExteriorStrings q a) :=
  isClosed_iUnion_of_finite fun j => isClosed_qReciprocalString hq hq₁ (a j)

theorem awInteriorStrings_disjoint_exterior {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (a : Fin 4 → ℂ) (hreg : ∀ i j, a i * a j ∉ qCollision q) :
    Disjoint (insert 0 (awInteriorStrings q a)) (awExteriorStrings q a) := by
  apply Set.disjoint_left.mpr
  intro z hzI hzE
  obtain ⟨j,w,⟨hw,hw₀⟩,rfl⟩ := mem_iUnion.mp hzE
  have hne : w ≠ 0 := hw₀
  have hi : w⁻¹ ∈ awInteriorStrings q a := (mem_insert_iff.mp hzI).resolve_left (inv_ne_zero hne)
  obtain ⟨i,hi⟩ := mem_iUnion.mp hi
  obtain ⟨m, hm, hmval⟩ := qPoleString_mem_iff.mp hi
  obtain ⟨n, hn, hnval⟩ := qPoleString_mem_iff.mp hw
  apply hreg i j
  apply (qPochhammer_eq_zero_iff_mem_qCollision hq hq₁ _).mp
  apply (qPochhammer_eq_zero_iff_factor hq hq₁ _).mpr
  refine ⟨m+n, ?_, ?_⟩
  · by_cases h0 : q = 0
    · exact Or.inr (by rw [hm.resolve_left (not_not.mpr h0), hn.resolve_left (not_not.mpr h0)])
    · exact Or.inl h0
  · calc
      _ = (a i * (q : ℂ)^m) * (a j * (q : ℂ)^n) := by rw [pow_add]; ring
      _ = w⁻¹ * w := by rw [← hmval, ← hnval]
      _ = 1 := inv_mul_cancel₀ hne

end KPZJT
