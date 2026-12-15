import KPZJT.Proofs.FiniteAWPoleSets

open Set Filter
open scoped Topology

namespace KPZJT

theorem countable_qPoleString (q : ℝ) (a : ℂ) : (qPoleString q a).Countable := by
  unfold qPoleString
  split_ifs
  · exact countable_singleton _
  · exact countable_range _

theorem countable_qReciprocalString (q : ℝ) (a : ℂ) :
    (qReciprocalString q a).Countable :=
  ((countable_qPoleString q a).mono sdiff_subset).image _

theorem finite_qPoleString_above_norm {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (a : ℂ) {r : ℝ} (hr : 0 < r) :
    {z ∈ qPoleString q a | r ≤ ‖z‖}.Finite := by
  by_cases hzero : q = 0
  · apply (finite_singleton a).subset
    intro z hz
    simpa only [qPoleString, ite_eq_left hzero] using hz.1
  · have hn : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq] using hq₁
    have ht : Tendsto (fun n : ℕ => a * (q : ℂ)^n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn).const_mul a
    have hnear : ∀ᶠ n : ℕ in atTop, ‖a * (q : ℂ)^n‖ < r := by
      simpa [Metric.mem_ball, dist_zero_right] using ht.eventually (Metric.ball_mem_nhds 0 hr)
    obtain ⟨N,hN⟩ := eventually_atTop.mp hnear
    refine ((finite_Iio N).image (fun n : ℕ => a * (q : ℂ)^n)).subset ?_
    rintro z ⟨hz,hzr⟩
    obtain ⟨n,_,rfl⟩ := qPoleString_mem_iff.mp hz
    exact ⟨n, lt_of_not_ge (fun h => (hN n h).not_ge hzr), rfl⟩

theorem finite_qReciprocalString_below_norm {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (a : ℂ) (M : ℝ) :
    {z ∈ qReciprocalString q a | ‖z‖ ≤ M}.Finite := by
  by_cases hM : 0 < M
  · refine ((finite_qPoleString_above_norm hq hq₁ a (inv_pos.mpr hM)).image
      (fun z : ℂ => z⁻¹)).subset ?_
    rintro z ⟨⟨w,⟨hw,hw₀⟩,rfl⟩,hwn⟩
    rw [norm_inv] at hwn
    refine ⟨w, ⟨hw,?_⟩, rfl⟩
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (norm_pos_iff.mpr hw₀)) hwn
  · refine finite_empty.subset ?_
    rintro _ ⟨⟨w,⟨hw,hw₀⟩,rfl⟩,hwn⟩
    exact False.elim (hM ((norm_pos_iff.mpr (inv_ne_zero hw₀)).trans_le hwn))

private theorem qPoleString_neg (q : ℝ) (a : ℂ) :
    qPoleString q (-a) = (fun z : ℂ => -z) '' qPoleString q a := by
  ext z
  simp only [qPoleString_mem_iff, mem_image]
  constructor
  · rintro ⟨n,hn,rfl⟩
    exact ⟨a * (q : ℂ)^n, ⟨n,hn,rfl⟩, (neg_mul _ _).symm⟩
  · rintro ⟨w,⟨n,hn,rfl⟩,rfl⟩
    exact ⟨n,hn,(neg_mul _ _).symm⟩

private theorem qReciprocalString_neg (q : ℝ) (a : ℂ) :
    qReciprocalString q (-a) = (fun z : ℂ => -z) '' qReciprocalString q a := by
  ext z
  rw [qReciprocalString, qPoleString_neg]
  constructor
  · rintro ⟨w,⟨⟨v,hv,rfl⟩,hw₀⟩,rfl⟩
    exact ⟨v⁻¹, ⟨v, ⟨hv, fun h => hw₀ (by simp [mem_singleton_iff.mp h])⟩, rfl⟩,
      inv_neg.symm⟩
  · rintro ⟨w,⟨v,⟨hv,hv₀⟩,rfl⟩,rfl⟩
    exact ⟨-v, ⟨⟨v,hv,rfl⟩, neg_ne_zero.mpr hv₀⟩, inv_neg⟩

private theorem qReciprocalString_eq_range {q : ℝ} (hq : q ≠ 0) {a : ℂ} (ha : a ≠ 0) :
    qReciprocalString q a = range (fun n : ℕ => a⁻¹ * ((q : ℂ)^n)⁻¹) := by
  ext z
  constructor
  · rintro ⟨w,⟨hw,_⟩,rfl⟩
    obtain ⟨n,_,rfl⟩ := qPoleString_mem_iff.mp hw
    exact ⟨n,(mul_inv _ _).symm⟩
  · rintro ⟨n,rfl⟩
    have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq
    refine ⟨a * (q : ℂ)^n, ⟨qPoleString_mem_iff.mpr ⟨n,Or.inl hq,rfl⟩, ?_⟩, mul_inv _ _⟩
    exact mul_ne_zero ha (pow_ne_zero _ hqc)

theorem awAvoidance_as_strings {d : ℕ} {q : ℝ} (hq : 0 ≤ q) {t : Fin (d+1) → ℂ}
    (ht : ∀ i, t i ≠ 0) (i : Fin d) :
    let s := t i.castSucc / t i.succ
    awAvoidance q t i.castSucc =
      qReciprocalString (Real.sqrt q) s ∪ qReciprocalString (Real.sqrt q) (-s) ∪
        (qPoleString (Real.sqrt q) s ∪ qPoleString (Real.sqrt q) (-s)) := by
  dsimp only []
  have hidx : (i.castSucc : Fin (d+1)).val < d := i.isLt
  rw [awAvoidance, dite_eq_left hidx]
  change (if q = 0 then
    ({t i.succ / t i.castSucc, -(t i.succ / t i.castSucc), t i.castSucc / t i.succ,
      -(t i.castSucc / t i.succ)} : Set ℂ)
    else let S := range fun n : ℕ => t i.succ / t i.castSucc * ((Real.sqrt q : ℂ)^n)⁻¹
         let T := range fun n : ℕ => t i.castSucc / t i.succ * (Real.sqrt q : ℂ)^n
         S ∪ Neg.neg '' S ∪ T ∪ Neg.neg '' T) = _
  let s := t i.castSucc / t i.succ
  have hs : s ≠ 0 := div_ne_zero (ht _) (ht _)
  have hs' : t i.succ / t i.castSucc = s⁻¹ := by simp [s, inv_div]
  change _ = qReciprocalString (Real.sqrt q) s ∪ qReciprocalString (Real.sqrt q) (-s) ∪
    (qPoleString (Real.sqrt q) s ∪ qPoleString (Real.sqrt q) (-s))
  rcases hq.eq_or_lt with rfl | hq
  · have hrec (a : ℂ) (ha : a ≠ 0) : qReciprocalString 0 a = {a⁻¹} := by
      rw [qReciprocalString, qPoleString, ite_eq_left rfl]
      rw [sdiff_eq_left.mpr (disjoint_singleton.mpr (by simpa using ha)), image_singleton]
    rw [ite_eq_left rfl, Real.sqrt_zero, hrec _ hs, hrec _ (neg_ne_zero.mpr hs)]
    rw [qPoleString, qPoleString, ite_eq_left rfl, ite_eq_left rfl, inv_neg, hs']
    ext z
    simp only [mem_insert_iff, mem_singleton_iff, mem_union]
    tauto
  · rw [ite_eq_right hq.ne']
    have hsqrt := (Real.sqrt_pos.mpr hq).ne'
    rw [qPoleString_neg, qReciprocalString_neg, qReciprocalString_eq_range hsqrt hs]
    simp only [qPoleString, ite_eq_right hsqrt, hs', s, union_assoc]

theorem isClosed_awAvoidance_with_zero {d : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {t : Fin (d+1) → ℂ} (ht : ∀ i, t i ≠ 0) (i : Fin (d+1)) :
    IsClosed (insert 0 (awAvoidance q t i)) := by
  by_cases hi : i.val < d
  · let j : Fin d := ⟨i.val,hi⟩
    have hij : j.castSucc = i := rfl
    rw [← hij, awAvoidance_as_strings hq ht]
    let a := t j.castSucc / t j.succ
    let q₀ := Real.sqrt q
    have hq₀ : 0 ≤ q₀ := Real.sqrt_nonneg _
    have hq₀₁ : q₀ < 1 := by simpa [q₀] using Real.sqrt_lt_sqrt hq hq₁
    have he : insert 0 (qReciprocalString q₀ a ∪ qReciprocalString q₀ (-a) ∪
      (qPoleString q₀ a ∪ qPoleString q₀ (-a))) =
      qReciprocalString q₀ a ∪ qReciprocalString q₀ (-a) ∪
        (insert 0 (qPoleString q₀ a) ∪ insert 0 (qPoleString q₀ (-a))) := by
      ext z
      simp only [mem_union, mem_insert_iff]
      tauto
    change IsClosed (insert 0 (qReciprocalString q₀ a ∪ qReciprocalString q₀ (-a) ∪
      (qPoleString q₀ a ∪ qPoleString q₀ (-a))))
    rw [he]
    exact ((isClosed_qReciprocalString hq₀ hq₀₁ a).union
      (isClosed_qReciprocalString hq₀ hq₀₁ (-a))).union
      (((isCompact_insert_zero_qPoleString hq₀ hq₀₁ a).union
        (isCompact_insert_zero_qPoleString hq₀ hq₀₁ (-a))).isClosed)
  · rw [awAvoidance, dite_eq_right hi, insert_empty_eq]
    exact isClosed_singleton

theorem countable_awAvoidance {d : ℕ} {q : ℝ} (hq : 0 ≤ q)
    {t : Fin (d+1) → ℂ} (ht : ∀ i, t i ≠ 0) (i : Fin (d+1)) :
    (awAvoidance q t i).Countable := by
  by_cases hi : i.val < d
  · let j : Fin d := ⟨i.val,hi⟩
    have hij : j.castSucc = i := rfl
    rw [← hij, awAvoidance_as_strings hq ht]
    exact ((countable_qReciprocalString _ _).union (countable_qReciprocalString _ _)).union
      ((countable_qPoleString _ _).union (countable_qPoleString _ _))
  · rw [awAvoidance, dite_eq_right hi]
    exact countable_empty

theorem finite_awAvoidance_annulus {d : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {t : Fin (d+1) → ℂ} (ht : ∀ i, t i ≠ 0) (i : Fin (d+1))
    {r : ℝ} (hr : 0 < r) (M : ℝ) : {z ∈ awAvoidance q t i | r ≤ ‖z‖ ∧ ‖z‖ ≤ M}.Finite := by
  by_cases hi : i.val < d
  · let j : Fin d := ⟨i.val,hi⟩
    have hij : j.castSucc = i := rfl
    rw [← hij, awAvoidance_as_strings hq ht]
    have hs₀ : 0 ≤ Real.sqrt q := Real.sqrt_nonneg _
    have hs₁ : Real.sqrt q < 1 := by simpa using Real.sqrt_lt_sqrt hq hq₁
    let a := t j.castSucc / t j.succ
    refine (((finite_qReciprocalString_below_norm hs₀ hs₁ a M).union
      (finite_qReciprocalString_below_norm hs₀ hs₁ (-a) M)).union
      ((finite_qPoleString_above_norm hs₀ hs₁ a hr).union
        (finite_qPoleString_above_norm hs₀ hs₁ (-a) hr))).subset ?_
    rintro z ⟨((hz | hz) | (hz | hz)),hzr,hzM⟩
    · exact Or.inl (Or.inl ⟨hz,hzM⟩)
    · exact Or.inl (Or.inr ⟨hz,hzM⟩)
    · exact Or.inr (Or.inl ⟨hz,hzr⟩)
    · exact Or.inr (Or.inr ⟨hz,hzr⟩)
  · rw [awAvoidance, dite_eq_right hi]
    exact finite_empty.subset (fun _ hz => hz.1)

theorem countable_awInteriorStrings (q : ℝ) (a : Fin 4 → ℂ) :
    (awInteriorStrings q a).Countable :=
  countable_iUnion (fun j => countable_qPoleString q (a j))

theorem countable_awExteriorStrings (q : ℝ) (a : Fin 4 → ℂ) :
    (awExteriorStrings q a).Countable :=
  countable_iUnion (fun j => countable_qReciprocalString q (a j))

theorem finite_awInteriorStrings_above_norm {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (a : Fin 4 → ℂ) {r : ℝ} (hr : 0 < r) :
    {z ∈ insert 0 (awInteriorStrings q a) | r ≤ ‖z‖}.Finite := by
  refine (finite_iUnion fun j => finite_qPoleString_above_norm hq hq₁ (a j) hr).subset ?_
  intro z hz
  obtain ⟨hI,hrz⟩ := hz
  rcases hI with hzero | hzI
  · rw [hzero,norm_zero] at hrz
    exact False.elim (hr.not_ge hrz)
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hzI
    exact mem_iUnion.mpr ⟨j,hj,hrz⟩

theorem finite_awExteriorStrings_below_norm {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (a : Fin 4 → ℂ) (M : ℝ) : {z ∈ awExteriorStrings q a | ‖z‖ ≤ M}.Finite := by
  refine (finite_iUnion fun j => finite_qReciprocalString_below_norm hq hq₁ (a j) M).subset ?_
  intro z hz
  obtain ⟨j,hj⟩ := mem_iUnion.mp hz.1
  exact mem_iUnion.mpr ⟨j,hj,hz.2⟩

end KPZJT
