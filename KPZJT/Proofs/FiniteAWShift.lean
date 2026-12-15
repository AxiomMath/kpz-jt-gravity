import KPZJT.Proofs.FiniteAWContinuation

open Set
open scoped BigOperators Topology Interval

namespace KPZJT

noncomputable def awQuartetShift (q : ℝ) (a : Fin 4 → ℂ) (n : ℕ) (j : Fin 4) : ℂ :=
  a j * (q : ℂ)^(if j = 0 then n else 0)

noncomputable def awShiftFactor (q : ℝ) (a : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  TauCeti.qPochhammer (a*z) (q : ℂ) n * TauCeti.qPochhammer (a/z) (q : ℂ) n

theorem awQuartetShift_regular {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) (a : Fin 4 → ℂ)
    (ha : awSeparatedQuartet q a) (n : ℕ) :
    awSeparatedQuartet q (awQuartetShift q a n) := by
  intro j k h
  obtain ⟨l,hl,he⟩ := (qPochhammer_eq_zero_iff_factor hq hq₁ _).mp
    ((qPochhammer_eq_zero_iff_mem_qCollision hq hq₁ _).mpr h)
  let m (i : Fin 4) := if i = 0 then n else 0
  have hpow : q ≠ 0 ∨ m j + m k + l = 0 := by
    by_cases hq₀ : q = 0
    · right
      by_contra! hn
      have hcast : (q : ℂ) = 0 := by simp [hq₀]
      have hz : (q : ℂ) ^ (m j + m k + l) = 0 := by rw [hcast,zero_pow hn]
      have hp : a j * a k * (q : ℂ) ^ (m j + m k + l) = 1 := by
        simp only [pow_add]
        convert he using 1
        unfold awQuartetShift m
        ring
      rw [hz,mul_zero] at hp
      exact zero_ne_one hp
    · exact Or.inl hq₀
  apply ha j k
  apply (qPochhammer_eq_zero_iff_mem_qCollision hq hq₁ _).mp
  apply (qPochhammer_eq_zero_iff_factor hq hq₁ _).mpr
  refine ⟨m j + m k + l,hpow,?_⟩
  simp only [pow_add]
  convert he using 1
  unfold awQuartetShift m
  ring

private theorem qPoleString_shift_subset {q : ℝ} (a : ℂ) (n : ℕ) :
    qPoleString q (a * (q : ℂ)^n) ⊆ insert 0 (qPoleString q a) := by
  by_cases hq : q = 0
  · subst q
    cases n <;> simp [qPoleString]
  intro z hz
  obtain ⟨j,_,rfl⟩ := qPoleString_mem_iff.mp hz
  exact Or.inr (qPoleString_mem_iff.mpr ⟨n+j,Or.inl hq,by rw [pow_add,mul_assoc]⟩)

theorem awQuartetShift_interior_subset (q : ℝ) (a : Fin 4 → ℂ) (n : ℕ) :
    insert 0 (awInteriorStrings q (awQuartetShift q a n)) ⊆ insert 0 (awInteriorStrings q a) := by
  intro z hz
  rcases hz with he | hi
  · exact Or.inl he
  obtain ⟨j,hj⟩ := mem_iUnion.mp hi
  rcases qPoleString_shift_subset (a j) _ hj with he | hi
  · exact Or.inl he
  · exact Or.inr (mem_iUnion.mpr ⟨j,hi⟩)

theorem awQuartetShift_exterior_subset (q : ℝ) (a : Fin 4 → ℂ) (n : ℕ) :
    awExteriorStrings q (awQuartetShift q a n) ⊆ awExteriorStrings q a := by
  refine iUnion_mono (fun j => image_mono ?_)
  intro z hz
  exact ⟨(qPoleString_shift_subset (a j) _ hz.1).resolve_left hz.2,hz.2⟩

theorem awShiftFactor_analyticAt (q : ℝ) (a : ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (awShiftFactor q a n) z := by
  unfold awShiftFactor TauCeti.qPochhammer
  have h₁ (u : ℂ) : AnalyticAt ℂ (fun x : ℂ => 1 - a*x*u) z := by fun_prop
  have h₂ (u : ℂ) : AnalyticAt ℂ (fun x : ℂ => 1 - a/x*u) z := by fun_prop
  have hprod (f : ℕ → ℂ → ℂ) (hf : ∀ k, AnalyticAt ℂ (f k) z) (s : Finset ℕ) :
      AnalyticAt ℂ (fun x => ∏ k ∈ s, f k x) z := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (analyticAt_const (v := (1 : ℂ)))
    | insert k s hk ih =>
      convert (hf k).mul ih using 1
      funext x
      simp only [Finset.prod_insert hk, Pi.mul_apply]
  exact (hprod _ (fun k => h₁ ((q : ℂ)^k)) _).mul (hprod _ (fun k => h₂ ((q : ℂ)^k)) _)

theorem awShiftFactor_meromorphicAt (q : ℝ) (a : ℂ) (n : ℕ) :
    MeromorphicAt (awShiftFactor q a n) 0 := by
  unfold awShiftFactor TauCeti.qPochhammer
  apply MeromorphicAt.fun_mul <;> apply MeromorphicAt.fun_prod <;> intro k hk <;> fun_prop

theorem awMomentWeight_shift {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) (a : Fin 4 → ℂ) (n : ℕ)
    (z : ℂ) (h₀ : z ≠ 0) (h₁ : z ∉ awInteriorStrings q a) (h₂ : z ∉ awExteriorStrings q a) :
    awMomentWeight (qPochhammer q) a (awShiftFactor q (a 0) n) z =
      awMomentWeight (qPochhammer q) (awQuartetShift q a n) (fun _ => 1) z := by
  let b := awQuartetShift q a n
  have hn₁ := qPochhammer_ne_zero_of_avoids_strings hq hq₁ h₀
    (a := a 0) (fun h => h₁ (mem_iUnion.mpr ⟨0,h⟩)) (fun h => h₂ (mem_iUnion.mpr ⟨0,h⟩))
  have hqnorm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq] using hq₁
  have hsplit (w : ℂ) :
      qPochhammer q w = TauCeti.qPochhammer w (q : ℂ) n * qPochhammer q (w * (q : ℂ)^n) := by
    simp only [qPochhammer_eq_qPochhammerInf hq hq₁]
    exact TauCeti.qPochhammerInf_eq_qPochhammer_mul hqnorm w n
  have hb₀ : b 0 = a 0 * (q : ℂ)^n := by simp [b,awQuartetShift]
  have hb₁ : b 1 = a 1 := by simp [b,awQuartetShift]
  have hb₂ : b 2 = a 2 := by simp [b,awQuartetShift]
  have hb₃ : b 3 = a 3 := by simp [b,awQuartetShift]
  have hF : awShiftFactor q (a 0) n z ≠ 0 := by
    unfold awShiftFactor
    exact mul_ne_zero (left_ne_zero_of_mul (hsplit (a 0*z) ▸ hn₁.1))
      (left_ne_zero_of_mul (hsplit (a 0/z) ▸ hn₁.2))
  have he₁ : qPochhammer q (a 0 * z) =
      TauCeti.qPochhammer (a 0*z) (q : ℂ) n * qPochhammer q (b 0*z) := by
    rw [hsplit (a 0*z),hb₀]
    ring_nf
  have he₂ : qPochhammer q (a 0 / z) =
      TauCeti.qPochhammer (a 0/z) (q : ℂ) n * qPochhammer q (b 0/z) := by
    rw [hsplit (a 0/z),hb₀,div_mul_eq_mul_div]
  have he : (z * ∏ j, qPochhammer q (a j*z) * qPochhammer q (a j/z)) =
      awShiftFactor q (a 0) n z *
        (z * ∏ j, qPochhammer q (b j*z) * qPochhammer q (b j/z)) := by
    simp only [Fin.prod_univ_four,he₁,he₂,hb₁,hb₂,hb₃,awShiftFactor]
    ring
  change _ = awMomentWeight (qPochhammer q) b (fun _ => 1) z
  simp only [awMomentWeight,he,one_mul]
  exact mul_div_mul_left _ _ hF

theorem awContinuedMoment_shift {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (a : Fin 4 → ℂ) (ha : awSeparatedQuartet q a) (n : ℕ) :
    awContinuedMoment q a (awShiftFactor q (a 0) n) =
      awContinuedMoment q (awQuartetShift q a n) (fun _ => 1) := by
  classical
  let hL := exists_aw_loop_of_quartet hq hq₁ a ha
  change awContinuedMoment q a (awShiftFactor q (a 0) n) = _
  conv_lhs => rw [awContinuedMoment, dite_eq_left hL]
  let L := hL.choose
  have hsep := hL.choose_spec
  have hd := separates_disjoint_strings hsep
  let b := awQuartetShift q a n
  have hsubI := awQuartetShift_interior_subset q a n
  have hsubE := awQuartetShift_exterior_subset q a n
  have hdisj : Disjoint L.trace (insert 0 (awInteriorStrings q b ∪ awExteriorStrings q b)) := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    apply Set.disjoint_left.mp hd hz
    rcases hz' with he | hi | he
    · exact Or.inl he
    · exact (hsubI (Or.inr hi)).elim Or.inl (fun h => Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (hsubE he))
  rw [awContinuedMoment_eq_curveIntegral hq hq₁ (awQuartetShift_regular hq hq₁ a ha n)
    (fun _ _ => analyticAt_const) (analyticAt_const.meromorphicAt)
    (.of_contDiffOn L.smooth.contDiffOn) L.closed hdisj
    (fun z hz => hsep.2.1 z (hsubI hz))
    (fun z hz => hsep.2.2 z (hsubE hz))]
  apply intervalIntegral.integral_congr
  intro θ hθ
  rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hθ
  have htrace : L.param θ ∈ L.trace := mem_image_of_mem _ hθ
  exact congrArg (deriv L.param θ • ·) (awMomentWeight_shift hq hq₁ a n _ (fun h =>
    Set.disjoint_left.mp hd htrace (Or.inl h))
    (fun h => Set.disjoint_left.mp hd htrace (Or.inr (Or.inl h)))
    (fun h => Set.disjoint_left.mp hd htrace (Or.inr (Or.inr h))))

end KPZJT
