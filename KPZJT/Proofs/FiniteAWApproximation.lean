import KPZJT.Claims.Finite
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic
import KPZJT.Proofs.FinitePolynomial
import KPZJT.Proofs.FiniteAWIntegrability
import KPZJT.Proofs.FiniteUSW

open Set Filter
open scoped Topology

namespace KPZJT

private theorem qCollision_countable (q : ℝ) : (qCollision q).Countable := by
  unfold qCollision
  split_ifs
  · exact countable_singleton _
  · exact countable_range _

private theorem qCollision_zero_notmem (q : ℝ) : (0 : ℂ) ∉ qCollision q := by
  by_cases hq : q = 0
  · simp [qCollision, hq]
  · rw [qCollision, ite_eq_right hq]
    rintro ⟨n, hn⟩
    exact inv_ne_zero (pow_ne_zero n (Complex.ofReal_ne_zero.mpr hq)) hn

private theorem countable_pow_eq (n : ℕ) (hn : 0 < n) (c : ℂ) :
    {z : ℂ | z ^ n = c}.Countable := by
  have hP : (Polynomial.X ^ n - Polynomial.C c : Polynomial ℂ) ≠ 0 :=
    Polynomial.X_pow_sub_C_ne_zero hn c
  simpa only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] using (Polynomial.finite_setOfPred_isRoot hP).countable

private theorem countable_mul_pow_collision (q : ℝ) (a : ℂ) (n : ℕ) (hn : 0 < n) :
    {z : ℂ | a * z^n ∈ qCollision q}.Countable := by
  by_cases ha : a = 0
  · simp [ha, qCollision_zero_notmem]
  · have h := (qCollision_countable q).biUnion (t := fun c _ => {z : ℂ | z^n = c/a})
      (fun c _ => countable_pow_eq n hn (c/a))
    apply h.mono
    intro z hz
    refine Set.mem_iUnion.mpr ⟨a*z^n, Set.mem_iUnion.mpr ⟨hz, ?_⟩⟩
    exact (eq_div_iff ha).mpr (mul_comm _ _)

private theorem countable_div_pow_collision (q : ℝ) (a : ℂ) (n : ℕ) (hn : 0 < n) :
    {z : ℂ | a / z^n ∈ qCollision q}.Countable := by
  have h := (qCollision_countable q).biUnion (t := fun c _ => {z : ℂ | z^n = a/c})
    (fun c _ => countable_pow_eq n hn (a/c))
  apply h.mono
  intro z hz
  have hc : a / z^n ≠ 0 := by
    intro heq
    exact qCollision_zero_notmem q (heq ▸ hz)
  have hp : z^n ≠ 0 := fun heq => hc (by rw [heq, div_zero])
  refine Set.mem_iUnion.mpr ⟨a / z^n, Set.mem_iUnion.mpr ⟨hz, ?_⟩⟩
  exact (eq_div_iff hc).mpr (by rw [mul_comm, div_mul_cancel₀ _ hp])

private theorem exists_tilt_avoiding (q : ℝ) (right left : Finset ℂ) (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : ℂ, dist x z < ε ∧ x ≠ 0 ∧
      (∀ a ∈ right, a*x^2 ∉ qCollision q) ∧ (∀ a ∈ left, a/x^2 ∉ qCollision q) := by
  classical
  let B₁ := ⋃ a, ⋃ (_ : a ∈ right), {x : ℂ | a*x^2 ∈ qCollision q}
  let B₂ := ⋃ a, ⋃ (_ : a ∈ left), {x : ℂ | a/x^2 ∈ qCollision q}
  have hB₁ : B₁.Countable := right.finite_toSet.countable.biUnion
    (fun a _ => countable_mul_pow_collision q a 2 (by decide))
  have hB₂ : B₂.Countable := left.finite_toSet.countable.biUnion
    (fun a _ => countable_div_pow_collision q a 2 (by decide))
  let B := ({0} : Set ℂ) ∪ B₁ ∪ B₂
  have hB : B.Countable := (countable_singleton _).union hB₁ |>.union hB₂
  obtain ⟨x, hx, hclose⟩ := (hB.dense_compl ℂ).exists_mem_open Metric.isOpen_ball
    (Metric.nonempty_ball.mpr hε : (Metric.ball z ε).Nonempty)
  refine ⟨x, hclose, ?_, ?_, ?_⟩
  · intro heq
    exact hx (Or.inl (Or.inl heq))
  · intro a ha hbad
    exact hx (Or.inl (Or.inr (mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨ha, hbad⟩⟩)))
  · intro a ha hbad
    exact hx (Or.inr (mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨ha, hbad⟩⟩))

theorem awRegularTilts_approx {d : ℕ} (q : ℝ) (R : BoundaryRoots) (t : Fin (d+1) → ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t' : Fin (d+1) → ℂ, awRegularTilts q R t' ∧ ∀ i, dist (t' i) (t i) < ε := by
  classical
  let right : Finset ℂ := {(R.A : ℂ)^2, (R.B : ℂ)^2, (R.A : ℂ)*R.B}
  have rightData (x : ℂ) (h : ∀ a ∈ right, a*x^2 ∉ qCollision q) :
      (R.A : ℂ)^2*x^2 ∉ qCollision q ∧ (R.B : ℂ)^2*x^2 ∉ qCollision q ∧
        (R.A : ℂ)*R.B*x^2 ∉ qCollision q :=
    ⟨h _ (by simp [right]), h _ (by simp [right]), h _ (by simp [right])⟩
  induction d with
  | zero =>
    let left : Finset ℂ := {(R.C : ℂ)^2, (R.D : ℂ)^2, (R.C : ℂ)*R.D}
    obtain ⟨x, hclose, hx, hR, hL⟩ := exists_tilt_avoiding q right left (t 0) hε
    refine ⟨fun _ => x, ⟨fun _ => hx, fun i => Fin.elim0 i,
      hL _ (by simp [left]), hL _ (by simp [left]), hL _ (by simp [left]), fun _ => rightData x hR⟩,
      fun i => ?_⟩
    fin_cases i
    exact hclose
  | succ d ih =>
    obtain ⟨u, hu, hcloseU⟩ := ih (fun i => t i.castSucc)
    obtain ⟨hu₀, huStep, huC, huD, huCD, huRight⟩ := hu
    let left : Finset ℂ := {(u (Fin.last d))^2}
    obtain ⟨x, hcloseX, hx, hR, hL⟩ := exists_tilt_avoiding q right left (t (Fin.last (d+1))) hε
    have hzero : Fin.snoc (α := fun _ => ℂ) u x 0 = u 0 := by
      rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
    refine ⟨Fin.snoc u x, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using hx
      · simpa only [Fin.snoc_castSucc] using hu₀ j
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have hlast : (Fin.last d).succ = Fin.last (d+1) := Fin.ext rfl
        rw [Fin.snoc_castSucc, hlast, Fin.snoc_last]
        exact hL _ (by simp [left])
      · simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using huStep j
    · simpa only [hzero] using huC
    · simpa only [hzero] using huD
    · simpa only [hzero] using huCD
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using rightData x hR
      · simpa only [Fin.snoc_castSucc] using huRight j
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using hcloseX
      · simpa only [Fin.snoc_castSucc] using hcloseU j

private def scaledRootTuple (ρ : ℝ) (R : BoundaryRoots) : BoundaryRoots :=
  ⟨ρ*R.A, ρ*R.B, ρ*R.C, ρ*R.D⟩

theorem awRegularRoots_approx {q : ℝ} {R : BoundaryRoots} (hR : physicalRoots q R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 1-ε < ρ ∧
      physicalRoots q (scaledRootTuple ρ R) ∧ awRegularRoots q (scaledRootTuple ρ R) := by
  let A : Set ℂ := {z | (R.A : ℂ)^2*z^2 ∈ qCollision q}
  let C : Set ℂ := {z | (R.C : ℂ)^2*z^2 ∈ qCollision q}
  let AC : Set ℂ := {z | (R.A : ℂ)*R.C*z^2 ∈ qCollision q}
  let X : Set ℂ := {z | (R.A : ℂ)*R.B*R.C*R.D*z^4 ∈ qCollision q}
  have hA : A.Countable := countable_mul_pow_collision q ((R.A : ℂ)^2) 2 (by decide)
  have hC : C.Countable := countable_mul_pow_collision q ((R.C : ℂ)^2) 2 (by decide)
  have hAC : AC.Countable := countable_mul_pow_collision q ((R.A : ℂ)*R.C) 2 (by decide)
  have hX : X.Countable := countable_mul_pow_collision q ((R.A : ℂ)*R.B*R.C*R.D) 4 (by decide)
  let bad := Complex.ofReal ⁻¹' (A ∪ C ∪ AC ∪ X)
  have hbad : bad.Countable := (((hA.union hC).union hAC).union hX).preimage Complex.ofReal_injective
  obtain ⟨ρ, hρ, hρ'⟩ := (hbad.dense_compl ℝ).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (max_lt zero_lt_one (by linarith)) : (Ioo (max 0 (1-ε)) 1).Nonempty)
  have hρ0 : 0 < ρ := (le_max_left _ _).trans_lt hρ'.1
  have hρ1 : ρ < 1 := hρ'.2
  have hρε : 1-ε < ρ := (le_max_right _ _).trans_lt hρ'.1
  obtain ⟨hq, hq1, hA0, hC0, hB1, hB0, hD1, hD0⟩ := hR
  refine ⟨ρ, hρ0, hρ1, hρε, ?_, ?_⟩
  · exact ⟨hq, hq1, mul_nonneg hρ0.le hA0, mul_nonneg hρ0.le hC0,
      hB1.trans_le (by simpa only [one_mul, scaledRootTuple] using mul_le_mul_of_nonpos_right hρ1.le hB0),
      mul_nonpos_of_nonneg_of_nonpos hρ0.le hB0,
      hD1.trans_le (by simpa only [one_mul, scaledRootTuple] using mul_le_mul_of_nonpos_right hρ1.le hD0),
      mul_nonpos_of_nonneg_of_nonpos hρ0.le hD0⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro ha
      apply hρ
      refine Or.inl (Or.inl (Or.inl ?_))
      change (R.A : ℂ)^2*(ρ : ℂ)^2 ∈ qCollision q
      convert ha using 1
      simp only [scaledRootTuple, Complex.ofReal_mul]
      ring
    · intro hc
      apply hρ
      refine Or.inl (Or.inl (Or.inr ?_))
      change (R.C : ℂ)^2*(ρ : ℂ)^2 ∈ qCollision q
      convert hc using 1
      simp only [scaledRootTuple, Complex.ofReal_mul]
      ring
    · intro hac
      apply hρ
      refine Or.inl (Or.inr ?_)
      change (R.A : ℂ)*R.C*(ρ : ℂ)^2 ∈ qCollision q
      convert hac using 1
      simp only [scaledRootTuple, Complex.ofReal_mul]
      ring
    · intro hx
      apply hρ
      refine Or.inr ?_
      change (R.A : ℂ)*R.B*R.C*R.D*(ρ : ℂ)^4 ∈ qCollision q
      convert hx using 1
      simp only [scaledRootTuple, Complex.ofReal_mul]
      ring

private theorem awParameters_sequential_density {d : ℕ} {q : ℝ} {R : BoundaryRoots}
    (hR : physicalRoots q R) (t : Fin (d+1) → ℂ) :
    ∃ Rseq : ℕ → BoundaryRoots, ∃ tseq : ℕ → Fin (d+1) → ℂ,
      (∀ n, physicalRoots q (Rseq n) ∧ awRegularRoots q (Rseq n) ∧
        awRegularTilts q (Rseq n) (tseq n)) ∧
      Tendsto (fun n => (Rseq n).A) atTop (𝓝 R.A) ∧
      Tendsto (fun n => (Rseq n).B) atTop (𝓝 R.B) ∧
      Tendsto (fun n => (Rseq n).C) atTop (𝓝 R.C) ∧
      Tendsto (fun n => (Rseq n).D) atTop (𝓝 R.D) ∧ Tendsto tseq atTop (𝓝 t) := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose ρ _ hρ1 hρε hPhysical hRegular using fun n => awRegularRoots_approx hR (hε n)
  let Rseq (n : ℕ) := scaledRootTuple (ρ n) R
  choose tseq hTilts ht using fun n => awRegularTilts_approx q (Rseq n) t (hε n)
  have hρdiff : Tendsto (fun n => 1 - ρ n) atTop (𝓝 0) :=
    squeeze_zero (fun n => sub_nonneg.mpr (hρ1 n).le) (fun n => by linarith [hρε n]) hε0
  have hρ : Tendsto ρ atTop (𝓝 (1 : ℝ)) := by
    simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hρdiff
  have hA : Tendsto (fun n => (Rseq n).A) atTop (𝓝 R.A) := by
    change Tendsto (fun n => ρ n * R.A) atTop (𝓝 R.A)
    simpa only [one_mul] using hρ.mul (tendsto_const_nhds (x := R.A))
  have hB : Tendsto (fun n => (Rseq n).B) atTop (𝓝 R.B) := by
    change Tendsto (fun n => ρ n * R.B) atTop (𝓝 R.B)
    simpa only [one_mul] using hρ.mul (tendsto_const_nhds (x := R.B))
  have hC : Tendsto (fun n => (Rseq n).C) atTop (𝓝 R.C) := by
    change Tendsto (fun n => ρ n * R.C) atTop (𝓝 R.C)
    simpa only [one_mul] using hρ.mul (tendsto_const_nhds (x := R.C))
  have hD : Tendsto (fun n => (Rseq n).D) atTop (𝓝 R.D) := by
    change Tendsto (fun n => ρ n * R.D) atTop (𝓝 R.D)
    simpa only [one_mul] using hρ.mul (tendsto_const_nhds (x := R.D))
  exact ⟨Rseq, tseq, fun n => ⟨hPhysical n, hRegular n, hTilts n⟩, hA, hB, hC, hD,
    tendsto_pi_nhds.2 fun i => tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ => dist_nonneg) (fun n => (ht n i).le) hε0)⟩

private theorem stationaryOccupationTransform_tendsto {N d : ℕ} (k : Fin (d+1) → ℕ) {q : ℝ}
    {R : BoundaryRoots} (hR : physicalRoots q R) {Rseq : ℕ → BoundaryRoots}
    (hA : Tendsto (fun n => (Rseq n).A) atTop (𝓝 R.A))
    (hB : Tendsto (fun n => (Rseq n).B) atTop (𝓝 R.B))
    (hC : Tendsto (fun n => (Rseq n).C) atTop (𝓝 R.C))
    (hD : Tendsto (fun n => (Rseq n).D) atTop (𝓝 R.D))
    {t : Fin d → ℂ} {tseq : ℕ → Fin d → ℂ} (ht : Tendsto tseq atTop (𝓝 t)) :
    Tendsto (fun n => stationaryOccupationTransform (N := N) q (rootRates q (Rseq n)) k (tseq n))
      atTop (𝓝 (stationaryOccupationTransform (N := N) q (rootRates q R) k t)) := by
  let rates n := rootRates q (Rseq n)
  have hnα : (1+R.C)*(1+R.D) ≠ 0 :=
    (mul_pos (by linarith [hR.2.2.2.1]) (by linarith [hR.2.2.2.2.2.2.1])).ne'
  have hnβ : (1+R.A)*(1+R.B) ≠ 0 :=
    (mul_pos (by linarith [hR.2.2.1]) (by linarith [hR.2.2.2.2.1])).ne'
  have hα : Tendsto (fun n => (rates n).α) atTop (𝓝 (rootRates q R).α) :=
    tendsto_const_nhds.div ((tendsto_const_nhds.add hC).mul (tendsto_const_nhds.add hD)) hnα
  have hβ : Tendsto (fun n => (rates n).β) atTop (𝓝 (rootRates q R).β) :=
    tendsto_const_nhds.div ((tendsto_const_nhds.add hA).mul (tendsto_const_nhds.add hB)) hnβ
  have hγ : Tendsto (fun n => (rates n).γ) atTop (𝓝 (rootRates q R).γ) := (hC.neg.mul hD).mul hα
  have hδ : Tendsto (fun n => (rates n).δ) atTop (𝓝 (rootRates q R).δ) := (hA.neg.mul hB).mul hβ
  unfold stationaryOccupationTransform
  apply tendsto_finsetSum
  intro τ _
  refine (tendsto_asepMass_of_rates (rootRates_physical hR) hα hβ hγ hδ τ).mul ?_
  exact tendsto_finsetProd _ (fun i _ => ((tendsto_pi_nhds.mp ht) i).pow _)

private theorem AWCommonValue.eq_of_same_parameters {d : ℕ} {q : ℝ} {R : BoundaryRoots}
    {m : Fin (d+1) → ℕ} {t : Fin (d+1) → ℂ} {J K : ℂ}
    (hJ : AWCommonValue q R m t J) (hK : AWCommonValue q R m t K) : J = K := by
  obtain ⟨C, hC⟩ := hJ.1
  exact (hJ.2 C hC).2.symm.trans (hK.2 C hC).2

theorem awRemovableRatio_of_mainQContour (contours : MainQContourClaim) : AWRemovableRatioClaim := by
  intro N d hN p q R t hR
  constructor
  · obtain ⟨Rseq, tseq, hreg, hA, hB, hC, hD, ht⟩ := awParameters_sequential_density hR t
    choose J K hPair using fun n => contours hN p q (Rseq n) (tseq n) (hreg n).1 (hreg n).2.1 (hreg n).2.2
    exact ⟨Rseq, tseq, J, K, fun n => ⟨(hreg n).1, (hreg n).2.1, (hreg n).2.2,
      (hPair n).1, (hPair n).2.1⟩, hA, hB, hC, hD, ht⟩
  · intro Rseq tseq J K h
    obtain ⟨hreg, hA, hB, hC, hD, ht⟩ := h
    have heq (n : ℕ) : J n / K n =
        stationaryOccupationTransform (N := N) q (rootRates q (Rseq n)) p.k (tseq n) := by
      obtain ⟨hp, ha, hb, hj, hk⟩ := hreg n
      obtain ⟨J', K', hj', hk', _, hr, _⟩ := contours hN p q (Rseq n) (tseq n) hp ha hb
      rw [AWCommonValue.eq_of_same_parameters hj hj', AWCommonValue.eq_of_same_parameters hk hk', ← hr]
    simpa only [heq] using stationaryOccupationTransform_tendsto (N := N) p.k hR hA hB hC hD ht

theorem one_le_re_of_mem_qCollision {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {z : ℂ} (hz : z ∈ qCollision q) : 1 ≤ z.re := by
  rcases eq_or_lt_of_le hq with rfl | hq
  · have he : z = 1 := by simpa [qCollision] using hz
    simp [he]
  · rw [qCollision, ite_eq_right hq.ne'] at hz
    obtain ⟨n, rfl⟩ := hz
    change 1 ≤ (((q : ℂ)^n)⁻¹).re
    rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.ofReal_re]
    exact (one_le_inv₀ (pow_pos hq _)).mpr (pow_le_one₀ hq.le hq₁.le)

theorem awRegularTilts_one {q : ℝ} {R : BoundaryRoots}
    (hR : physicalRoots q R) (hreg : awRegularRoots q R) :
    awRegularTilts (d := 0) q R (fun _ => 1) := by
  have hB : (R.B : ℂ)^2 ∉ qCollision q := by
    intro hc
    have hb := one_le_re_of_mem_qCollision hR.1 hR.2.1 hc
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hb
    nlinarith [hR.2.2.2.2.1, hR.2.2.2.2.2.1]
  have hD : (R.D : ℂ)^2 ∉ qCollision q := by
    intro hc
    have hd := one_le_re_of_mem_qCollision hR.1 hR.2.1 hc
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hd
    nlinarith [hR.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2]
  have hAB : (R.A : ℂ)*R.B ∉ qCollision q := by
    intro hc
    have hh := one_le_re_of_mem_qCollision hR.1 hR.2.1 hc
    rw [← Complex.ofReal_mul, Complex.ofReal_re] at hh
    exact (not_lt_of_ge hh) ((mul_nonpos_of_nonneg_of_nonpos hR.2.2.1 hR.2.2.2.2.2.1).trans_lt zero_lt_one)
  have hCD : (R.C : ℂ)*R.D ∉ qCollision q := by
    intro hc
    have hh := one_le_re_of_mem_qCollision hR.1 hR.2.1 hc
    rw [← Complex.ofReal_mul, Complex.ofReal_re] at hh
    exact (not_lt_of_ge hh)
      ((mul_nonpos_of_nonneg_of_nonpos hR.2.2.2.1 hR.2.2.2.2.2.2.2).trans_lt zero_lt_one)
  refine ⟨fun _ => one_ne_zero, fun i => Fin.elim0 i, ?_, ?_, ?_, fun _ => ?_⟩
  · simpa only [one_pow, div_one] using hreg.2.1
  · simpa only [one_pow, div_one] using hD
  · simpa only [one_pow, div_one] using hCD
  · simpa only [one_pow, mul_one] using ⟨hreg.1, hB, hAB⟩

theorem mainQContour_of_scalarProduct
    (hexists : ∀ {d : ℕ} {q : ℝ} {R : BoundaryRoots} {t : Fin (d+1) → ℂ},
      physicalRoots q R → awRegularRoots q R → awRegularTilts q R t →
        ∃ C, AWAdmissible q R t C)
    (hvalue : ∀ {N d : ℕ}, 0 < N → ∀ (p : FinitePartition N (d+1))
      {q : ℝ} {R : BoundaryRoots} {t : Fin (d+1) → ℂ},
      physicalRoots q R → awRegularRoots q R → awRegularTilts q R t →
      ∀ C, AWAdmissible q R t C →
        awIntegral q R (blockSize p.k) t C =
          (1 - (q : ℂ))^N * uswMatrixElement N q R (blockSize p.k) t) :
    MainQContourClaim := by
  intro N d hN p q R t hR hroots htilts
  let one : FinitePartition N 1 :=
    ⟨![0,N], rfl, rfl, by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      fin_cases i
      exact hN⟩
  have hblock : blockSize one.k = fun _ => N := by
    funext i
    fin_cases i
    simp [one, blockSize]
  let D := uswMatrixElement (d := 1) N q R (fun _ => N) (fun _ => 1)
  let J := uswMatrixElement N q R (blockSize p.k) t
  let Q := (1 - (q : ℂ))^N
  have hQ : Q ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hR.2.1.ne).symm)
  have hsingle := awRegularTilts_one hR hroots
  obtain ⟨hD, hquot⟩ := uswResonant hN p q R t hR hroots.2.2.2
  refine ⟨Q*J, Q*D, ⟨hexists hR hroots htilts, fun C hC => ?_⟩,
    ⟨hexists hR hroots hsingle, fun C hC => ?_⟩, mul_ne_zero hQ hD, ?_, rfl⟩
  · exact ⟨hC.integrableOn_pulledBack hR.1 hR.2.1 _, hvalue hN p hR hroots htilts C hC⟩
  · refine ⟨hC.integrableOn_pulledBack hR.1 hR.2.1 _, ?_⟩
    simpa only [hblock] using hvalue hN one hR hroots hsingle C hC
  · rw [mul_div_mul_left _ _ hQ]
    exact hquot

end KPZJT
