import KPZJT.Proofs.FiniteAWContour
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

open Filter Set MeasureTheory
open scoped Topology BigOperators Interval

namespace KPZJT

private noncomputable def awPartialPochhammer (q : ℝ) (n : ℕ) (w : ℂ) : ℂ :=
  ∏ k ∈ Finset.range n, (1 - w * (q : ℂ)^k)

private theorem awPartialPochhammer_tendstoLocallyUniformly {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) :
    TendstoLocallyUniformlyOn (awPartialPochhammer q) (qPochhammer q) atTop univ := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mpr
  intro K _ hK
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  have hn : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq] using hq₁
  have hs := (summable_geometric_of_lt_one (norm_nonneg (q : ℂ)) hn).mul_left C
  have hp : HasProdUniformlyOn (fun (k : ℕ) (w : ℂ) => 1 - w * (q : ℂ)^k) (qPochhammer q) K := by
    simp_rw [sub_eq_add_neg]
    change HasProdUniformlyOn _ (fun w : ℂ => ∏' n : ℕ, (1 + -(w * (q : ℂ)^n))) K
    refine hs.hasProdUniformlyOn_nat_one_add hK (.of_forall fun n w hw => ?_)
      (fun n => by fun_prop)
    rw [norm_neg, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hC w hw) (pow_nonneg (norm_nonneg _) _)
  exact hp.tendstoUniformlyOn_finsetRange

private noncomputable def awFinitePoles (q : ℝ) (n : ℕ) (a : Fin 4 → ℂ) : Finset ℂ := by
  classical
  let p := (Finset.univ ×ˢ Finset.range n).image
    (fun v : Fin 4 × ℕ => a v.1 * (q : ℂ)^v.2)
  exact insert 0 (p ∪ p.image Inv.inv)

private theorem zero_mem_awFinitePoles (q : ℝ) (n : ℕ) (a : Fin 4 → ℂ) :
    0 ∈ awFinitePoles q n a := by simp [awFinitePoles]

private theorem mul_pow_mem_awFinitePoles {q : ℝ} {n : ℕ} (a : Fin 4 → ℂ) (j : Fin 4)
    {k : ℕ} (hk : k < n) : (a j * (q : ℂ)^k) ∈ awFinitePoles q n a := by
  classical
  exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl
    (Finset.mem_image.mpr ⟨(j,k), Finset.mk_mem_product (Finset.mem_univ _) (Finset.mem_range.mpr hk), rfl⟩)))

private theorem inv_mul_pow_mem_awFinitePoles {q : ℝ} {n : ℕ} (a : Fin 4 → ℂ) (j : Fin 4)
    {k : ℕ} (hk : k < n) : (a j * (q : ℂ)^k)⁻¹ ∈ awFinitePoles q n a := by
  classical
  exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
    ⟨_, Finset.mem_image.mpr
      ⟨(j,k), Finset.mk_mem_product (Finset.mem_univ _) (Finset.mem_range.mpr hk), rfl⟩, rfl⟩)))

private theorem awFinitePoles_subset {q : ℝ} {n : ℕ} {a : Fin 4 → ℂ} :
    (awFinitePoles q n a : Set ℂ) ⊆
      insert 0 (awInteriorStrings q a ∪ awExteriorStrings q a) := by
  classical
  intro z hz
  simp only [Finset.mem_coe, awFinitePoles, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at hz
  rcases hz with rfl | ⟨⟨j,k⟩, _, rfl⟩ | ⟨b, ⟨⟨j,k⟩, _, rfl⟩, rfl⟩
  · exact mem_insert _ _
  · by_cases h : q = 0 ∧ k ≠ 0
    · simp [h.1, h.2]
    · have hk : q ≠ 0 ∨ k = 0 :=
        or_iff_not_imp_left.mpr fun hq => not_not.mp fun hk => h ⟨not_not.mp hq, hk⟩
      exact Or.inr (Or.inl (mem_iUnion.mpr ⟨j, mul_pow_mem_qPoleString _ hk⟩))
  · by_cases h : (a j * (q : ℂ)^k) = 0
    · simp [h]
    · have hk : q ≠ 0 ∨ k = 0 := by
        by_cases hq : q = 0
        · exact Or.inr (by by_contra H; simp [hq, H] at h)
        · exact Or.inl hq
      exact Or.inr (Or.inr (mem_iUnion.mpr ⟨j, _, ⟨mul_pow_mem_qPoleString _ hk, h⟩, rfl⟩))

/-- The variable part of the four-parameter Askey–Wilson contour density. -/
noncomputable def awMomentWeight (P : ℂ → ℂ) (a : Fin 4 → ℂ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  (g z * (P (z^2) * P ((z^2)⁻¹))) /
    (z * ∏ j, P (a j * z) * P (a j / z))

private theorem awPartialWeight_meromorphicAt (q : ℝ) (n : ℕ) (a : Fin 4 → ℂ)
    (g : ℂ → ℂ) (z : ℂ) (hg : MeromorphicAt g z) :
    MeromorphicAt (awMomentWeight (awPartialPochhammer q n) a g) z := by
  have hP (f : ℂ → ℂ) (hf : MeromorphicAt f z) :
      MeromorphicAt (fun w => awPartialPochhammer q n (f w)) z := by
    unfold awPartialPochhammer
    apply MeromorphicAt.fun_prod
    intro k _
    exact (MeromorphicAt.const (1 : ℂ) z).fun_sub
      (hf.fun_mul (MeromorphicAt.const ((q : ℂ)^k) z))
  have hx : MeromorphicAt (fun w : ℂ => w) z := MeromorphicAt.id z
  unfold awMomentWeight
  have hnum : MeromorphicAt (fun w => g w *
      (awPartialPochhammer q n (w^2) * awPartialPochhammer q n (w^2)⁻¹)) z :=
    hg.fun_mul ((hP _ (hx.fun_pow 2)).fun_mul (hP _ (hx.fun_pow 2).fun_inv))
  have hden : MeromorphicAt (fun w => w *
      ∏ j, awPartialPochhammer q n (a j*w) * awPartialPochhammer q n (a j/w)) z := by
    refine hx.fun_mul (MeromorphicAt.fun_prod fun j _ => ?_)
    have hc := MeromorphicAt.const (a j) z
    exact (hP _ (hc.fun_mul hx)).fun_mul (hP _ (hc.fun_div hx))
  exact hnum.fun_div hden

private theorem awPartialWeight_differentiableAt {q : ℝ} {n : ℕ} {a : Fin 4 → ℂ}
    {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) (hz : z ∉ awFinitePoles q n a) :
    DifferentiableAt ℂ (awMomentWeight (awPartialPochhammer q n) a g) z := by
  have hz0 : z ≠ 0 := fun he => hz (he ▸ zero_mem_awFinitePoles q n a)
  have hP (f : ℂ → ℂ) (hf : DifferentiableAt ℂ f z) :
      DifferentiableAt ℂ (fun w => awPartialPochhammer q n (f w)) z := by
    unfold awPartialPochhammer
    exact DifferentiableAt.fun_finsetProd fun _ _ => by fun_prop
  have hx : DifferentiableAt ℂ (fun w : ℂ => w) z := differentiableAt_id
  have hN₁ (j : Fin 4) : awPartialPochhammer q n (a j * z) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k hk hzero => hz ?_
    have he : (a j * (q : ℂ)^k) * z = 1 := by
      rw [sub_eq_zero] at hzero
      linear_combination -hzero
    have hn : a j * (q : ℂ)^k ≠ 0 := by intro ha; simp [ha] at he
    rw [show z = (a j * (q : ℂ)^k)⁻¹ from by
      rw [← one_div]
      exact (eq_div_iff hn).2 (mul_comm z _ ▸ he)]
    exact inv_mul_pow_mem_awFinitePoles a j (Finset.mem_range.mp hk)
  have hN₂ (j : Fin 4) : awPartialPochhammer q n (a j / z) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k hk hzero => hz ?_
    rw [sub_eq_zero, div_mul_eq_mul_div, eq_comm, div_eq_iff hz0, one_mul] at hzero
    rw [← hzero]
    exact mul_pow_mem_awFinitePoles a j (Finset.mem_range.mp hk)
  unfold awMomentWeight
  apply DifferentiableAt.fun_div
  · apply hg.fun_mul
    exact (hP _ (hx.fun_pow 2)).fun_mul (hP _ ((hx.fun_pow 2).fun_inv (pow_ne_zero 2 hz0)))
  · refine hx.fun_mul (DifferentiableAt.fun_finsetProd fun j _ => ?_)
    have hc : DifferentiableAt ℂ (fun _ : ℂ => a j) z := by fun_prop
    exact (hP _ (hc.fun_mul hx)).fun_mul (hP _ (hc.fun_div hx hz0))
  · exact mul_ne_zero hz0 (Finset.prod_ne_zero_iff.mpr fun j _ => mul_ne_zero (hN₁ j) (hN₂ j))

theorem qPochhammer_ne_zero_of_avoids_strings {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {a z : ℂ} (hz : z ≠ 0) (hi : z ∉ qPoleString q a) (he : z ∉ qReciprocalString q a) :
    qPochhammer q (a * z) ≠ 0 ∧ qPochhammer q (a / z) ≠ 0 := by
  constructor
  · intro h
    obtain ⟨k, hk, hw⟩ := (qPochhammer_eq_zero_iff_factor hq hq₁ _).mp h
    have hprod : z * (a * (q : ℂ)^k) = 1 := by linear_combination hw
    have hb : a * (q : ℂ)^k ≠ 0 := by intro H; simp [H] at hprod
    have hz' : z = (a * (q : ℂ)^k)⁻¹ := by
      simpa only [one_div] using (eq_div_iff hb).2 hprod
    exact he ⟨_, ⟨mul_pow_mem_qPoleString _ hk, hb⟩, hz'.symm⟩
  · intro h
    obtain ⟨k, hk, hw⟩ := (qPochhammer_eq_zero_iff_factor hq hq₁ _).mp h
    rw [div_mul_eq_mul_div, div_eq_iff hz, one_mul] at hw
    exact hi (hw ▸ mul_pow_mem_qPoleString _ hk)

private theorem tendstoLocallyUniformlyOn_const_seq {f : ℂ → ℂ} {S : Set ℂ} :
    TendstoLocallyUniformlyOn (fun _ : ℕ => f) f atTop S :=
  (Metric.tendstoUniformlyOn_iff.mpr fun _ h => .of_forall fun _ _ _ => by simpa).tendstoLocallyUniformlyOn

private theorem tendstoLocallyUniformlyOn_finsetProd {ι : Type*} {F : ι → ℕ → ℂ → ℂ}
    {f : ι → ℂ → ℂ} {S : Set ℂ} (s : Finset ι)
    (hF : ∀ i ∈ s, TendstoLocallyUniformlyOn (F i) (f i) atTop S)
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    TendstoLocallyUniformlyOn (fun n z => ∏ i ∈ s, F i n z) (fun z => ∏ i ∈ s, f i z) atTop S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact tendstoLocallyUniformlyOn_const_seq
  | insert i s hi ih =>
    have hFin := ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))
      (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simp only [Finset.prod_insert hi]
    exact (hF i (Finset.mem_insert_self _ _)).fun_mul₀ hFin
      (hf i (Finset.mem_insert_self _ _))
      (continuousOn_finsetProd _ fun j hj => hf j (Finset.mem_insert_of_mem hj))

set_option maxHeartbeats 600000 in
private theorem awMomentWeight_converges {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (a : Fin 4 → ℂ) {g : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K) (hg : ContinuousOn g K)
    (hKp : Disjoint K (insert 0 (awInteriorStrings q a ∪ awExteriorStrings q a))) :
    TendstoUniformlyOn (fun n => awMomentWeight (awPartialPochhammer q n) a g)
      (awMomentWeight (qPochhammer q) a g) atTop K ∧
    ContinuousOn (awMomentWeight (qPochhammer q) a g) K := by
  have hp : Continuous (qPochhammer q) :=
    continuousOn_univ.mp (qPochhammer_analyticOnNhd hq hq₁).continuousOn
  have hpconv (f : ℂ → ℂ) (hf : ContinuousOn f K) :
      TendstoLocallyUniformlyOn (fun n z => awPartialPochhammer q n (f z))
        (fun z => qPochhammer q (f z)) atTop K :=
    (awPartialPochhammer_tendstoLocallyUniformly hq hq₁).comp f (mapsTo_univ _ _) hf
  have h₀ (z : ℂ) (hz : z ∈ K) : z ≠ 0 := fun he =>
    Set.disjoint_left.mp hKp hz (he ▸ mem_insert _ _)
  have hN (j : Fin 4) (z : ℂ) (hz : z ∈ K) :
      qPochhammer q (a j * z) ≠ 0 ∧ qPochhammer q (a j / z) ≠ 0 := by
    apply qPochhammer_ne_zero_of_avoids_strings hq hq₁ (h₀ z hz)
    · intro hi
      exact Set.disjoint_left.mp hKp hz (Or.inr (Or.inl (mem_iUnion.mpr ⟨j, hi⟩)))
    · intro he
      exact Set.disjoint_left.mp hKp hz (Or.inr (Or.inr (mem_iUnion.mpr ⟨j, he⟩)))
  have hx : ContinuousOn (fun z : ℂ => z) K := continuous_id.continuousOn
  have ha₁ (j : Fin 4) : ContinuousOn (fun z => a j * z) K :=
    continuousOn_const.fun_mul hx
  have ha₂ (j : Fin 4) : ContinuousOn (fun z => a j / z) K :=
    continuousOn_const.div₀ hx h₀
  let hn (n : ℕ) (z : ℂ) : ℂ :=
    g z * (awPartialPochhammer q n (z^2) * awPartialPochhammer q n (z^2)⁻¹)
  let nLim (z : ℂ) :=
    g z * (qPochhammer q (z^2) * qPochhammer q ((z^2)⁻¹))
  let hd (n : ℕ) (z : ℂ) :=
    z * ∏ j, awPartialPochhammer q n (a j * z) * awPartialPochhammer q n (a j / z)
  let dLim (z : ℂ) :=
    z * ∏ j, qPochhammer q (a j * z) * qPochhammer q (a j / z)
  have hx2 : ContinuousOn (fun z : ℂ => z^2) K := hx.fun_pow _
  have hxInv : ContinuousOn (fun z : ℂ => (z^2)⁻¹) K :=
    hx2.fun_inv₀ fun z h => pow_ne_zero _ (h₀ z h)
  have hnLim : ContinuousOn nLim K :=
    hg.fun_mul ((hp.comp_continuousOn hx2).fun_mul (hp.comp_continuousOn hxInv))
  have hnConv : TendstoLocallyUniformlyOn hn nLim atTop K :=
    tendstoLocallyUniformlyOn_const_seq.fun_mul₀
      ((hpconv _ hx2).fun_mul₀ (hpconv _ hxInv) (hp.comp_continuousOn hx2)
        (hp.comp_continuousOn hxInv))
      hg ((hp.comp_continuousOn hx2).fun_mul (hp.comp_continuousOn hxInv))
  have hPair (j : Fin 4) : ContinuousOn (fun z =>
      qPochhammer q (a j * z) * qPochhammer q (a j / z)) K :=
    (hp.comp_continuousOn (ha₁ j)).fun_mul (hp.comp_continuousOn (ha₂ j))
  have hProd : ContinuousOn (fun z => ∏ j,
      qPochhammer q (a j * z) * qPochhammer q (a j / z)) K :=
    continuousOn_finsetProd _ fun j _ => hPair j
  have hdLim : ContinuousOn dLim K := hx.fun_mul hProd
  have hdConv : TendstoLocallyUniformlyOn hd dLim atTop K :=
    tendstoLocallyUniformlyOn_const_seq.fun_mul₀
      (tendstoLocallyUniformlyOn_finsetProd _ (fun j _ =>
        (hpconv _ (ha₁ j)).fun_mul₀ (hpconv _ (ha₂ j)) (hp.comp_continuousOn (ha₁ j))
          (hp.comp_continuousOn (ha₂ j))) (fun j _ => hPair j))
      hx hProd
  have hden₀ (z : ℂ) (hz : z ∈ K) : dLim z ≠ 0 :=
    mul_ne_zero (h₀ z hz)
      (Finset.prod_ne_zero_iff.mpr fun j _ => mul_ne_zero (hN j z hz).1 (hN j z hz).2)
  exact ⟨(tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    (hnConv.fun_div₀ hdConv hnLim hdLim hden₀), hnLim.div₀ hdLim hden₀⟩

theorem AWAdmissible.trace_disjoint_poles {d : ℕ} {q : ℝ} {R : BoundaryRoots}
    {t : Fin (d+1) → ℂ} {C : AWFamily (d+1)} (h : AWAdmissible q R t C)
    (i : Fin (d+1)) (p : Fin i.val → ℝ) (hp : inUnitCube p) :
    Disjoint (awTrace C i p) (insert 0 (awInteriorStrings q (awQuartet R t C i p) ∪
      awExteriorStrings q (awQuartet R t C i p))) := by
  refine Set.disjoint_left.mpr fun z hz hzp => ?_
  obtain ⟨_, _, _, ⟨K, _, hK0, htrace⟩, _, δ, hδ, hsep⟩ := h
  rcases hzp with hz0 | hzp
  · exact hK0 (hz0 ▸ htrace i p hp hz)
  · exact hδ.not_ge (by simpa only [dist_self] using hsep i p hp z hz z (Or.inl hzp))

theorem continuousOn_awMomentWeight {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (a : Fin 4 → ℂ) {g : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K) (hg : ContinuousOn g K)
    (hpol : Disjoint K (insert 0 (awInteriorStrings q a ∪ awExteriorStrings q a))) :
    ContinuousOn (awMomentWeight (qPochhammer q) a g) K :=
  (awMomentWeight_converges hq hq₁ a hK hg hpol).2

theorem curveIntegrals_awMomentWeight_eq {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {a : Fin 4 → ℂ} {γ₁ γ₂ : ℝ → ℂ}
    (h₁ : TauCeti.IsPiecewiseC1On γ₁ 0 1) (h₂ : TauCeti.IsPiecewiseC1On γ₂ 0 1)
    (hclose₁ : γ₁ 0 = γ₁ 1) (hclose₂ : γ₂ 0 = γ₂ 1)
    (hpole₁ : Disjoint (γ₁ '' Icc 0 1)
      (insert 0 (awInteriorStrings q a ∪ awExteriorStrings q a)))
    (hpole₂ : Disjoint (γ₂ '' Icc 0 1)
      (insert 0 (awInteriorStrings q a ∪ awExteriorStrings q a)))
    (hwind : ∀ z ∈ insert 0 (awInteriorStrings q a ∪ awExteriorStrings q a),
      TauCeti.Contour.windingNumber γ₁ 0 1 z = TauCeti.Contour.windingNumber γ₂ 0 1 z)
    {g : ℂ → ℂ} (hg : ∀ z : ℂ, z ≠ 0 → AnalyticAt ℂ g z) (hgM : MeromorphicAt g 0) :
    (∫ θ in (0 : ℝ)..1, deriv γ₁ θ • awMomentWeight (qPochhammer q) a g (γ₁ θ)) =
      ∫ θ in (0 : ℝ)..1, deriv γ₂ θ • awMomentWeight (qPochhammer q) a g (γ₂ θ) := by
  have hd (n : ℕ) : DifferentiableOn ℂ
      (awMomentWeight (awPartialPochhammer q n) a g) ((awFinitePoles q n a : Set ℂ)ᶜ) := by
    intro z hz
    exact (awPartialWeight_differentiableAt
      (hg z (fun he => hz (he ▸ zero_mem_awFinitePoles q n a))).differentiableAt hz).differentiableWithinAt
  have hmer (n : ℕ) (z : ℂ) : MeromorphicAt (awMomentWeight (awPartialPochhammer q n) a g) z := by
    apply awPartialWeight_meromorphicAt
    by_cases hz : z = 0
    · exact hz.symm ▸ hgM
    · exact (hg z hz).meromorphicAt
  have hRes (n : ℕ) {γ : ℝ → ℂ} (hγ : TauCeti.IsPiecewiseC1On γ 0 1)
      (hclosed : γ 0 = γ 1) (hmiss : Disjoint (γ '' Icc 0 1) (awFinitePoles q n a : Set ℂ)) :
      (∫ θ in (0 : ℝ)..1, deriv γ θ • awMomentWeight (awPartialPochhammer q n) a g (γ θ)) =
        2 * (Real.pi : ℂ) * Complex.I *
          ∑ z ∈ awFinitePoles q n a, TauCeti.Contour.windingNumber γ 0 1 z *
            TauCeti.Contour.residue (awMomentWeight (awPartialPochhammer q n) a g) z :=
    TauCeti.Contour.classicalResidueTheorem_nullHomologous
      (U := univ) (S := awFinitePoles q n a) isOpen_univ
      (by simpa only [← compl_eq_univ_sdiff] using hd n) (fun z _ _ => hmer n z)
      hγ (fun _ _ => mem_univ _) hclosed
      (fun θ hθ hz => Set.disjoint_left.mp hmiss
        ⟨θ, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hθ, rfl⟩ hz)
      (TauCeti.Contour.isNullHomologous_univ _ _ _)
  have hEq (n : ℕ) :
      (∫ θ in (0 : ℝ)..1, deriv γ₁ θ • awMomentWeight (awPartialPochhammer q n) a g (γ₁ θ)) =
        ∫ θ in (0 : ℝ)..1, deriv γ₂ θ • awMomentWeight (awPartialPochhammer q n) a g (γ₂ θ) := by
    rw [hRes n h₁ hclose₁ (hpole₁.mono_right awFinitePoles_subset),
      hRes n h₂ hclose₂ (hpole₂.mono_right awFinitePoles_subset)]
    exact congrArg (fun x : ℂ => 2 * (Real.pi : ℂ) * Complex.I * x)
      (Finset.sum_congr rfl fun z hz => by rw [hwind z (awFinitePoles_subset hz)])
  have hLim {γ : ℝ → ℂ} (hγ : TauCeti.IsPiecewiseC1On γ 0 1)
      (hpol : Disjoint (γ '' Icc 0 1) (insert 0 (awInteriorStrings q a ∪ awExteriorStrings q a))) :
      Tendsto (fun n => ∫ θ in (0 : ℝ)..1, deriv γ θ •
        awMomentWeight (awPartialPochhammer q n) a g (γ θ)) atTop
        (𝓝 (∫ θ in (0 : ℝ)..1, deriv γ θ • awMomentWeight (qPochhammer q) a g (γ θ))) := by
    have hcon : ContinuousOn γ (Icc 0 1) := by
      simpa only [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hγ.continuousOn
    obtain ⟨hconv,hcont⟩ := awMomentWeight_converges hq hq₁ a
      (isCompact_Icc.image_of_continuousOn hcon) (fun z hz =>
        (hg z (fun he => Set.disjoint_left.mp hpol hz (he ▸ mem_insert _ _))).continuousAt.continuousWithinAt) hpol
    exact aw_curveIntegral_tendsto_of_uniformlyOn hγ
      (fun n => (hd n).continuousOn.mono (fun z hz hn =>
        Set.disjoint_left.mp hpol hz (awFinitePoles_subset hn))) hcont hconv
  exact tendsto_nhds_unique (hLim h₁ hpole₁) ((hLim h₂ hpole₂).congr fun n => (hEq n).symm)

theorem sliceIntegrals_awMomentWeight_eq {d₁ d₂ : ℕ} {q : ℝ} {R₁ R₂ : BoundaryRoots}
    {t₁ : Fin (d₁+1) → ℂ} {t₂ : Fin (d₂+1) → ℂ}
    {C₁ : AWFamily (d₁+1)} {C₂ : AWFamily (d₂+1)}
    (hq : 0 ≤ q) (hq₁ : q < 1)
    (h₁ : AWAdmissible q R₁ t₁ C₁) (h₂ : AWAdmissible q R₂ t₂ C₂)
    (i₁ : Fin (d₁+1)) (p₁ : Fin i₁.val → ℝ) (hp₁ : inUnitCube p₁)
    (i₂ : Fin (d₂+1)) (p₂ : Fin i₂.val → ℝ) (hp₂ : inUnitCube p₂)
    {a : Fin 4 → ℂ} (ha₁ : awQuartet R₁ t₁ C₁ i₁ p₁ = a) (ha₂ : awQuartet R₂ t₂ C₂ i₂ p₂ = a)
    {g : ℂ → ℂ} (hg : ∀ z : ℂ, z ≠ 0 → AnalyticAt ℂ g z) (hgM : MeromorphicAt g 0) :
    (∫ θ in Icc (0 : ℝ) 1, awDerivative C₁ i₁ p₁ θ *
        awMomentWeight (qPochhammer q) a g (C₁.γ i₁ p₁ θ)) =
      ∫ θ in Icc (0 : ℝ) 1, awDerivative C₂ i₂ p₂ θ *
        awMomentWeight (qPochhammer q) a g (C₂.γ i₂ p₂ θ) := by
  have hpole₁ := ha₁ ▸ h₁.trace_disjoint_poles i₁ p₁ hp₁
  have hpole₂ := ha₂ ▸ h₂.trace_disjoint_poles i₂ p₂ hp₂
  have hwind (z : ℂ) (hz : z ∈ insert 0 (awInteriorStrings q a ∪ awExteriorStrings q a)) :
      awWinding C₁ i₁ p₁ z = awWinding C₂ i₂ p₂ z := by
    obtain ⟨_, _, _, _, _, h₀₁, hI₁, hE₁⟩ := h₁.2.2.2.2.1 i₁ p₁ hp₁
    obtain ⟨_, _, _, _, _, h₀₂, hI₂, hE₂⟩ := h₂.2.2.2.2.1 i₂ p₂ hp₂
    rcases hz with rfl | hI | hE
    · exact h₀₁.trans h₀₂.symm
    · exact (hI₁ z (ha₁.symm ▸ hI)).trans (hI₂ z (ha₂.symm ▸ hI)).symm
    · exact (hE₁ z (ha₁.symm ▸ hE)).trans (hE₂ z (ha₂.symm ▸ hE)).symm
  rw [aw_sliceIntegral_eq_intervalIntegral C₁ i₁ p₁, aw_sliceIntegral_eq_intervalIntegral C₂ i₂ p₂]
  apply curveIntegrals_awMomentWeight_eq hq hq₁ (h₁.isPiecewiseC1On i₁ p₁ hp₁)
    (h₂.isPiecewiseC1On i₂ p₂ hp₂) (h₁.2.2.2.2.1 i₁ p₁ hp₁).2.1
    (h₂.2.2.2.2.1 i₂ p₂ hp₂).2.1 hpole₁ hpole₂ _ hg hgM
  intro z hz
  have he₁ : z ∉ awTrace C₁ i₁ p₁ := fun hm => Set.disjoint_left.mp hpole₁ hm hz
  have he₂ : z ∉ awTrace C₂ i₂ p₂ := fun hm => Set.disjoint_left.mp hpole₂ hm hz
  rw [← h₁.winding_eq_tauCeti i₁ p₁ hp₁ he₁, ← h₂.winding_eq_tauCeti i₂ p₂ hp₂ he₂]
  exact hwind z hz

end KPZJT
