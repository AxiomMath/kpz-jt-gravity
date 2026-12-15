import KPZJT.Defs.FiniteSanity
import KPZJT.Proofs.SpectralPairing
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace KPZJT

theorem qPochhammer_eq_zero_iff_factor {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (w : ℂ) : qPochhammer q w = 0 ↔
      ∃ n : ℕ, (q ≠ 0 ∨ n = 0) ∧ w * (q : ℂ)^n = 1 := by
  rcases hq.eq_or_lt with rfl | hq
  · simp [qPochhammer_tasep, sub_eq_zero]
    exact eq_comm
  · rw [(qPochhammer_product_and_zeros hq hq₁ w).2, qCollision, ite_eq_right hq.ne',
      mem_range]
    refine exists_congr fun n => ?_
    rw [and_iff_right (Or.inl hq.ne'), ← eq_comm,
      ← eq_div_iff (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hq.ne')), one_div]

theorem mul_pow_mem_qPoleString {q : ℝ} (a : ℂ) {n : ℕ} (hn : q ≠ 0 ∨ n = 0) :
    a * (q : ℂ)^n ∈ qPoleString q a := by
  by_cases hq : q = 0
  · simp [qPoleString, hq, hn.resolve_left (not_not.mpr hq)]
  · rw [qPoleString, ite_eq_right hq]
    exact mem_range_self n

def awEarlier {r : ℕ} (θ : Fin r → ℝ) (i : Fin r) : Fin i.val → ℝ :=
  fun j => θ ⟨j.val, j.isLt.trans i.isLt⟩

def awPoint {r : ℕ} (C : AWFamily r) (θ : Fin r → ℝ) (i : Fin r) : ℂ :=
  C.γ i (awEarlier θ i) (θ i)

private def awCube (r : ℕ) : Set (Fin r → ℝ) := {θ | inUnitCube θ}

private theorem awCube_eq_pi (r : ℕ) :
    awCube r = univ.pi (fun _ : Fin r => Icc (0 : ℝ) 1) := by
  simp [awCube, inUnitCube, Set.pi]

private theorem measurableSet_awCube (r : ℕ) : MeasurableSet (awCube r) := by
  rw [awCube_eq_pi]
  exact MeasurableSet.pi countable_univ fun _ _ => measurableSet_Icc

private theorem aw_cubeEarlier {r : ℕ} {θ : Fin r → ℝ}
    (hθ : θ ∈ awCube r) (i : Fin r) : inUnitCube (awEarlier θ i) :=
  fun j => hθ ⟨j.val, j.isLt.trans i.isLt⟩

noncomputable def awQuartetAt {d : ℕ} (R : BoundaryRoots) (t : Fin (d+1) → ℂ)
    (i : Fin (d+1)) (z : Fin (d+1) → ℂ) : Fin 4 → ℂ :=
  if h : i.val = 0 then
    ![(R.A : ℂ) * t i, (R.B : ℂ) * t i, (R.C : ℂ) / t i, (R.D : ℂ) / t i]
  else
    let j : Fin (d+1) := ⟨i.val - 1, by omega⟩
    ![(R.A : ℂ) * t i, (R.B : ℂ) * t i, (t j / t i) * z j, (t j / t i) / z j]

theorem awQuartetAt_awPoint {d : ℕ} (R : BoundaryRoots) (t : Fin (d+1) → ℂ)
    (C : AWFamily (d+1)) (i : Fin (d+1)) (θ : Fin (d+1) → ℝ) :
    awQuartetAt R t i (awPoint C θ) = awQuartet R t C i (awEarlier θ i) := by
  unfold awQuartetAt awQuartet
  split_ifs with h
  · rfl
  · simp only [div_mul_eq_mul_div, div_div]
    rfl

theorem continuousOn_awQuartetAt {d : ℕ} (R : BoundaryRoots) (t : Fin (d+1) → ℂ)
    (i : Fin (d+1)) (k : Fin 4) {S : Set (Fin (d+1) → ℂ)}
    (hz : ∀ z ∈ S, ∀ i, z i ≠ 0) :
    ContinuousOn (fun z => awQuartetAt R t i z k) S := by
  unfold awQuartetAt
  split_ifs
  · exact continuousOn_const
  · fin_cases k
    · exact continuousOn_const
    · exact continuousOn_const
    · exact continuousOn_const.mul (continuous_apply _).continuousOn
    · exact continuousOn_const.div (continuous_apply _).continuousOn fun z hz' => hz z hz' _

private theorem qPochhammer_ne_zero_on_closure_of_separation
    {X : Type*} [TopologicalSpace X] {S : Set X} {a v : X → ℂ} {δ q : ℝ}
    (hq : 0 ≤ q) (hq₁ : q < 1) (hδ : 0 < δ)
    (ha : ContinuousOn a (closure S)) (hv : ContinuousOn v (closure S))
    (hv₀ : ∀ x ∈ closure S, v x ≠ 0)
    (hInterior : ∀ x ∈ S, ∀ b ∈ qPoleString q (a x), δ ≤ dist (v x) b)
    (hExterior : ∀ x ∈ S, ∀ b ∈ qReciprocalString q (a x), δ ≤ dist (v x) b)
    (x : X) (hx : x ∈ closure S) :
    qPochhammer q (a x * v x) ≠ 0 ∧ qPochhammer q (a x / v x) ≠ 0 := by
  constructor
  · intro h
    obtain ⟨n, hn, hroot⟩ := (qPochhammer_eq_zero_iff_factor hq hq₁ _).1 h
    let b (y : X) := a y * (q : ℂ)^n
    have hb : ContinuousOn b (closure S) := ha.mul continuousOn_const
    have hprod : v x * b x = 1 := by
      calc
        _ = (a x * v x) * (q : ℂ)^n := by dsimp [b]; ring
        _ = 1 := hroot
    have hSep (y : X) (hy : y ∈ S) : δ * ‖b y‖ ≤ ‖v y * b y - 1‖ := by
      by_cases hz : b y = 0
      · simp [hz]
      have hmem : (b y)⁻¹ ∈ qReciprocalString q (a y) :=
        ⟨b y, ⟨mul_pow_mem_qPoleString _ hn, hz⟩, rfl⟩
      calc
        _ ≤ dist (v y) ((b y)⁻¹) * ‖b y‖ :=
          mul_le_mul_of_nonneg_right (hExterior y hy _ hmem) (norm_nonneg _)
        _ = _ := by rw [dist_eq_norm, ← norm_mul, sub_mul, inv_mul_cancel₀ hz]
    have hc : δ * ‖b x‖ ≤ ‖v x * b x - 1‖ :=
      le_on_closure hSep (continuousOn_const.mul hb.norm) ((hv.mul hb).sub continuousOn_const).norm hx
    have hbx : b x ≠ 0 := by intro hb₀; simp [hb₀] at hprod
    rw [hprod, sub_self, norm_zero] at hc
    exact (mul_pos hδ (norm_pos_iff.mpr hbx)).not_ge hc
  · intro h
    obtain ⟨n, hn, hroot⟩ := (qPochhammer_eq_zero_iff_factor hq hq₁ _).1 h
    have hroot' : a x * (q : ℂ)^n = v x := by
      rwa [div_mul_eq_mul_div, div_eq_iff (hv₀ x hx), one_mul] at hroot
    have hc : δ ≤ dist (v x) (a x * (q : ℂ)^n) :=
      le_on_closure (fun y hy => hInterior y hy _ (mul_pow_mem_qPoleString _ hn))
        continuousOn_const (continuous_dist.comp_continuousOn
          (hv.prodMk (ha.mul continuousOn_const))) hx
    exact hδ.not_ge (by simpa [hroot'] using hc)

set_option maxHeartbeats 400000 in
private theorem awIntegrand_continuousOn_configuration {d : ℕ} {q : ℝ}
    (hq : 0 ≤ q) (hq₁ : q < 1) (R : BoundaryRoots) (m : Fin (d+1) → ℕ)
    (t : Fin (d+1) → ℂ)
    {S : Set (Fin (d+1) → ℂ)} (hz : ∀ z ∈ S, ∀ i, z i ≠ 0)
    (hreg : ∀ z ∈ S, ∀ i j,
      qPochhammer q (awQuartetAt R t i z j * z i) ≠ 0 ∧
      qPochhammer q (awQuartetAt R t i z j / z i) ≠ 0) :
    ContinuousOn (awIntegrand q R m t) S := by
  have hp : Continuous (qPochhammer q) :=
    continuousOn_univ.mp (qPochhammer_analyticOnNhd hq hq₁).continuousOn
  have he (i : Fin (d+1)) : ContinuousOn (fun z : Fin (d+1) → ℂ => z i) S :=
    (continuous_apply i).continuousOn
  have hψ (a b : ℂ) (i : Fin (d+1))
      (ha₁ : ∀ z ∈ S, qPochhammer q (a*z i) ≠ 0)
      (ha₂ : ∀ z ∈ S, qPochhammer q (a/z i) ≠ 0)
      (hb₁ : ∀ z ∈ S, qPochhammer q (b*z i) ≠ 0)
      (hb₂ : ∀ z ∈ S, qPochhammer q (b/z i) ≠ 0) :
      ContinuousOn (fun z => awPsi q a b (z i)) S := by
    unfold awPsi
    apply ContinuousOn.div₀
    · exact continuousOn_const
    · apply ContinuousOn.fun_mul
      · apply ContinuousOn.fun_mul
        · apply ContinuousOn.fun_mul
          · exact hp.comp_continuousOn ((continuousOn_const (c := a)).mul (he i))
          · exact hp.comp_continuousOn ((continuousOn_const (c := a)).div (he i) (fun z h => hz z h i))
        · exact hp.comp_continuousOn ((continuousOn_const (c := b)).mul (he i))
      · exact hp.comp_continuousOn ((continuousOn_const (c := b)).div (he i) (fun z h => hz z h i))
    · exact fun z h => mul_ne_zero
        (mul_ne_zero (mul_ne_zero (ha₁ z h) (ha₂ z h)) (hb₁ z h)) (hb₂ z h)
  have hleft : ContinuousOn (fun z => awPsi q ((R.C : ℂ) / t 0) ((R.D : ℂ) / t 0) (z 0)) S := by
    refine hψ _ _ _ (fun z h => ?_) (fun z h => ?_) (fun z h => ?_) (fun z h => ?_)
    · exact (hreg z h 0 2).1
    · exact (hreg z h 0 2).2
    · exact (hreg z h 0 3).1
    · exact (hreg z h 0 3).2
  have hright : ContinuousOn (fun z =>
      awPsi q ((R.A : ℂ)*t (Fin.last d)) ((R.B : ℂ)*t (Fin.last d)) (z (Fin.last d))) S := by
    have hA (z : Fin (d+1) → ℂ) : awQuartetAt R t (Fin.last d) z 0 =
        (R.A : ℂ) * t (Fin.last d) := by unfold awQuartetAt; split <;> rfl
    have hB (z : Fin (d+1) → ℂ) : awQuartetAt R t (Fin.last d) z 1 =
        (R.B : ℂ) * t (Fin.last d) := by unfold awQuartetAt; split <;> rfl
    refine hψ _ _ _ (fun z h => ?_) (fun z h => ?_) (fun z h => ?_) (fun z h => ?_)
    · simpa only [hA] using (hreg z h (Fin.last d) 0).1
    · simpa only [hA] using (hreg z h (Fin.last d) 0).2
    · simpa only [hB] using (hreg z h (Fin.last d) 1).1
    · simpa only [hB] using (hreg z h (Fin.last d) 1).2
  have hvertex (i : Fin d) :
      ContinuousOn (fun z => awVertex q (t i.castSucc / t i.succ) (z i.castSucc) (z i.succ)) S := by
    have hl (z : Fin (d+1) → ℂ) :
        awQuartetAt R t i.succ z 2 = (t i.castSucc / t i.succ) * z i.castSucc := by
      unfold awQuartetAt
      rw [dite_eq_right (by simp)]
      rfl
    have hr (z : Fin (d+1) → ℂ) :
        awQuartetAt R t i.succ z 3 = (t i.castSucc / t i.succ) / z i.castSucc := by
      unfold awQuartetAt
      rw [dite_eq_right (by simp)]
      rfl
    let f := fun z : Fin (d+1) → ℂ => (t i.castSucc / t i.succ) * z i.castSucc
    let g := fun z : Fin (d+1) → ℂ => (t i.castSucc / t i.succ) / z i.castSucc
    have hf : ContinuousOn f S := continuousOn_const.mul (he i.castSucc)
    have hg : ContinuousOn g S := continuousOn_const.div (he i.castSucc) (fun z h => hz z h _)
    unfold awVertex
    apply ContinuousOn.div₀
    · exact continuousOn_const
    · apply ContinuousOn.fun_mul
      · apply ContinuousOn.fun_mul
        · apply ContinuousOn.fun_mul
          · exact hp.comp_continuousOn (hf.mul (he i.succ))
          · exact hp.comp_continuousOn (hf.div (he i.succ) (fun z h => hz z h _))
        · exact hp.comp_continuousOn (hg.mul (he i.succ))
      · exact hp.comp_continuousOn (hg.div (he i.succ) (fun z h => hz z h _))
    · intro z h
      obtain ⟨ha, hb⟩ := hreg z h i.succ 2
      obtain ⟨hc, hd⟩ := hreg z h i.succ 3
      rw [hl] at ha hb
      rw [hr] at hc hd
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd
  have hρ (i : Fin (d+1)) : ContinuousOn (fun z => awRho q (z i)) S := by
    unfold awRho
    apply ContinuousOn.div₀
    · apply (continuousOn_const.mul (hp.comp_continuousOn ((he i).pow 2))).mul
      exact hp.comp_continuousOn (((he i).pow 2).inv₀ fun z h => pow_ne_zero _ (hz z h i))
    · exact continuousOn_const.mul (he i)
    · intro z h
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (hz z h i)
  have hEigen (i : Fin (d+1)) : ContinuousOn (fun z => awEigenvalue (t i) (z i) ^ m i) S := by
    unfold awEigenvalue
    exact ((continuousOn_const.add (continuousOn_const.mul (he i))).mul
      (continuousOn_const.add (continuousOn_const.div (he i) (fun z h => hz z h i)))).pow _
  unfold awIntegrand
  apply ContinuousOn.fun_mul
  · apply ContinuousOn.fun_mul
    · exact (continuousOn_const.mul hleft).mul (continuousOn_finsetProd _ fun i _ => hvertex i)
    · exact hright
  · exact continuousOn_finsetProd _ fun i _ => (hEigen i).mul (hρ i)

noncomputable def awConfigurations {d : ℕ} (C : AWFamily (d+1)) : Set (Fin (d+1) → ℂ) :=
  closure (awPoint C '' {θ | inUnitCube θ})

theorem awPoint_mem_awConfigurations {d : ℕ} (C : AWFamily (d+1)) (θ : Fin (d+1) → ℝ)
    (hθ : inUnitCube θ) : awPoint C θ ∈ awConfigurations C := subset_closure ⟨θ,hθ,rfl⟩

theorem AWAdmissible.configurations {d : ℕ} {q : ℝ} {R : BoundaryRoots}
    {t : Fin (d+1) → ℂ} {C : AWFamily (d+1)} (h : AWAdmissible q R t C)
    (hq : 0 ≤ q) (hq₁ : q < 1) :
    IsCompact (awConfigurations C) ∧
      (∀ z ∈ awConfigurations C, ∀ i, z i ≠ 0) ∧
      (∀ z ∈ awConfigurations C, ∀ i j,
        qPochhammer q (awQuartetAt R t i z j * z i) ≠ 0 ∧
          qPochhammer q (awQuartetAt R t i z j / z i) ≠ 0) := by
  let S := awPoint C '' awCube (d+1)
  change IsCompact (closure S) ∧ (∀ z ∈ closure S, _) ∧ _
  obtain ⟨_, _, _, ⟨K, hK, hK₀, hKTrace⟩, _, δ, hδ, hSep⟩ := h
  have hSK : S ⊆ univ.pi (fun _ => K) := by
    rintro z ⟨θ, hθ, rfl⟩ i _
    exact hKTrace i _ (aw_cubeEarlier hθ i) ⟨θ i, hθ i, rfl⟩
  have hKS : closure S ⊆ univ.pi (fun _ => K) :=
    closure_minimal hSK (isCompact_univ_pi (fun _ => hK)).isClosed
  have hz (z : Fin (d+1) → ℂ) (hz : z ∈ closure S) (i : Fin (d+1)) : z i ≠ 0 :=
    fun hi => hK₀ (hi ▸ hKS hz i (mem_univ i))
  have hcomp : IsCompact (closure S) :=
    (isCompact_univ_pi (fun _ => hK)).of_isClosed_subset isClosed_closure hKS
  have hreg (z : Fin (d+1) → ℂ) (hz' : z ∈ closure S) (i : Fin (d+1)) (j : Fin 4) :
      qPochhammer q (awQuartetAt R t i z j * z i) ≠ 0 ∧
      qPochhammer q (awQuartetAt R t i z j / z i) ≠ 0 := by
    apply qPochhammer_ne_zero_on_closure_of_separation hq hq₁ hδ
      (continuousOn_awQuartetAt R t i j hz) (continuous_apply i).continuousOn (fun _ h => hz _ h i)
      _ _ z hz'
    · rintro _ ⟨θ, hθ, rfl⟩ b hb
      rw [awQuartetAt_awPoint] at hb
      exact hSep i _ (aw_cubeEarlier hθ i) _ ⟨θ i, hθ i, rfl⟩ _
        (Or.inl (Or.inl (mem_iUnion.mpr ⟨j, hb⟩)))
    · rintro _ ⟨θ, hθ, rfl⟩ b hb
      rw [awQuartetAt_awPoint] at hb
      exact hSep i _ (aw_cubeEarlier hθ i) _ ⟨θ i, hθ i, rfl⟩ _
        (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hb⟩)))
  exact ⟨hcomp,hz,hreg⟩

private theorem awIntegrand_bounded_on_traces {d : ℕ} {q : ℝ} {R : BoundaryRoots}
    {t : Fin (d+1) → ℂ} {C : AWFamily (d+1)} (h : AWAdmissible q R t C)
    (hq : 0 ≤ q) (hq₁ : q < 1) (m : Fin (d+1) → ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ θ, inUnitCube θ → ‖awIntegrand q R m t (awPoint C θ)‖ ≤ B := by
  obtain ⟨hcomp, hz, hreg⟩ := h.configurations hq hq₁
  obtain ⟨B, hB⟩ := (hcomp.image_of_continuousOn
    (awIntegrand_continuousOn_configuration hq hq₁ R m t hz hreg)).isBounded.exists_norm_le
  exact ⟨max B 0, le_max_right _ _, fun θ hθ =>
    (hB _ ⟨_, awPoint_mem_awConfigurations C θ hθ, rfl⟩).trans (le_max_left _ _)⟩

private noncomputable def awIntervalMeasure : Measure ℝ := volume.restrict (Icc 0 1)

private instance : IsFiniteMeasure awIntervalMeasure := by
  unfold awIntervalMeasure
  infer_instance

private theorem awCube_measure (r : ℕ) :
    (volume : Measure (Fin r → ℝ)).restrict (awCube r) =
      Measure.pi (fun _ : Fin r => awIntervalMeasure) := by
  rw [awCube_eq_pi, volume_pi, Measure.restrict_pi_pi]
  rfl

private theorem awDerivative_integrableOn {d : ℕ} {q : ℝ} {R : BoundaryRoots}
    {t : Fin (d+1) → ℂ} {C : AWFamily (d+1)} (h : AWAdmissible q R t C)
    (i : Fin (d+1)) (p : Fin i.val → ℝ) (hp : inUnitCube p) :
    IntegrableOn (awDerivative C i p) (Icc (0 : ℝ) 1) := by
  classical
  unfold awDerivative
  apply integrable_finsetSum
  intro j _
  let a := C.knots i j.castSucc
  let b := C.knots i j.succ
  have hab : a < b := C.knot_order i Fin.castSucc_lt_succ
  have hct := ((h.2.2.2.2.1 i p hp).2.2.2.1 j).continuousOn_derivWithin
    (uniqueDiffOn_Icc hab) (by norm_num)
  have hh : IntegrableOn (derivWithin (C.γ i p) (Icc a b)) (Icc a b) :=
    hct.integrableOn_compact isCompact_Icc
  have hind : Integrable ((Ioo a b).indicator (derivWithin (C.γ i p) (Icc a b))) :=
    (integrable_indicator_iff measurableSet_Ioo).2 (hh.mono_set Ioo_subset_Icc_self)
  apply (hind.integrableOn (s := Icc 0 1)).congr
  exact Eventually.of_forall fun x => by
    change (Ioo a b).indicator (derivWithin (C.γ i p) (Icc a b)) x =
      if x ∈ Ioo a b then derivWithin (C.γ i p) (Icc a b) x else 0
    by_cases hx : x ∈ Ioo a b
    · rw [indicator_of_mem hx, ite_eq_left hx]
    · rw [indicator_of_notMem hx, ite_eq_right hx]

private theorem awSlice_measurable {r : ℕ} (i : Fin r) :
    Measurable (fun θ : Fin r → ℝ => (awEarlier θ i, θ i)) :=
  (measurable_pi_iff.mpr fun _ => measurable_pi_apply _).prodMk (measurable_pi_apply _)

private theorem awSlice_extend {r : ℕ} {E : Type*} [MeasurableSpace E] [Nonempty E]
    {i : Fin r} (f : (Fin i.val → ℝ) → ℝ → E)
    (hf : Measurable (fun v : {v : (Fin i.val → ℝ) × ℝ // inUnitCube v.1 ∧ v.2 ∈ Icc 0 1} =>
      f v.val.1 v.val.2)) :
    ∃ g : (Fin i.val → ℝ) × ℝ → E, Measurable g ∧
      ∀ p, inUnitCube p → ∀ x ∈ Icc (0 : ℝ) 1, g (p,x) = f p x := by
  have hs : MeasurableSet {v : (Fin i.val → ℝ) × ℝ | inUnitCube v.1 ∧ v.2 ∈ Icc 0 1} :=
    (measurableSet_awCube i.val).prod measurableSet_Icc
  obtain ⟨g, hg, he⟩ := (MeasurableEmbedding.subtype_coe hs).exists_measurable_extend hf
    (fun _ => inferInstance)
  exact ⟨g, hg, fun p hp x hx => congrFun he ⟨(p,x), hp,hx⟩⟩

theorem AWAdmissible.aemeasurable_point {d : ℕ} {q : ℝ} {R : BoundaryRoots}
    {t : Fin (d+1) → ℂ} {C : AWFamily (d+1)} (h : AWAdmissible q R t C) (i : Fin (d+1)) :
    AEMeasurable (fun θ => awPoint C θ i)
      ((volume : Measure (Fin (d+1) → ℝ)).restrict {θ | inUnitCube θ}) := by
  obtain ⟨Z,hZ,he⟩ := awSlice_extend (C.γ i) (h.1 i)
  apply (hZ.comp (awSlice_measurable i)).aemeasurable.congr
  exact ae_restrict_of_forall_mem (measurableSet_awCube _) (fun θ hθ =>
    he (awEarlier θ i) (aw_cubeEarlier hθ i) (θ i) (hθ i))

private theorem awSlice_product_integrable (r : ℕ)
    (g : (i : Fin r) → ((Fin i.val → ℝ) × ℝ) → ℂ)
    (hg : ∀ i, Measurable (g i)) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ i p, inUnitCube p →
      Integrable (fun x => g i (p,x)) awIntervalMeasure ∧
      (∫ x, ‖g i (p,x)‖ ∂awIntervalMeasure) ≤ M) :
    Integrable (fun θ : Fin r → ℝ => ∏ i, ‖g i (awEarlier θ i, θ i)‖)
      (Measure.pi (fun _ : Fin r => awIntervalMeasure)) := by
  induction r with
  | zero => simp
  | succ n ih =>
    let pref (p : Fin n → ℝ) : ℝ := ∏ i : Fin n, ‖g i.castSucc (awEarlier p i, p i)‖
    have hPrefNonneg (p : Fin n → ℝ) : 0 ≤ pref p :=
      Finset.prod_nonneg fun _ _ => norm_nonneg _
    have hp : Integrable pref (Measure.pi (fun _ : Fin n => awIntervalMeasure)) :=
      ih (fun i => g i.castSucc) (fun i => hg i.castSucc) (fun i => h i.castSucc)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)
    let F (u : ℝ × (Fin n → ℝ)) := pref u.2 * ‖g (Fin.last n) (u.2,u.1)‖
    have hF : Measurable F := by
      unfold F pref
      exact ((Finset.measurable_prod _ fun i _ => ((hg i.castSucc).comp
        (awSlice_measurable i)).norm).comp measurable_snd).mul
        (((hg (Fin.last n)).comp (measurable_snd.prodMk measurable_fst)).norm)
    have hCube : ∀ᵐ p ∂(Measure.pi (fun _ : Fin n => awIntervalMeasure)), inUnitCube p := by
      rw [← awCube_measure]
      exact ae_restrict_mem (measurableSet_awCube n)
    have hFin : Integrable F (awIntervalMeasure.prod (Measure.pi (fun _ : Fin n => awIntervalMeasure))) := by
      apply (integrable_prod_iff' hF.aestronglyMeasurable).mpr
      constructor
      · filter_upwards [hCube] with p hp'
        exact (h (Fin.last n) p hp').1.norm.const_mul (pref p)
      · have hmeas : AEStronglyMeasurable (fun p => ∫ x, ‖F (x,p)‖ ∂awIntervalMeasure)
            (Measure.pi fun _ : Fin n => awIntervalMeasure) :=
          ((hF.comp measurable_swap).norm.aestronglyMeasurable.integral_prod_right')
        apply (hp.const_mul M).mono hmeas
        filter_upwards [hCube] with p hp'
        have hval : (∫ x, ‖F (x, p)‖ ∂awIntervalMeasure) =
            pref p * ∫ x, ‖g (Fin.last n) (p,x)‖ ∂awIntervalMeasure := by
          simp only [F, norm_mul, Real.norm_of_nonneg (hPrefNonneg p), norm_norm, integral_const_mul]
        rw [hval, Real.norm_of_nonneg (mul_nonneg (hPrefNonneg p)
          (integral_nonneg (fun x => norm_nonneg (g (Fin.last n) (p,x))))),
          Real.norm_of_nonneg (mul_nonneg hM (hPrefNonneg p)), mul_comm M]
        exact mul_le_mul_of_nonneg_left (h (Fin.last n) p hp').2 (hPrefNonneg p)
    have he : MeasurePreserving e (Measure.pi (fun _ : Fin (n+1) => awIntervalMeasure))
        (awIntervalMeasure.prod (Measure.pi (fun _ : Fin n => awIntervalMeasure))) :=
      measurePreserving_piFinSuccAbove (fun _ => awIntervalMeasure) (Fin.last n)
    have hEq : (fun θ : Fin (n+1) → ℝ => ∏ i, ‖g i (awEarlier θ i, θ i)‖) = F ∘ e := by
      funext θ
      rw [Fin.prod_univ_castSucc]
      have hrem : (Fin.last n).removeNth θ = awEarlier θ (Fin.last n) := by
        funext j
        rw [Fin.removeNth, Fin.succAbove_last]
        rfl
      simp only [Function.comp_apply, F, e, pref, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.insertNthEquiv, Equiv.coe_fn_symm_mk, hrem, Fin.removeNth, Fin.succAbove_last]
      rfl
    exact hEq.symm ▸ he.integrable_comp_of_integrable hFin

private theorem measurable_awIntegrand {d : ℕ} {q : ℝ}
    (hq : 0 ≤ q) (hq₁ : q < 1) (R : BoundaryRoots) (m : Fin (d+1) → ℕ)
    (t : Fin (d+1) → ℂ) : Measurable (awIntegrand q R m t) := by
  have hp : Measurable (qPochhammer q) :=
    (continuousOn_univ.mp (qPochhammer_analyticOnNhd hq hq₁).continuousOn).measurable
  unfold awIntegrand awPsi awVertex awRho awEigenvalue
  fun_prop

theorem AWAdmissible.integrableOn_derivative_norm_product {d : ℕ} {q : ℝ} {R : BoundaryRoots}
    {t : Fin (d+1) → ℂ} {C : AWFamily (d+1)} (h : AWAdmissible q R t C) :
    IntegrableOn (fun θ : Fin (d+1) → ℝ => ∏ i, ‖awDerivative C i (awEarlier θ i) (θ i)‖)
      {θ | inUnitCube θ} := by
  choose D hD hDe using fun i => awSlice_extend (awDerivative C i) (h.2.1 i)
  obtain ⟨M,hM⟩ := h.2.2.1
  have hDn : IntegrableOn (fun θ : Fin (d+1) → ℝ => ∏ i, ‖D i (awEarlier θ i, θ i)‖)
      (awCube (d+1)) := by
    rw [IntegrableOn, awCube_measure]
    apply awSlice_product_integrable _ D hD (max M 0) (le_max_right _ _)
    intro i p hp
    have he : (fun x => D i (p,x)) =ᵐ[awIntervalMeasure] awDerivative C i p :=
      ae_restrict_of_forall_mem measurableSet_Icc (hDe i p hp)
    refine ⟨(awDerivative_integrableOn h i p hp).congr he.symm,?_⟩
    exact (integral_congr_ae (he.fun_comp fun z => ‖z‖)).le.trans
      ((hM i p hp).trans (le_max_left _ _))
  apply hDn.congr_fun _ (measurableSet_awCube _)
  intro θ hθ
  exact Finset.prod_congr rfl (fun i _ => congrArg norm (hDe i _ (aw_cubeEarlier hθ i) _ (hθ i)))

theorem AWAdmissible.integrableOn_pulledBack {d : ℕ} {q : ℝ} {R : BoundaryRoots}
    {t : Fin (d+1) → ℂ} {C : AWFamily (d+1)} (h : AWAdmissible q R t C)
    (hq : 0 ≤ q) (hq₁ : q < 1) (m : Fin (d+1) → ℕ) :
    IntegrableOn (awPulledBack q R m t C) {θ | inUnitCube θ} := by
  choose Z hZ hZe using fun i => awSlice_extend (C.γ i) (h.1 i)
  choose D hD hDe using fun i => awSlice_extend (awDerivative C i) (h.2.1 i)
  obtain ⟨M, hM⟩ := h.2.2.1
  obtain ⟨B, hB, hBound⟩ := awIntegrand_bounded_on_traces h hq hq₁ m
  have hDn : IntegrableOn (fun θ : Fin (d+1) → ℝ => ∏ i, ‖D i (awEarlier θ i, θ i)‖)
      (awCube (d+1)) := by
    rw [IntegrableOn, awCube_measure]
    apply awSlice_product_integrable _ D hD (max M 0) (le_max_right _ _)
    intro i p hp
    have he : (fun x => D i (p,x)) =ᵐ[awIntervalMeasure] awDerivative C i p :=
      ae_restrict_of_forall_mem measurableSet_Icc (hDe i p hp)
    refine ⟨(awDerivative_integrableOn h i p hp).congr he.symm, ?_⟩
    exact (integral_congr_ae (he.fun_comp fun z => ‖z‖)).le.trans
      ((hM i p hp).trans (le_max_left _ _))
  let f (θ : Fin (d+1) → ℝ) :=
    awIntegrand q R m t (fun i => Z i (awEarlier θ i, θ i)) *
      ∏ i, D i (awEarlier θ i, θ i)
  have hf : Measurable f := by
    exact ((measurable_awIntegrand hq hq₁ R m t).comp
      (measurable_pi_iff.mpr fun i => (hZ i).comp (awSlice_measurable i))).mul
      (Finset.measurable_prod _ fun i _ => (hD i).comp (awSlice_measurable i))
  have he (θ : Fin (d+1) → ℝ) (hθ : θ ∈ awCube (d+1)) :
      f θ = awPulledBack q R m t C θ := by
    unfold f awPulledBack
    simp only [hZe _ _ (aw_cubeEarlier hθ _) _ (hθ _),
      hDe _ _ (aw_cubeEarlier hθ _) _ (hθ _)]
    rfl
  suffices hi : IntegrableOn f (awCube (d+1)) by
    exact hi.congr_fun he (measurableSet_awCube _)
  refine (hDn.const_mul B).mono hf.aestronglyMeasurable ?_
  apply ae_restrict_of_forall_mem (measurableSet_awCube _)
  intro θ hθ
  have hprod : 0 ≤ ∏ i, ‖D i (awEarlier θ i, θ i)‖ :=
    Finset.prod_nonneg fun _ _ => norm_nonneg _
  rw [Real.norm_of_nonneg (mul_nonneg hB hprod)]
  have hpoint : (fun i => Z i (awEarlier θ i, θ i)) = awPoint C θ :=
    funext fun i => hZe i _ (aw_cubeEarlier hθ i) _ (hθ i)
  rw [show f θ = _ by rfl, norm_mul, norm_prod, hpoint]
  exact mul_le_mul_of_nonneg_right (hBound θ hθ) hprod

end KPZJT
