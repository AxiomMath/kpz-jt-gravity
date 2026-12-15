import KPZJT.Proofs.FiniteFairWords
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace KPZJT

def spinFirstHit {N : ℕ} (h : ℝ) (k : ℕ) : Set (Configuration N) :=
  {τ | h ≤ spinSum τ k ∧ ∀ j < k, spinSum τ j < h}

def spinCross {N : ℕ} (h : ℝ) : Set (Configuration N) :=
  {τ | ∃ k ≤ N, h ≤ spinSum τ k}

private theorem spinFirstHit_disjoint {N : ℕ} (h : ℝ) : Pairwise
    (fun i j : ℕ => Disjoint (spinFirstHit (N := N) h i) (spinFirstHit h j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro τ hi hj
  rcases lt_or_gt_of_ne hij with hlt|hlt
  · exact (not_lt.mpr hi.1) (hj.2 i hlt)
  · exact (not_lt.mpr hj.1) (hi.2 j hlt)

private theorem spinCross_eq_iUnion {N : ℕ} (h : ℝ) :
    spinCross (N := N) h = ⋃ i : Fin (N+1), spinFirstHit h i.val := by
  ext τ
  constructor
  · rintro ⟨k,hk,hτ⟩
    have hex : ∃ j, h ≤ spinSum τ j := ⟨k,hτ⟩
    refine mem_iUnion.mpr ⟨⟨Nat.find hex, Nat.lt_succ_of_le ((Nat.find_min' hex hτ).trans hk)⟩,?_⟩
    exact ⟨Nat.find_spec hex,fun j hj => lt_of_not_ge (Nat.find_min hex hj)⟩
  · intro ht
    obtain ⟨i,hi⟩ := mem_iUnion.mp ht
    exact ⟨i.val,Nat.le_of_lt_succ i.isLt,hi.1⟩

private theorem spinFirstHit_join {m k : ℕ} (h : ℝ) (τ : Configuration m) (η : Configuration k) :
    joinWords m k (τ,η) ∈ spinFirstHit h m ↔ τ ∈ spinFirstHit h m := by
  have hh (j : ℕ) (hj : j ≤ m) : spinSum (joinWords m k (τ,η)) j = spinSum τ j := spinSum_join_pre τ η hj
  constructor <;> rintro ⟨h₀,h₁⟩ <;> refine ⟨?_,fun j hj => ?_⟩
  · rwa [hh m le_rfl] at h₀
  · have h := h₁ j hj; rwa [hh j hj.le] at h
  · rwa [hh m le_rfl]
  · rw [hh j hj.le]; exact h₁ j hj

private theorem integral_spinFirstHit_split (m k : ℕ) (h θ : ℝ) :
    (∫ τ in spinFirstHit h m, Real.exp (θ*spinSum τ (m+k)) ∂fairWords (m+k)) =
      (∫ τ in spinFirstHit h m, Real.exp (θ*spinSum τ m) ∂fairWords m) * (Real.cosh θ)^k := by
  have hmeas : MeasurableSet (spinFirstHit (N := m+k) h m) := .of_discrete
  let f (τ : Configuration (m+k)) := (spinFirstHit h m).indicator (fun τ => Real.exp (θ*spinSum τ (m+k))) τ
  have hp := fairWords_join m k
  have hm : (∫ p, f (joinWords m k p) ∂(fairWords m).prod (fairWords k)) =
      ∫ τ, f τ ∂fairWords (m+k) := by
    rw [← hp.map_eq,integral_map hp.measurable.aemeasurable
      (Measurable.of_discrete (f := f)).aestronglyMeasurable]
  rw [← integral_indicator hmeas]
  change (∫ τ, f τ ∂fairWords (m+k)) = _
  rw [← hm]
  have he (p : Configuration m × Configuration k) : f (joinWords m k p) =
      (spinFirstHit h m).indicator (fun τ => Real.exp (θ*spinSum τ m)) p.1 *
      Real.exp (θ*spinSum p.2 k) := by
    obtain ⟨τ,η⟩ := p
    by_cases hτ : τ ∈ spinFirstHit h m
    · dsimp only [f]
      rw [Set.indicator_of_mem ((spinFirstHit_join h τ η).mpr hτ),Set.indicator_of_mem hτ,
        spinSum_join_end,mul_add,Real.exp_add]
    · dsimp only [f]
      rw [Set.indicator_of_notMem (fun h => hτ ((spinFirstHit_join ..).mp h)),
        Set.indicator_of_notMem hτ,zero_mul]
  simp_rw [he]
  rw [integral_prod_mul ((spinFirstHit h m).indicator (fun (τ : Configuration m) =>
    Real.exp (θ*spinSum τ m))) (fun (τ : Configuration k) => Real.exp (θ*spinSum τ k)),
    fairWords_exp_spinSum,integral_indicator (MeasurableSet.of_discrete)]

private theorem spinFirstHit_le_integral {N m : ℕ} (hm : m ≤ N) {h θ : ℝ} (hθ : 0 ≤ θ) :
    Real.exp (θ*h) * (fairWords N).real (spinFirstHit h m) ≤
      ∫ τ in spinFirstHit h m, Real.exp (θ*spinSum τ N) ∂fairWords N := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [integral_spinFirstHit_split]
  have ht : Real.exp (θ*h) * (fairWords m).real (spinFirstHit h m) ≤
      ∫ τ in spinFirstHit h m, Real.exp (θ*spinSum τ m) ∂fairWords m := by
    rw [mul_comm,← smul_eq_mul,← setIntegral_const]
    exact setIntegral_mono_on Integrable.of_finite Integrable.of_finite (.of_discrete)
      (fun τ hτ => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.1 hθ))
  have hmeas : MeasurableSet (spinFirstHit (N := m+k) h m) := .of_discrete
  have hμ : (fairWords (m+k)).real (spinFirstHit h m) = (fairWords m).real (spinFirstHit h m) := by
    rw [Measure.real,Measure.real, ← (fairWords_join m k).map_eq,Measure.map_apply (fairWords_join m k).measurable hmeas]
    have he : (joinWords m k) ⁻¹' spinFirstHit h m = (spinFirstHit h m).prod univ := by
      ext p
      change joinWords m k p ∈ spinFirstHit h m ↔ p.1 ∈ spinFirstHit h m ∧ p.2 ∈ univ
      simp only [Set.mem_univ,and_true]
      exact spinFirstHit_join h p.1 p.2
    rw [he]
    change (((fairWords m).prod (fairWords k)) (spinFirstHit h m ×ˢ (univ : Set (Configuration k)))).toReal = _
    rw [Measure.prod_prod,measure_univ,mul_one]
  rw [hμ]
  exact ht.trans (le_mul_of_one_le_right (integral_nonneg (fun _ => (Real.exp_pos _).le))
    (one_le_pow₀ (Real.one_le_cosh θ)))

theorem fairWords_spinCross_le_exp (N : ℕ) (h : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    (fairWords N).real (spinCross h) ≤ Real.exp ((N:ℝ)*θ^2/2-θ*h) := by
  have hconst : Real.exp (θ*h) * (fairWords N).real (spinCross h) ≤
      ∫ τ, Real.exp (θ*spinSum τ N) ∂fairWords N := by
    rw [spinCross_eq_iUnion, mul_comm,← smul_eq_mul,← setIntegral_const,
      integral_iUnion_fintype (fun _ => MeasurableSet.of_discrete)
        (fun i j hij => spinFirstHit_disjoint h (Fin.val_injective.ne hij)) (fun _ => Integrable.of_finite)]
    calc
      _ ≤ ∑ i : Fin (N+1), ∫ τ in spinFirstHit h i.val, Real.exp (θ*spinSum τ N) ∂fairWords N := by
        apply Finset.sum_le_sum
        intro i _
        rw [setIntegral_const,smul_eq_mul,mul_comm]
        exact spinFirstHit_le_integral (Nat.le_of_lt_succ i.isLt) hθ
      _ ≤ _ := by
        rw [← integral_iUnion_fintype (fun _ => MeasurableSet.of_discrete)
          (fun i j hij => spinFirstHit_disjoint h (Fin.val_injective.ne hij)) (fun _ => Integrable.of_finite)]
        exact setIntegral_le_integral Integrable.of_finite (ae_of_all _ fun _ => (Real.exp_pos _).le)
  rw [Real.exp_sub]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  rw [mul_comm]
  exact hconst.trans (fairWords_exp_spinSum_le N θ)

theorem fairWords_spinCross_gaussian {N : ℕ} (hN : 0 < N) {h : ℝ} (hh : 0 ≤ h) :
    (fairWords N).real (spinCross h) ≤ Real.exp (-h^2/(2*(N:ℝ))) := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have heq : (N:ℝ)*(h/N)^2/2-(h/N)*h = -h^2/(2*(N:ℝ)) := by field_simp; ring
  rw [← heq]
  exact fairWords_spinCross_le_exp N h (div_nonneg hh hN'.le)

/-- The maximum absolute partial sum, including the initial value zero. -/
noncomputable def spinMaximum {N : ℕ} (τ : Configuration N) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin (N+1) => |spinSum τ i.val|

theorem abs_spinSum_le_spinMaximum {N : ℕ} (τ : Configuration N) {j : ℕ} (hj : j ≤ N) :
    |spinSum τ j| ≤ spinMaximum τ :=
  Finset.le_sup' (f := fun i : Fin (N+1) => |spinSum τ i.val|)
    (Finset.mem_univ ⟨j,Nat.lt_succ_of_le hj⟩)

theorem spinMaximum_nonneg {N : ℕ} (τ : Configuration N) : 0 ≤ spinMaximum τ :=
  (abs_nonneg _).trans (abs_spinSum_le_spinMaximum τ (Nat.zero_le N))

private def flipWord (N : ℕ) : Configuration N ≃ Configuration N where
  toFun τ i := !τ i
  invFun τ i := !τ i
  left_inv τ := by ext i; simp
  right_inv τ := by ext i; simp

theorem fairWords_spinMaximum_le_exp (N : ℕ) (h : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    (fairWords N).real {τ | h ≤ spinMaximum τ} ≤ 2 * Real.exp ((N:ℝ)*θ^2/2-θ*h) := by
  let f := flipWord N
  have hf : MeasurePreserving f (fairWords N) (fairWords N) := uniform_univ_equiv f
  have he : {τ : Configuration N | h ≤ spinMaximum τ} = spinCross h ∪ f ⁻¹' spinCross h := by
    ext τ
    simp only [mem_ofPred_eq,spinMaximum,Finset.le_sup'_iff,Finset.mem_univ,true_and,
      mem_union,mem_preimage,spinCross,le_abs,Fin.exists_iff, Nat.lt_succ_iff]
    simp only [f,flipWord,Equiv.coe_fn_mk,spinSum_opp]
    constructor
    · rintro ⟨i, hi, hτ | hτ⟩
      · exact Or.inl ⟨i,hi,hτ⟩
      · exact Or.inr ⟨i,hi,hτ⟩
    · rintro (⟨i,hi,hτ⟩ | ⟨i,hi,hτ⟩)
      · exact ⟨i,hi,Or.inl hτ⟩
      · exact ⟨i,hi,Or.inr hτ⟩
  have hm : (fairWords N).real (f ⁻¹' spinCross h) = (fairWords N).real (spinCross h) := by
    rw [Measure.real, Measure.real, ← Measure.map_apply hf.measurable (.of_discrete),hf.map_eq]
  rw [he, two_mul]
  exact (measureReal_union_le _ _).trans (by rw [hm]; gcongr <;> exact fairWords_spinCross_le_exp _ _ hθ)

theorem fairWords_spinMaximum_gaussian {N : ℕ} (hN : 0 < N) {h : ℝ} (hh : 0 ≤ h) :
    (fairWords N).real {τ | h ≤ spinMaximum τ} ≤ 2*Real.exp (-h^2/(2*(N:ℝ))) := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have heq : (N:ℝ)*(h/N)^2/2-(h/N)*h = -h^2/(2*(N:ℝ)) := by field_simp; ring
  rw [← heq]
  exact fairWords_spinMaximum_le_exp N h (div_nonneg hh hN'.le)

theorem fairWords_exp_spinMaximum_le (N : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    (∫ τ, Real.exp (a * spinMaximum τ) ∂fairWords N) ≤
      1 + 2 * Real.exp ((N:ℝ) * (2*a)^2 / 2) := by
  let f (τ : Configuration N) := Real.exp (a * spinMaximum τ)
  let C := 2 * Real.exp ((N:ℝ) * (2*a)^2 / 2)
  have hf : Integrable f (fairWords N) := Integrable.of_finite
  rw [hf.integral_eq_integral_meas_le (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  let g (t : ℝ) := (fairWords N).real {τ | t ≤ f τ}
  change (∫ t in Ioi (0:ℝ), g t) ≤ 1 + C
  have hg : Measurable g := by
    apply Antitone.measurable
    intro x y hxy
    exact measureReal_mono fun τ (hτ : y ≤ f τ) => hxy.trans hτ
  have hparts : Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext t
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro h
      exact (le_or_gt t 1).imp (And.intro h) id
    · exact fun h => h.elim And.left (zero_lt_one.trans ·)
  have hle₀ (t : ℝ) : g t ≤ 1 := by
    dsimp only [g]
    simp
  have hle₁ {t : ℝ} (ht : t ∈ Ioi 1) : g t ≤ C * t ^ (-2:ℝ) := by
    have ht' : 0 < t := zero_lt_one.trans ht
    by_cases h : a = 0
    · have hz : {τ | t ≤ f τ} = (∅ : Set (Configuration N)) := by
        ext τ
        simp [f,h,not_le.mpr (mem_Ioi.mp ht)]
      simpa [g,hz] using (show 0 ≤ C * t ^ (-2:ℝ) by positivity)
    have ha' := lt_of_le_of_ne ha (Ne.symm h)
    have he : {τ | t ≤ f τ} = {τ | Real.log t / a ≤ spinMaximum τ} := by
      ext τ
      change t ≤ Real.exp (a * spinMaximum τ) ↔ Real.log t / a ≤ spinMaximum τ
      rw [div_le_iff₀ ha',mul_comm (spinMaximum τ)]
      have hexp : Real.exp (Real.log t) ≤ Real.exp (a * spinMaximum τ) ↔
          Real.log t ≤ a * spinMaximum τ := Real.exp_le_exp
      rwa [Real.exp_log ht'] at hexp
    have hx := fairWords_spinMaximum_le_exp N (Real.log t / a) (θ := 2*a) (by positivity)
    rw [show (2*a)*(Real.log t/a) = 2*Real.log t by field_simp, Real.exp_sub] at hx
    dsimp only [g]
    rw [he]
    calc
      _ ≤ 2 * (Real.exp ((N:ℝ)*(2*a)^2/2) / Real.exp (2 * Real.log t)) := hx
      _ = _ := by
        rw [Real.rpow_def_of_pos ht',show Real.log t * (-2) = -(2*Real.log t) by ring,Real.exp_neg]
        dsimp [C]
        ring
  have hi₀ : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc 0 1) := by
    exact integrableOn_const (by simp)
  have hi₁ : IntegrableOn (fun t : ℝ => C * t ^ (-2:ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul C
  have hg₀ : IntegrableOn g (Ioc 0 1) := hi₀.mono' hg.aestronglyMeasurable <|
    ae_of_all _ fun t => by rw [Real.norm_of_nonneg measureReal_nonneg]; exact hle₀ t
  have hg₁ : IntegrableOn g (Ioi 1) := hi₁.mono' hg.aestronglyMeasurable <| by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact hle₁ ht
  have hd : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) := Set.disjoint_left.mpr fun _ hx hy => hy.not_ge hx.2
  rw [hparts,setIntegral_union hd measurableSet_Ioi hg₀ hg₁]
  calc
    _ ≤ (∫ _ in Ioc (0:ℝ) 1, (1:ℝ)) + ∫ t in Ioi (1:ℝ), C * t ^ (-2:ℝ) :=
      add_le_add (setIntegral_mono_on hg₀ hi₀ measurableSet_Ioc fun t _ => hle₀ t)
        (setIntegral_mono_on hg₁ hi₁ measurableSet_Ioi fun _ ht => hle₁ ht)
    _ = _ := by
      rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
      norm_num [setIntegral_const,Real.volume_Ioc]

end KPZJT
