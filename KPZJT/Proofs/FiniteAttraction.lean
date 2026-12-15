import KPZJT.Proofs.FiniteDEHP
import KPZJT.Proofs.FiniteTree
import Mathlib.Topology.Instances.Real.Lemmas

open Set Filter
open scoped Topology BigOperators

namespace KPZJT

private def moveParticle {N : ℕ} (i j : Fin N) (τ : Configuration N) : Configuration N :=
  Function.update (Function.update τ i (τ i && τ j)) j (τ i || τ j)

private theorem monotone_update_const {N : ℕ} (i : Fin N) (b : Bool) :
    Monotone (fun τ : Configuration N => Function.update τ i b) := by
  intro τ η h j
  by_cases e : j = i
  · simp [e]
  · simpa [Function.update_of_ne e] using h j

private theorem monotone_moveParticle {N : ℕ} (i j : Fin N) :
    Monotone (moveParticle i j) := by
  intro τ η h k
  have hi := h i
  have hj := h j
  by_cases e : k = j
  · subst k
    simp only [moveParticle,Function.update_self]
    cases hti : τ i <;> cases htj : τ j <;> cases hei : η i <;> cases hej : η j <;> simp_all
  · simp only [moveParticle,Function.update_of_ne e]
    by_cases d : k = i
    · subst k
      simp only [Function.update_self]
      cases hti : τ i <;> cases htj : τ j <;> cases hei : η i <;> cases hej : η j <;> simp_all
    · simpa only [Function.update_of_ne d] using h k

private noncomputable def bulkActions {N : ℕ} (q : ℝ) (f : Configuration N → ℝ) (τ : Configuration N) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, if j.val = i.val+1 then
    f (moveParticle i j τ) + q*f (moveParticle j i τ) else 0

private noncomputable def boundaryActions {N : ℕ} (R : BoundaryRates ℝ) (f : Configuration N → ℝ)
    (τ : Configuration N) : ℝ :=
  ∑ i : Fin N, ((if i.val = 0 then R.α * f (Function.update τ i true) + R.γ * f (Function.update τ i false) else 0) +
    (if i.val+1 = N then R.δ * f (Function.update τ i true) + R.β * f (Function.update τ i false) else 0))

private noncomputable def asepBudget (N : ℕ) (q : ℝ) (R : BoundaryRates ℝ) : ℝ :=
  bulkActions q (fun _ : Configuration N => 1) (fun _ => false) +
    boundaryActions R (fun _ : Configuration N => 1) (fun _ => false)

private noncomputable def asepUpdate {N : ℕ} (q : ℝ) (R : BoundaryRates ℝ) (a : ℝ)
    (f : Configuration N → ℝ) (τ : Configuration N) : ℝ :=
  (1-a*asepBudget N q R)*f τ + a*(bulkActions q f τ+boundaryActions R f τ)

private theorem asepUpdate_add {N : ℕ} (q : ℝ) (R : BoundaryRates ℝ) (a : ℝ)
    (f g : Configuration N → ℝ) :
    asepUpdate q R a (f+g) = asepUpdate q R a f + asepUpdate q R a g := by
  funext τ
  have hb : bulkActions q (f+g) τ = bulkActions q f τ + bulkActions q g τ := by
    simp only [bulkActions,← Finset.sum_add_distrib,Pi.add_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  have hd : boundaryActions R (f+g) τ = boundaryActions R f τ + boundaryActions R g τ := by
    simp only [boundaryActions,← Finset.sum_add_distrib,Pi.add_apply]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  simp only [asepUpdate,hb,hd,Pi.add_apply,mul_add]
  ring

private theorem asepUpdate_smul {N : ℕ} (q : ℝ) (R : BoundaryRates ℝ) (a h : ℝ)
    (f : Configuration N → ℝ) : asepUpdate q R a (h • f) = h • asepUpdate q R a f := by
  funext τ
  have hb : bulkActions q (h • f) τ = h * bulkActions q f τ := by
    simp only [bulkActions,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  have hd : boundaryActions R (h • f) τ = h * boundaryActions R f τ := by
    simp only [boundaryActions,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  simp only [asepUpdate,hb,hd,Pi.smul_apply,smul_eq_mul]
  ring

private noncomputable def updateOp {N : ℕ} (q : ℝ) (R : BoundaryRates ℝ) (a : ℝ) :
    (Configuration N → ℝ) →ₗ[ℝ] (Configuration N → ℝ) :=
  ⟨⟨asepUpdate q R a,asepUpdate_add q R a⟩,asepUpdate_smul q R a⟩

private theorem asepUpdate_const {N : ℕ} (q : ℝ) (R : BoundaryRates ℝ) (a : ℝ) (τ : Configuration N) :
    asepUpdate q R a (fun _ => 1) τ = 1 := by
  simp only [asepUpdate,asepBudget,bulkActions,boundaryActions,mul_one]
  ring

private theorem asepUpdate_nonneg {N : ℕ} {q a : ℝ} {R : BoundaryRates ℝ}
    (hR : physicalRates q R) (ha : 0 ≤ a) (ha' : 0 ≤ 1-a*asepBudget N q R)
    {f : Configuration N → ℝ} (hf : ∀ τ, 0 ≤ f τ) (τ : Configuration N) : 0 ≤ asepUpdate q R a f τ := by
  obtain ⟨hq,_,hα,hβ,hγ,hδ⟩ := hR
  refine add_nonneg (mul_nonneg ha' (hf _)) (mul_nonneg ha (add_nonneg ?_ ?_))
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      by split_ifs <;> positivity [hf (moveParticle i j τ),hf (moveParticle j i τ)]
  · unfold boundaryActions
    exact Finset.sum_nonneg fun i _ => add_nonneg
      (by split_ifs <;> positivity [hf (Function.update τ i true),hf (Function.update τ i false)])
      (by split_ifs <;> positivity [hf (Function.update τ i true),hf (Function.update τ i false)])

private theorem asepUpdate_monotone {N : ℕ} {q a : ℝ} {R : BoundaryRates ℝ}
    (hR : physicalRates q R) (ha : 0 ≤ a) (ha' : 0 ≤ 1-a*asepBudget N q R)
    {f : Configuration N → ℝ} (hf : Monotone f) : Monotone (asepUpdate q R a f) := by
  obtain ⟨hq,_,hα,hβ,hγ,hδ⟩ := hR
  intro τ η h
  refine add_le_add (mul_le_mul_of_nonneg_left (hf h) ha') (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) ha)
  · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      split_ifs
      · exact add_le_add (hf (monotone_moveParticle i j h)) (mul_le_mul_of_nonneg_left (hf (monotone_moveParticle j i h)) hq)
      · exact le_rfl
  · unfold boundaryActions
    exact Finset.sum_le_sum fun i _ => by
      have ht := hf (monotone_update_const i true h)
      have hs := hf (monotone_update_const i false h)
      split_ifs <;> gcongr

private theorem update_false_le {N : ℕ} (i : Fin N) (τ : Configuration N) : Function.update τ i false ≤ τ := by
  intro j
  by_cases h : j = i
  · subst j; simp
  · simp [Function.update_of_ne h]

private theorem le_update_true {N : ℕ} (i : Fin N) (τ : Configuration N) : τ ≤ Function.update τ i true := by
  intro j
  by_cases h : j = i
  · subst j; simp
  · simp [Function.update_of_ne h]

def BoundaryRates.AttractiveLE (R S : BoundaryRates ℝ) : Prop :=
  R.α ≤ S.α ∧ S.β ≤ R.β ∧ S.γ ≤ R.γ ∧ R.δ ≤ S.δ

private theorem asepUpdate_comparison {N : ℕ} {q a : ℝ} {R S : BoundaryRates ℝ}
    (h : R.AttractiveLE S) (ha : 0 ≤ a) {f : Configuration N → ℝ} (hf : Monotone f) (τ : Configuration N) :
    asepUpdate q R a f τ ≤ asepUpdate q S a f τ := by
  obtain ⟨hα,hβ,hγ,hδ⟩ := h
  have hb (r₁ r₂ s₁ s₂ : ℝ) (h₁ : r₁ ≤ s₁) (h₂ : s₂ ≤ r₂) (i : Fin N) :
      r₁*f (Function.update τ i true) + r₂*f (Function.update τ i false) - (r₁+r₂)*f τ ≤
      s₁*f (Function.update τ i true) + s₂*f (Function.update τ i false) - (s₁+s₂)*f τ := by
    have hplus := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr (hf (le_update_true i τ)))
    have hminus := mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr (hf (update_false_le i τ)))
    linarith only [hplus,hminus]
  have hs : boundaryActions R f τ - boundaryActions (N := N) R (fun _ => 1) (fun _ => false) * f τ ≤
      boundaryActions S f τ - boundaryActions (N := N) S (fun _ => 1) (fun _ => false) * f τ := by
    simp only [boundaryActions,mul_one,Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    simp only [add_mul, add_sub_add_comm,ite_mul,zero_mul]
    split_ifs <;> linarith only [hb _ _ _ _ hα hγ i,hb _ _ _ _ hδ hβ i]
  unfold asepUpdate asepBudget
  linarith only [mul_le_mul_of_nonneg_left hs ha]

private theorem sum_asepGenerator_apply {N : ℕ} (q : ℝ) (R : BoundaryRates ℝ) (τ : Configuration N)
    (f : Configuration N → ℝ) :
    (∑ η : Configuration N, (asepGenerator q (complexRates R) τ η).re * f η) =
      bulkActions q f τ + boundaryActions R f τ - asepBudget N q R * f τ := by
  classical
  have hδ (x : Configuration N) :
      (∑ η : Configuration N, ((if η = x then (1:ℝ) else 0)-(if η = τ then 1 else 0))*f η) = f x-f τ := by
    simp [sub_mul,Finset.sum_sub_distrib,ite_mul]
  have hbulk (i j : Fin N) (hn : j.val = i.val+1) :
      (if τ i && !(τ j) then (1:ℝ) else if τ j && !(τ i) then q else 0) *
        (f (Function.update (Function.update τ i (τ j)) j (τ i)) - f τ) =
      f (moveParticle i j τ)+q*f (moveParticle j i τ)-(1+q)*f τ := by
    have hij : i ≠ j := by intro h; subst j; omega
    cases h₁ : τ i <;> cases h₂ : τ j <;> simp only [h₁,h₂,Bool.not_false,Bool.not_true,
      Bool.true_and,Bool.false_and,Bool.false_or,Bool.true_or,Bool.false_eq_true,ite_true,ite_false,moveParticle]
    · simp only [← h₁,← h₂,Function.update_eq_self,zero_mul,one_mul]
      rw [show Function.update τ j (τ i) = τ by rw [h₁,←h₂,Function.update_eq_self]]
      rw [Function.update_eq_self]
      ring
    · simp only [← h₁,← h₂,Function.update_comm hij,Function.update_eq_self,zero_mul,one_mul]
      ring
    · simp only [← h₁,← h₂,Function.update_comm hij,Function.update_eq_self,zero_mul,one_mul]
      ring
    · simp only [← h₁,← h₂,Function.update_eq_self,zero_mul,one_mul]
      rw [show Function.update τ j (τ i) = τ by rw [h₁,←h₂,Function.update_eq_self]]
      rw [Function.update_eq_self]
      ring
  have hbound (i : Fin N) (r s : ℝ) :
      (if τ i then s else r)*(f (Function.update τ i (!(τ i)))-f τ) =
        r*f (Function.update τ i true)+s*f (Function.update τ i false)-(r+s)*f τ := by
    cases hi : τ i
    · rw [show Function.update τ i false = τ by rw [← hi,Function.update_eq_self]]
      simp only [Bool.false_eq_true,ite_false,Bool.not_false]
      ring
    · rw [show Function.update τ i true = τ by rw [← hi,Function.update_eq_self]]
      simp only [ite_true,Bool.not_true]
      ring
  let Δ (σ η : Configuration N) := (if η = σ then (1:ℝ) else 0) - (if η = τ then 1 else 0)
  have hgen (η : Configuration N) : (asepGenerator q (complexRates R) τ η).re =
      (∑ i : Fin N, ∑ j : Fin N, if j.val = i.val+1 then
        (if τ i && !(τ j) then (1:ℝ) else if τ j && !(τ i) then q else 0)*
          Δ (Function.update (Function.update τ i (τ j)) j (τ i)) η else 0) +
      ∑ i : Fin N, ((if i.val = 0 then (if τ i then R.γ else R.α) else 0) +
        (if i.val+1 = N then (if τ i then R.β else R.δ) else 0)) * Δ (Function.update τ i (!(τ i))) η := by
    simp only [asepGenerator,complexRates,Δ,Complex.add_re,Complex.re_sum,ite_mul,zero_mul,Complex.mul_re,
      Complex.sub_re,Complex.sub_im]
    simp_rw [apply_ite Complex.re,apply_ite Complex.im]
    simp only [Complex.one_re,Complex.zero_re,Complex.one_im,Complex.zero_im,Complex.ofReal_re,Complex.ofReal_im,
      ite_self,sub_self,mul_zero,sub_zero]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [Complex.mul_re,
        Complex.sub_re,Complex.sub_im, apply_ite Complex.re, apply_ite Complex.im]
  simp_rw [hgen,add_mul,Finset.sum_mul,Finset.sum_add_distrib]
  have hB : (∑ η : Configuration N, ∑ i : Fin N, ∑ j : Fin N, (if j.val = i.val+1 then
        (if τ i && !(τ j) then (1:ℝ) else if τ j && !(τ i) then q else 0)*
          Δ (Function.update (Function.update τ i (τ j)) j (τ i)) η else 0)*f η) =
      bulkActions q f τ - bulkActions (N := N) q (fun _ => 1) (fun _ => false) * f τ := by
    rw [Finset.sum_comm]
    unfold bulkActions
    simp only [Finset.sum_mul,← Finset.sum_sub_distrib,mul_one]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j.val = i.val+1
    · simp only [h,ite_true]
      simp_rw [mul_assoc,← Finset.mul_sum]
      rw [hδ, hbulk _ _ h]
    · simp [h]
  have hD : (∑ η : Configuration N, ∑ i : Fin N, ((if i.val = 0 then (if τ i then R.γ else R.α) else 0)*
        Δ (Function.update τ i (!(τ i))) η +
        (if i.val+1 = N then (if τ i then R.β else R.δ) else 0)*Δ (Function.update τ i (!(τ i))) η)*f η) =
      boundaryActions R f τ - boundaryActions (N := N) R (fun _ => 1) (fun _ => false) * f τ := by
    rw [Finset.sum_comm]
    unfold boundaryActions
    simp only [Finset.sum_mul,← Finset.sum_sub_distrib,mul_one]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [← add_mul,mul_assoc,← Finset.mul_sum]
    rw [hδ]
    by_cases hl : i.val = 0 <;> by_cases hr : i.val+1 = N
    · simp only [if_pos hl,if_pos hr]
      linarith only [hbound i R.α R.γ,hbound i R.δ R.β]
    · simp only [if_pos hl,if_neg hr,add_zero]
      exact hbound i R.α R.γ
    · simp only [if_neg hl,if_pos hr,zero_add]
      exact hbound i R.δ R.β
    · simp only [if_neg hl,if_neg hr,add_zero,zero_mul,sub_zero]
  rw [hB,hD,asepBudget]
  ring

noncomputable def asepExpectation {N : ℕ} (q : ℝ) (R : BoundaryRates ℝ) (f : Configuration N → ℝ) : ℝ :=
  ∑ τ, asepMass q R τ * f τ

noncomputable def asepDrift {N : ℕ} (q : ℝ) (R : BoundaryRates ℝ) (f : Configuration N → ℝ)
    (τ : Configuration N) : ℝ := ∑ η, (asepGenerator q (complexRates R) τ η).re * f η

theorem asepDrift_stationary {N : ℕ} {q : ℝ} {R : BoundaryRates ℝ} {μ : Configuration N → ℝ}
    (hμ : ASEPStationaryLaw q R μ) (f : Configuration N → ℝ) : ∑ τ, μ τ * asepDrift q R f τ = 0 := by
  simp only [asepDrift,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro η _
  have hh := congrArg Complex.re (hμ.2.2 η)
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.zero_re] at hh
  simp only [← mul_assoc,← Finset.sum_mul,hh,zero_mul]

private theorem asepUpdate_eq_drift {N : ℕ} (q : ℝ) (R : BoundaryRates ℝ) (a : ℝ)
    (f : Configuration N → ℝ) (τ : Configuration N) :
    asepUpdate q R a f τ = f τ + a*asepDrift q R f τ := by
  rw [asepDrift,sum_asepGenerator_apply,asepUpdate]
  ring

private theorem asepUpdate_kernel {N : ℕ} (q : ℝ) (R : BoundaryRates ℝ) (a : ℝ)
    (f : Configuration N → ℝ) (τ : Configuration N) :
    asepUpdate q R a f τ = ∑ η, asepUpdate q R a (fun x => if x = η then 1 else 0) τ * f η := by
  classical
  have he : f = ∑ η : Configuration N, f η • (fun x : Configuration N => if x = η then (1:ℝ) else 0) := by
    funext x
    simp [Finset.sum_apply,smul_eq_mul]
  let P := updateOp (N := N) q R a
  change P f τ = _
  conv_lhs => rw [he]
  simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun η _ => mul_comm _ _

set_option maxHeartbeats 700000 in
theorem asepExpectation_of_drift {N : ℕ} {q : ℝ} {S : BoundaryRates ℝ}
    (hS : physicalRates q S) {μ : Configuration N → ℝ} (hμ₀ : ∀ τ, 0 ≤ μ τ) (hμ₁ : ∑ τ, μ τ = 1)
    (dir : ℝ) (hdir : ∀ f : Configuration N → ℝ, Monotone f →
      0 ≤ dir * ∑ τ, μ τ * asepDrift q S f τ) (f : Configuration N → ℝ) (hf : Monotone f) :
    dir * (∑ τ, μ τ * f τ) ≤ dir * asepExpectation q S f := by
  classical
  let B := asepBudget N q S
  let a : ℝ := (1+|B|)⁻¹
  have ha : 0 < a := inv_pos.mpr (by positivity)
  have ha' : 0 ≤ 1-a*B := by
    rw [sub_nonneg, inv_mul_eq_div,div_le_one (by positivity : 0 < 1+|B|)]
    linarith [le_abs_self B]
  let P : (Configuration N → ℝ) → (Configuration N → ℝ) := asepUpdate q S a
  let K (τ η : Configuration N) := P (fun x => if x = η then 1 else 0) τ
  have hK₀ (τ η : Configuration N) : 0 ≤ K τ η :=
    asepUpdate_nonneg hS ha.le ha' (fun x => by split_ifs <;> norm_num) τ
  let push (m : Configuration N → ℝ) (η : Configuration N) := ∑ τ, m τ * K τ η
  have hdual (m g : Configuration N → ℝ) : (∑ η, push m η * g η) = ∑ τ, m τ * P g τ := by
    simp_rw [push,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => by
      dsimp only [P]
      rw [asepUpdate_kernel q S a]
  let m (n : ℕ) : Configuration N → ℝ := push^[n] μ
  have hm (n : ℕ) : m (n+1) = push (m n) := Function.iterate_succ_apply' push n μ
  have h₀ (n : ℕ) (η : Configuration N) : 0 ≤ m n η := by
    induction n generalizing η with
    | zero => exact hμ₀ η
    | succ n ih =>
      rw [hm]
      exact Finset.sum_nonneg fun τ _ => mul_nonneg (ih τ) (hK₀ τ η)
  have h₁ (n : ℕ) : ∑ η, m n η = 1 := by
    induction n with
    | zero => exact hμ₁
    | succ n ih =>
      rw [hm]
      rw [show (∑ η, push (m n) η) = ∑ η, push (m n) η * 1 by simp,
        hdual (m n) (fun _ => 1)]
      simpa only [P,asepUpdate_const,mul_one] using ih
  have hle (n : ℕ) (η : Configuration N) : m n η ≤ 1 :=
    (Finset.single_le_sum (fun τ (_ : τ ∈ Finset.univ) => h₀ n τ) (Finset.mem_univ η)).trans_eq (h₁ n)
  have hind (n : ℕ) (g : Configuration N → ℝ) (hg : Monotone g) :
      dir*(∑ τ, μ τ*g τ) ≤ dir*(∑ τ, m n τ*g τ) := by
    induction n generalizing g with
    | zero => exact le_rfl
    | succ n ih =>
      rw [hm,hdual]
      apply le_trans _ (ih (P g) (asepUpdate_monotone hS ha.le ha' hg))
      have hdiff := mul_nonneg ha.le (hdir g hg)
      simp only [P,asepUpdate_eq_drift,mul_add,Finset.sum_add_distrib] at *
      have he : (∑ τ, μ τ * (a*asepDrift q S g τ)) = a * ∑ τ, μ τ * asepDrift q S g τ := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun τ _ => by ring
      rw [he]
      linarith only [hdiff]
  let A (n : ℕ) (η : Configuration N) := ((n+1:ℕ):ℝ)⁻¹ * ∑ j ∈ Finset.range (n+1), m j η
  have hA₀ (n : ℕ) (η : Configuration N) : 0 ≤ A n η := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun j _ => h₀ j η)
  have hA₁ (n : ℕ) : ∑ η, A n η = 1 := by
    simp_rw [A,← Finset.mul_sum,Finset.sum_comm (s := (Finset.univ : Finset (Configuration N)))
      (t := Finset.range (n+1)),h₁,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    exact inv_mul_cancel₀ (by positivity)
  let J : Set (Configuration N → ℝ) := {p | ∀ τ, p τ ∈ Icc 0 1}
  have hJ : IsCompact J := isCompact_pi_infinite fun _ => isCompact_Icc
  have hAJ (n : ℕ) : A n ∈ J := fun η => ⟨hA₀ n η,
    (Finset.single_le_sum (fun τ (_ : τ ∈ Finset.univ) => hA₀ n τ) (Finset.mem_univ η)).trans_eq (hA₁ n)⟩
  obtain ⟨p,hp,φ,hφ,hlim⟩ := hJ.tendsto_subseq hAJ
  have ht (η : Configuration N) : Tendsto (fun n => A (φ n) η) atTop (𝓝 (p η)) :=
    (continuous_apply η).continuousAt.tendsto.comp hlim
  have hstation (η : Configuration N) : push p η = p η := by
    have hshift (n : ℕ) : push (A n) η - A n η = ((n+1:ℕ):ℝ)⁻¹ * (m (n+1) η - m 0 η) := by
      have he : push (A n) η = ((n+1:ℕ):ℝ)⁻¹ * ∑ j ∈ Finset.range (n+1), m (j+1) η := by
        simp only [push,A,mul_assoc,Finset.sum_mul,← Finset.mul_sum,hm]
        rw [Finset.sum_comm]
      rw [he]
      dsimp only [A]
      rw [← mul_sub]
      have hs (k : ℕ) : (∑ j ∈ Finset.range k, m (j+1) η) - (∑ j ∈ Finset.range k, m j η) = m k η - m 0 η := by
        induction k with
        | zero => simp
        | succ k ih => simp only [Finset.sum_range_succ]; linarith only [ih]
      rw [hs]
    have he (n : ℕ) : |push (A n) η - A n η| ≤ ((n+1:ℕ):ℝ)⁻¹ := by
      rw [hshift,abs_mul,abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (abs_le.mpr ⟨by linarith [h₀ (n+1) η,hle 0 η],
        by linarith [h₀ 0 η,hle (n+1) η]⟩)
    have hzero : Tendsto (fun n => |push (A (φ n)) η - A (φ n) η|) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => abs_nonneg _) (fun n => he (φ n))
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop))
    have hpush : Tendsto (fun n => push (A (φ n)) η) atTop (𝓝 (push p η)) :=
      tendsto_finsetSum _ (fun τ _ => (ht τ).mul_const (K τ η))
    have := tendsto_nhds_unique ((hpush.sub (ht η)).abs) hzero
    exact sub_eq_zero.mp (abs_eq_zero.mp this)
  have hps : ASEPStationaryLaw q S p := by
    refine ⟨fun η => (hp η).1,?_,?_⟩
    · have hh := tendsto_finsetSum Finset.univ (fun η _ => ht η)
      simp_rw [hA₁] at hh
      exact tendsto_nhds_unique hh tendsto_const_nhds
    · intro η
      let g : Configuration N → ℝ := fun x => if x = η then 1 else 0
      have hg (τ : Configuration N) : asepDrift q S g τ = (asepGenerator q (complexRates S) τ η).re := by
        simp [asepDrift,g,mul_ite]
      have hh := hstation η
      change (∑ τ, p τ * P g τ) = p η at hh
      simp only [P,asepUpdate_eq_drift,mul_add,Finset.sum_add_distrib,hg] at hh
      have h₁' : ∑ τ, p τ*g τ = p η := by simp [g,mul_ite]
      have h₂' : (∑ τ, p τ*(a*(asepGenerator q (complexRates S) τ η).re)) =
          a * ∑ τ, p τ * (asepGenerator q (complexRates S) τ η).re := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun τ _ => by ring
      rw [h₁',h₂'] at hh
      have hz : ∑ τ, p τ * (asepGenerator q (complexRates S) τ η).re = 0 :=
        (mul_eq_zero.mp (add_left_cancel (hh.trans (add_zero _).symm))).resolve_left ha.ne'
      have hh' := congrArg Complex.ofReal hz
      simpa only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_zero,ofReal_asepGenerator_re] using hh'
  have huniq : p = asepMass q S := asepMass_unique hS p hps
  have hA_expect (n : ℕ) : dir*(∑ τ, μ τ*f τ) ≤ dir*(∑ τ, A n τ*f τ) := by
    have he : (∑ τ, A n τ*f τ) = ((n+1:ℕ):ℝ)⁻¹ * ∑ j ∈ Finset.range (n+1), ∑ τ, m j τ*f τ := by
      simp only [A,mul_assoc,Finset.sum_mul,← Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [he]
    have hh := Finset.sum_le_sum (s := Finset.range (n+1)) (fun j _ => hind j f hf)
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hh
    have hbound := mul_le_mul_of_nonneg_left hh (show 0 ≤ ((n+1:ℕ):ℝ)⁻¹ by positivity)
    rw [← mul_assoc,inv_mul_cancel₀ (by positivity : ((n+1:ℕ):ℝ) ≠ 0),one_mul] at hbound
    refine hbound.trans_eq ?_
    simp only [Finset.mul_sum]
    ring
  unfold asepExpectation
  rw [← huniq]
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds
    ((tendsto_finsetSum _ (fun η _ => (ht η).mul_const (f η))).const_mul dir) fun n => hA_expect (φ n)

theorem asepExpectation_mono_rates {N : ℕ} {q : ℝ} {R S : BoundaryRates ℝ}
    (hR : physicalRates q R) (hS : physicalRates q S) (h : R.AttractiveLE S)
    {f : Configuration N → ℝ} (hf : Monotone f) : asepExpectation q R f ≤ asepExpectation q S f := by
  have hμ := asepMass_stationary (N := N) hR
  have H (g : Configuration N → ℝ) (hg : Monotone g) :
      0 ≤ (1:ℝ) * ∑ τ, asepMass q R τ*asepDrift q S g τ := by
    have he := Finset.sum_le_sum (s := Finset.univ) (fun τ _ => mul_le_mul_of_nonneg_left
      (asepUpdate_comparison (q := q) h (a := 1) zero_le_one hg τ) (hμ.1 τ))
    simp only [asepUpdate_eq_drift,one_mul,mul_add,Finset.sum_add_distrib,asepDrift_stationary hμ] at he ⊢
    linarith
  simpa only [one_mul,asepExpectation] using asepExpectation_of_drift hS hμ.1 hμ.2.1 1 H f hf

private theorem boundaryDrift_mul_sum_nonneg {N : ℕ} (i : Fin N) (μ f : Configuration N → ℝ)
    {a b : ℝ} (hf : Monotone f)
    (h : ∀ τ, b * μ (Function.update τ i true) ≤ a * μ (Function.update τ i false)) :
    0 ≤ ∑ τ, μ τ*(a*(f (Function.update τ i true)-f τ) + b*(f (Function.update τ i false)-f τ)) := by
  let F (τ : Configuration N) := μ τ*(a*(f (Function.update τ i true)-f τ) + b*(f (Function.update τ i false)-f τ))
  let e : Equiv.Perm (Configuration N) := {
    toFun := fun τ => Function.update τ i (!(τ i))
    invFun := fun τ => Function.update τ i (!(τ i))
    left_inv := fun τ => by ext j; by_cases h : j=i <;> simp [h]
    right_inv := fun τ => by ext j; by_cases h : j=i <;> simp [h] }
  have he (τ : Configuration N) : F τ + F (e τ) =
      (a*μ (Function.update τ i false)-b*μ (Function.update τ i true)) *
        (f (Function.update τ i true)-f (Function.update τ i false)) := by
    have hup (t : Bool) : Function.update (e τ) i t = Function.update τ i t := by
      change Function.update (Function.update τ i (!(τ i))) i t = _
      exact Function.update_idem _ _ _
    dsimp only [F]
    rw [hup,hup]
    change μ τ * (a*(f (Function.update τ i true)-f τ)+b*(f (Function.update τ i false)-f τ)) +
      μ (Function.update τ i (!(τ i))) * (a*(f (Function.update τ i true)-f (Function.update τ i (!(τ i)))) +
       b*(f (Function.update τ i false)- f (Function.update τ i (!(τ i))))) = _
    cases h : τ i with
    | false =>
      simp only [h,Bool.not_false]
      rw [show Function.update τ i false = τ by rw [← h,Function.update_eq_self]]
      ring
    | true =>
      simp only [h,Bool.not_true]
      rw [show Function.update τ i true = τ by rw [← h,Function.update_eq_self]]
      ring
  have hnonneg : 0 ≤ ∑ τ, (F τ + F (e τ)) := Finset.sum_nonneg fun τ _ => by
    rw [he]
    exact mul_nonneg (sub_nonneg.mpr (h τ)) (sub_nonneg.mpr
      (hf ((update_false_le i τ).trans (le_update_true i τ))))
  rw [Finset.sum_add_distrib,Equiv.sum_comp e F] at hnonneg
  linarith only [hnonneg]

theorem asepExpectation_mono_of_boundary_currents {N : ℕ} {q : ℝ} {R S : BoundaryRates ℝ}
    (hR : physicalRates q R) (hS : physicalRates q S)
    (hl : ∀ i : Fin N, i.val = 0 → ∀ τ,
      (S.γ-R.γ)*asepMass q R (Function.update τ i true) ≤ (S.α-R.α)*asepMass q R (Function.update τ i false))
    (hr : ∀ i : Fin N, i.val+1 = N → ∀ τ,
      (S.β-R.β)*asepMass q R (Function.update τ i true) ≤ (S.δ-R.δ)*asepMass q R (Function.update τ i false))
    {f : Configuration N → ℝ} (hf : Monotone f) : asepExpectation q R f ≤ asepExpectation q S f := by
  have hμ := asepMass_stationary (N := N) hR
  let μ : Configuration N → ℝ := asepMass q R
  have H (g : Configuration N → ℝ) (hg : Monotone g) : 0 ≤ (1:ℝ)*∑ τ, μ τ*asepDrift q S g τ := by
    have h0 : ∑ τ, μ τ*asepDrift q R g τ = 0 := asepDrift_stationary hμ g
    suffices 0 ≤ (∑ τ, μ τ*asepDrift q S g τ) - ∑ τ, μ τ*asepDrift q R g τ by
      simpa only [h0,sub_zero,one_mul] using this
    simp only [← Finset.sum_sub_distrib,← mul_sub]
    have he (τ : Configuration N) : asepDrift q S g τ - asepDrift q R g τ =
        ∑ i : Fin N,
          ((if i.val = 0 then (S.α-R.α)*(g (Function.update τ i true)-g τ) +
              (S.γ-R.γ)*(g (Function.update τ i false)-g τ) else 0) +
          (if i.val+1 = N then (S.δ-R.δ)*(g (Function.update τ i true)-g τ) +
              (S.β-R.β)*(g (Function.update τ i false)-g τ) else 0)) := by
      simp only [asepDrift,sum_asepGenerator_apply,asepBudget,add_mul]
      have he' (T : BoundaryRates ℝ) : boundaryActions T g τ -
          boundaryActions (N := N) T (fun _ => 1) (fun _ => false)*g τ =
          ∑ i : Fin N, ((if i.val = 0 then T.α*(g (Function.update τ i true)-g τ)+
              T.γ*(g (Function.update τ i false)-g τ) else 0) +
            (if i.val+1=N then T.δ*(g (Function.update τ i true)-g τ)+
              T.β*(g (Function.update τ i false)-g τ) else 0)) := by
        unfold boundaryActions
        simp only [Finset.sum_mul,← Finset.sum_sub_distrib,mul_one]
        exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      rw [show bulkActions q g τ + boundaryActions S g τ -
          (bulkActions q (fun _ => 1) (fun _ => false)*g τ +
            boundaryActions S (fun _ => 1) (fun _ => false)*g τ) -
          (bulkActions q g τ + boundaryActions R g τ -
          (bulkActions q (fun _ => 1) (fun _ => false)*g τ+
           boundaryActions R (fun _ => 1) (fun _ => false)*g τ)) =
        (boundaryActions S g τ-boundaryActions S (fun _ => 1) (fun _ => false)*g τ) -
        (boundaryActions R g τ-boundaryActions R (fun _ => 1) (fun _ => false)*g τ) by ring]
      rw [he',he',← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    simp_rw [he,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_nonneg
    intro i _
    simp only [mul_add,Finset.sum_add_distrib]
    apply add_nonneg
    · by_cases h : i.val = 0
      · simp only [h,ite_true]
        exact boundaryDrift_mul_sum_nonneg i μ g hg (hl i h)
      · simp [h]
    · by_cases h : i.val+1 = N
      · simp only [h,ite_true]
        exact boundaryDrift_mul_sum_nonneg i μ g hg (hr i h)
      · simp [h]
  simpa only [one_mul,asepExpectation,μ] using asepExpectation_of_drift hS hμ.1 hμ.2.1 1 H f hf

end KPZJT
