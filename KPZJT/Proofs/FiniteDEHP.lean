import KPZJT.Proofs.FiniteTree
import Mathlib.Data.List.TakeDrop

open scoped BigOperators

namespace KPZJT

private def swapSites {N : ℕ} (i j : Fin N) (τ : Configuration N) : Configuration N :=
  Function.update (Function.update τ i (τ j)) j (τ i)

private theorem swapSites_involutive {N : ℕ} (i j : Fin N) :
    Function.Involutive (swapSites i j) := by
  intro τ
  by_cases hij : i = j
  · subst j
    simp [swapSites]
  · funext k
    by_cases hki : k = i
    · subst k
      simp [swapSites, Function.update_of_ne hij]
    · by_cases hkj : k = j
      · subst k
        simp [swapSites, Function.update_of_ne hij]
      · simp [swapSites, Function.update_of_ne hki, Function.update_of_ne hkj]

private def flipSite {N : ℕ} (i : Fin N) (τ : Configuration N) : Configuration N :=
  Function.update τ i (!(τ i))

private theorem flipSite_involutive {N : ℕ} (i : Fin N) : Function.Involutive (flipSite i) := by
  intro τ
  simp [flipSite, Function.update_idem]

private theorem sum_involutive_move {V : Type*} [Fintype V] [DecidableEq V]
    (f : V → V) (hf : Function.Involutive f) (w g : V → ℂ) (η : V) :
    (∑ τ, w τ * g τ * ((if η = f τ then (1 : ℂ) else 0) - (if η = τ then 1 else 0))) =
      w (f η) * g (f η) - w η * g η := by
  have h (τ : V) : η = f τ ↔ τ = f η := by
    constructor
    · intro heq
      rw [heq, hf]
    · intro heq
      rw [heq, hf]
  simp only [mul_sub, Finset.sum_sub_distrib, h, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem ofFn_update_site {N : ℕ} (η : Configuration N) (i : Fin N) (x : Bool) :
    List.ofFn (Function.update η i x) = (List.ofFn η).set i.val x := by
  apply List.ext_getElem (by simp)
  intro j _ _
  simp only [List.getElem_ofFn, List.getElem_set, Function.update_apply]
  by_cases h : i.val = j
  · subst j
    simp
  · have hj : ∀ hbound : j < N, (⟨j, hbound⟩ : Fin N) ≠ i := by
      intro _ heq
      exact h ((congrArg Fin.val heq).symm)
    simp [h, hj]

private theorem adjacentContext {m : ℕ} (η : Configuration (m+1)) (i : Fin m) :
    let word := List.ofFn η
    let l := word.take i.val
    let r := word.drop (i.val + 2)
    word = l ++ ([η i.castSucc, η i.succ] ++ r) ∧
    List.ofFn (swapSites i.castSucc i.succ η) = l ++ ([η i.succ, η i.castSucc] ++ r) ∧
    word.eraseIdx i.val = l ++ ([η i.succ] ++ r) ∧
    word.eraseIdx (i.val+1) = l ++ ([η i.castSucc] ++ r) := by
  dsimp only
  let word := List.ofFn η
  let l := word.take i.val
  let r := word.drop (i.val + 2)
  have hleft : i.val < word.length := by simp [word]
  have hright : i.val + 1 < word.length := by simp [word]
  have hl : l.length = i.val := List.length_take_of_le hleft.le
  have heq : word = l ++ ([η i.castSucc, η i.succ] ++ r) := by
    calc
      word = l ++ word.drop i.val := (List.take_append_drop _ _).symm
      _ = _ := by
        rw [List.drop_eq_getElem_cons hleft, List.drop_eq_getElem_cons hright]
        simp only [word, List.getElem_ofFn]
        rfl
  refine ⟨heq, ?_, ?_, ?_⟩
  · unfold swapSites
    rw [ofFn_update_site, ofFn_update_site]
    change (word.set i.val (η i.succ)).set (i.val+1) (η i.castSucc) = _
    rw [heq, List.set_append_right _ _ (show l.length ≤ i.val by omega)]
    simp only [hl, Nat.sub_self, List.cons_append, List.nil_append, List.set_cons_zero]
    rw [List.set_append_right _ _ (show l.length ≤ i.val + 1 by omega), hl]
    simp [l, r, word]
  · change word.eraseIdx i.val = _
    rw [heq, List.eraseIdx_append_of_length_le (show l.length ≤ i.val by omega)]
    rw [hl, Nat.sub_self]
    rfl
  · change word.eraseIdx (i.val+1) = _
    rw [heq, List.eraseIdx_append_of_length_le (show l.length ≤ i.val + 1 by omega)]
    rw [hl, Nat.add_sub_cancel_left]
    rfl

private theorem siteContext {N : ℕ} (η : Configuration N) (i : Fin N) :
    let word := List.ofFn η
    let l := word.take i.val
    let r := word.drop (i.val + 1)
    word = l ++ (η i :: r) ∧
    List.ofFn (flipSite i η) = l ++ ((!(η i)) :: r) ∧
    word.eraseIdx i.val = l ++ r := by
  dsimp only
  have hi : i.val < (List.ofFn η).length := by simp
  refine ⟨?_, ?_, List.eraseIdx_eq_take_drop_succ _ _⟩
  · conv_lhs => rw [← List.take_append_drop i.val (List.ofFn η)]
    rw [List.drop_eq_getElem_cons hi, List.getElem_ofFn]
  · simp only [flipSite, ofFn_update_site, List.set_eq_take_append_cons_drop, hi, ite_true]

private noncomputable def exchangeRate {N : ℕ} (q : ℂ) (η : Configuration N) (i j : Fin N) : ℂ :=
  if η i && !(η j) then 1 else if η j && !(η i) then q else 0

private noncomputable def leftFlipRate (R : BoundaryRates ℂ) (x : Bool) : ℂ :=
  if x then R.γ else R.α

private noncomputable def rightFlipRate (R : BoundaryRates ℂ) (x : Bool) : ℂ :=
  if x then R.β else R.δ

private noncomputable def deletionFlux {N : ℕ} (w : List Bool → ℂ) (η : Configuration N)
    (i : Fin N) : ℂ :=
  if η i then w ((List.ofFn η).eraseIdx i.val) else -w ((List.ofFn η).eraseIdx i.val)

private theorem bulkContribution_eq_deletionFlux {m : ℕ} (q c : ℂ) (w : List Bool → ℂ)
    (hbulk : ∀ l r, w (l ++ [true, false] ++ r) - q * w (l ++ [false, true] ++ r) =
      c * (w (l ++ [true] ++ r) + w (l ++ [false] ++ r)))
    (η : Configuration (m+1)) (i : Fin m) :
    w (List.ofFn (swapSites i.castSucc i.succ η)) * exchangeRate q (swapSites i.castSucc i.succ η)
          i.castSucc i.succ - w (List.ofFn η) * exchangeRate q η i.castSucc i.succ =
      c * (deletionFlux w η i.succ - deletionFlux w η i.castSucc) := by
  obtain ⟨hword, hswap, hleft, hright⟩ := adjacentContext η i
  let l := (List.ofFn η).take i.val
  let r := (List.ofFn η).drop (i.val+2)
  have hi : swapSites i.castSucc i.succ η i.castSucc = η i.succ := by
    simp [swapSites, Function.update_of_ne i.castSucc_lt_succ.ne]
  have hj : swapSites i.castSucc i.succ η i.succ = η i.castSucc := by simp [swapSites]
  simp only [deletionFlux, exchangeRate, Fin.val_castSucc, Fin.val_succ, hi, hj]
  nth_rw 1 [hword]
  rw [hswap, hleft, hright]
  have hlocal := hbulk l r
  simp only [List.append_assoc] at hlocal
  cases η i.castSucc <;> cases η i.succ <;> simp only [Bool.not_false,
    Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false, ite_true,
    mul_zero, mul_one, sub_self, sub_neg_eq_add]
  · linear_combination hlocal
  · linear_combination -hlocal

private theorem leftContribution_eq_deletionFlux {m : ℕ} (R : BoundaryRates ℂ) (c : ℂ)
    (w : List Bool → ℂ) (hleft : ∀ r, R.α * w (false :: r) - R.γ * w (true :: r) = c * w r)
    (η : Configuration (m+1)) :
    w (List.ofFn (flipSite 0 η)) * leftFlipRate R (flipSite 0 η 0) -
      w (List.ofFn η) * leftFlipRate R (η 0) = c * deletionFlux w η 0 := by
  obtain ⟨hw, hf, he⟩ := siteContext η 0
  simp only [Fin.val_zero, List.take_zero, List.nil_append] at hw hf he
  have hflip : flipSite 0 η 0 = !(η 0) := Function.update_self _ _ _
  simp only [leftFlipRate, deletionFlux, Fin.val_zero, hflip]
  nth_rw 1 [hw]
  rw [hf, he]
  have h := hleft ((List.ofFn η).drop 1)
  cases η 0 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ite_true, ite_false]
  · linear_combination -h
  · linear_combination h

private theorem rightContribution_eq_deletionFlux {m : ℕ} (R : BoundaryRates ℂ) (c : ℂ)
    (w : List Bool → ℂ) (hright : ∀ l, R.β * w (l ++ [true]) - R.δ * w (l ++ [false]) = c * w l)
    (η : Configuration (m+1)) :
    w (List.ofFn (flipSite (Fin.last m) η)) * rightFlipRate R (flipSite (Fin.last m) η (Fin.last m)) -
      w (List.ofFn η) * rightFlipRate R (η (Fin.last m)) = -(c * deletionFlux w η (Fin.last m)) := by
  obtain ⟨hw, hf, he⟩ := siteContext η (Fin.last m)
  have hd : (List.ofFn η).drop (m+1) = [] := by simp
  simp only [Fin.val_last, hd, List.append_nil] at hw hf he
  have hflip : flipSite (Fin.last m) η (Fin.last m) = !(η (Fin.last m)) := Function.update_self _ _ _
  simp only [rightFlipRate, deletionFlux, Fin.val_last, hflip]
  nth_rw 1 [hw]
  rw [hf, he]
  have h := hright ((List.ofFn η).take m)
  cases η (Fin.last m) <;> simp only [Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ite_true, ite_false]
  · linear_combination h
  · linear_combination -h

private def moveDifference {V : Type*} [DecidableEq V] (f : V → V) (τ η : V) : ℂ :=
  (if η = f τ then 1 else 0) - (if η = τ then 1 else 0)

private theorem asepGenerator_split_moves {N : ℕ} (q : ℂ) (R : BoundaryRates ℂ)
    (τ η : Configuration N) : asepGenerator q R τ η =
      (∑ i : Fin N, ∑ j : Fin N, (if j.val = i.val + 1 then exchangeRate q τ i j else 0) *
        moveDifference (swapSites i j) τ η) +
      (∑ i : Fin N, (if i.val = 0 then leftFlipRate R (τ i) else 0) *
        moveDifference (flipSite i) τ η) +
      (∑ i : Fin N, (if i.val + 1 = N then rightFlipRate R (τ i) else 0) *
        moveDifference (flipSite i) τ η) := by
  simp only [asepGenerator, exchangeRate, leftFlipRate, rightFlipRate, moveDifference,
    swapSites, flipSite, ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, add_assoc]
  rfl

private theorem sum_weightedBulk {N : ℕ} (q : ℂ) (w : Configuration N → ℂ)
    (η : Configuration N) :
    (∑ τ : Configuration N, ∑ i : Fin N, ∑ j : Fin N,
      (w τ * (if j.val = i.val + 1 then exchangeRate q τ i j else 0)) *
        moveDifference (swapSites i j) τ η) =
      ∑ i : Fin N, ∑ j : Fin N, if j.val = i.val + 1 then
        w (swapSites i j η) * exchangeRate q (swapSites i j η) i j - w η * exchangeRate q η i j
      else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  unfold moveDifference
  rw [sum_involutive_move _ (swapSites_involutive i j)]
  split_ifs <;> simp

private theorem sum_weightedFlips {N : ℕ} (w : Configuration N → ℂ)
    (rates : Fin N → Configuration N → ℂ) (η : Configuration N) :
    (∑ τ : Configuration N, ∑ i : Fin N, (w τ * rates i τ) * moveDifference (flipSite i) τ η) =
      ∑ i : Fin N, (w (flipSite i η) * rates i (flipSite i η) - w η * rates i η) := by
  classical
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    sum_involutive_move _ (flipSite_involutive i) w (rates i) η

private theorem sum_weightedGenerator {N : ℕ} (q : ℂ) (R : BoundaryRates ℂ)
    (w : Configuration N → ℂ) (η : Configuration N) :
    (∑ τ : Configuration N, w τ * asepGenerator q R τ η) =
      (∑ i : Fin N, ∑ j : Fin N, if j.val = i.val + 1 then
        w (swapSites i j η) * exchangeRate q (swapSites i j η) i j - w η * exchangeRate q η i j
      else 0) +
      (∑ i : Fin N, if i.val = 0 then
        w (flipSite i η) * leftFlipRate R (flipSite i η i) - w η * leftFlipRate R (η i) else 0) +
      (∑ i : Fin N, if i.val + 1 = N then
        w (flipSite i η) * rightFlipRate R (flipSite i η i) - w η * rightFlipRate R (η i) else 0) := by
  simp_rw [asepGenerator_split_moves, mul_add, Finset.sum_add_distrib, Finset.mul_sum, ← mul_assoc]
  rw [sum_weightedBulk q w η,
    sum_weightedFlips w (fun i τ => if i.val = 0 then leftFlipRate R (τ i) else 0) η,
    sum_weightedFlips w (fun i τ => if i.val + 1 = N then rightFlipRate R (τ i) else 0) η]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  · apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp

theorem sum_dehp_weight_generator {N : ℕ} (hN : 0 < N) (q : ℂ) (R : BoundaryRates ℂ)
    (c : ℂ) (w : List Bool → ℂ)
    (hbulk : ∀ l r, w (l ++ [true, false] ++ r) - q * w (l ++ [false, true] ++ r) =
      c * (w (l ++ [true] ++ r) + w (l ++ [false] ++ r)))
    (hleft : ∀ r, R.α * w (false :: r) - R.γ * w (true :: r) = c * w r)
    (hright : ∀ l, R.β * w (l ++ [true]) - R.δ * w (l ++ [false]) = c * w l)
    (η : Configuration N) : (∑ τ : Configuration N, w (List.ofFn τ) * asepGenerator q R τ η) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [sum_weightedGenerator]
  let J := deletionFlux w η
  have hbulkSum : (∑ i : Fin (m+1), ∑ j : Fin (m+1), if j.val = i.val + 1 then
      w (List.ofFn (swapSites i j η)) * exchangeRate q (swapSites i j η) i j -
        w (List.ofFn η) * exchangeRate q η i j else 0) =
    c * (J (Fin.last m) - J 0) := by
    rw [Fin.sum_univ_castSucc]
    have hlast (j : Fin (m+1)) : j.val ≠ (Fin.last m).val + 1 := by simp; omega
    simp only [hlast, ite_false, Finset.sum_const_zero, add_zero]
    have hbulk_i (i : Fin m) : (∑ j : Fin (m+1), if j.val = i.castSucc.val + 1 then
        w (List.ofFn (swapSites i.castSucc j η)) * exchangeRate q (swapSites i.castSucc j η) i.castSucc j -
          w (List.ofFn η) * exchangeRate q η i.castSucc j else 0) =
      c * (J i.succ - J i.castSucc) := by
      have hj (j : Fin (m+1)) : j.val = i.castSucc.val + 1 ↔ j = i.succ := by
        simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
      simp only [hj, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact bulkContribution_eq_deletionFlux q c w hbulk η i
    rw [Finset.sum_congr rfl (fun i _ => hbulk_i i), ← Finset.mul_sum, Finset.sum_sub_distrib]
    have hs := Fin.sum_univ_succ J
    have hc := Fin.sum_univ_castSucc J
    congr 1
    linear_combination hc - hs
  have hleft0 (i : Fin (m+1)) : i.val = 0 ↔ i = 0 := by simp only [Fin.ext_iff, Fin.val_zero]
  have hright0 (i : Fin (m+1)) : i.val + 1 = m+1 ↔ i = Fin.last m := by
    simp only [Fin.ext_iff, Fin.val_last, Nat.add_right_cancel_iff]
  simp only [hbulkSum, hleft0, hright0, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [leftContribution_eq_deletionFlux R c w hleft η, rightContribution_eq_deletionFlux R c w hright η]
  dsimp only [J]
  ring

noncomputable def dehpNormalizer (N : ℕ) (w : List Bool → ℂ) : ℂ :=
  ∑ τ : Configuration N, w (List.ofFn τ)

theorem dehpNormalizer_ne_zero {q : ℝ} {R : BoundaryRates ℝ} (hR : physicalRates q R)
    {c : ℂ} (hc : c ≠ 0) (w : List Bool → ℂ) (hbase : w [] ≠ 0)
    (hbulk : ∀ l r, w (l ++ [true, false] ++ r) - (q : ℂ) * w (l ++ [false, true] ++ r) =
      c * (w (l ++ [true] ++ r) + w (l ++ [false] ++ r)))
    (hleft : ∀ r, (R.α : ℂ) * w (false :: r) - (R.γ : ℂ) * w (true :: r) = c * w r)
    (hright : ∀ l, (R.β : ℂ) * w (l ++ [true]) - (R.δ : ℂ) * w (l ++ [false]) = c * w l)
    (N : ℕ) : dehpNormalizer N w ≠ 0 := by
  induction N with
  | zero => simpa [dehpNormalizer] using hbase
  | succ N ih =>
    intro hz
    have hstat := sum_dehp_weight_generator N.succ_pos (q : ℂ) (complexRates R) c w
      hbulk hleft hright
    have hzero (τ : Configuration (N+1)) : w (List.ofFn τ) = 0 := by
      have h := stationaryWeights_eq_mass_mul hR (fun τ => w (List.ofFn τ)) hstat τ
      rwa [← dehpNormalizer, hz, zero_mul] at h
    apply ih
    apply Finset.sum_eq_zero
    intro τ _
    have hE : w (false :: List.ofFn τ) = 0 := by
      simpa only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ] using hzero (Fin.cons false τ)
    have hD : w (true :: List.ofFn τ) = 0 := by
      simpa only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ] using hzero (Fin.cons true τ)
    have h := hleft (List.ofFn τ)
    rw [hE, hD, mul_zero, mul_zero, sub_self] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hc

theorem wordWeights_eq_of_stationary_and_leftBoundary {q : ℝ} {R : BoundaryRates ℝ}
    (hR : physicalRates q R) {c : ℂ} (hc : c ≠ 0) {w v : List Bool → ℂ}
    (hbase : w [] = v []) (hwn : ∀ N, dehpNormalizer N w ≠ 0)
    (hws : ∀ {N : ℕ}, 0 < N → ∀ η : Configuration N,
      ∑ τ : Configuration N, w (List.ofFn τ) * asepGenerator q (complexRates R) τ η = 0)
    (hvs : ∀ {N : ℕ}, 0 < N → ∀ η : Configuration N,
      ∑ τ : Configuration N, v (List.ofFn τ) * asepGenerator q (complexRates R) τ η = 0)
    (hwl : ∀ r, (R.α : ℂ) * w (false :: r) - (R.γ : ℂ) * w (true :: r) = c * w r)
    (hvl : ∀ r, (R.α : ℂ) * v (false :: r) - (R.γ : ℂ) * v (true :: r) = c * v r) :
    w = v := by
  have hnormalizer (N : ℕ) : dehpNormalizer N w = dehpNormalizer N v := by
    induction N with
    | zero => simpa [dehpNormalizer] using hbase
    | succ N ih =>
      let leftMass (τ : Configuration N) : ℂ :=
        (R.α : ℂ) * (asepMass q R (Fin.cons false τ) : ℂ) -
          (R.γ : ℂ) * (asepMass q R (Fin.cons true τ) : ℂ)
      have hRec (W : List Bool → ℂ)
          (hs : ∀ η : Configuration (N+1),
            ∑ τ : Configuration (N+1), W (List.ofFn τ) * asepGenerator q (complexRates R) τ η = 0)
          (hl : ∀ r, (R.α : ℂ) * W (false :: r) - (R.γ : ℂ) * W (true :: r) = c * W r) :
          (∑ τ : Configuration N, leftMass τ) * dehpNormalizer (N+1) W = c * dehpNormalizer N W := by
        rw [Finset.sum_mul]
        conv_rhs => rw [dehpNormalizer, Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        have hf := stationaryWeights_eq_mass_mul hR (fun τ => W (List.ofFn τ)) hs (Fin.cons false τ)
        have ht := stationaryWeights_eq_mass_mul hR (fun τ => W (List.ofFn τ)) hs (Fin.cons true τ)
        change _ = dehpNormalizer (N+1) W * _ at hf ht
        simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ] at hf ht
        rw [← hl, hf, ht]
        dsimp [leftMass]
        ring
      have hw := hRec w (hws N.succ_pos) hwl
      have hv := hRec v (hvs N.succ_pos) hvl
      have hM : (∑ τ : Configuration N, leftMass τ) ≠ 0 := by
        intro hz
        rw [hz, zero_mul] at hw
        exact mul_ne_zero hc (hwn N) hw.symm
      exact mul_left_cancel₀ hM (hw.trans ((congrArg (c * ·) ih).trans hv.symm))
  funext word
  cases word with
  | nil => exact hbase
  | cons b word =>
    let τ := (b :: word).get
    have hn : 0 < (b :: word).length := by simp
    have hw := stationaryWeights_eq_mass_mul hR (fun τ => w (List.ofFn τ))
      (hws hn) τ
    have hv := stationaryWeights_eq_mass_mul hR (fun τ => v (List.ofFn τ))
      (hvs hn) τ
    change w (List.ofFn τ) = dehpNormalizer _ w * _ at hw
    rw [hnormalizer] at hw
    simpa only [τ, List.ofFn_get] using hw.trans hv.symm

end KPZJT
