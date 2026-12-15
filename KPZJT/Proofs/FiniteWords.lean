import KPZJT.Proofs.FiniteOscillatorWeights
import KPZJT.Proofs.FinitePolynomial

open scoped BigOperators

namespace KPZJT

private def firstSites {N m : ℕ} (hm : m ≤ N) (τ : Configuration N) : Configuration m :=
  fun i => τ ⟨i.val, i.isLt.trans_le hm⟩

private def remainingSites {N m : ℕ} (hm : m ≤ N) (τ : Configuration N) : Configuration (N-m) :=
  fun i => τ ⟨m + i.val, by have := i.isLt; omega⟩

private theorem ofFn_split_sites {N m : ℕ} (hm : m ≤ N) (τ : Configuration N) :
    List.ofFn τ = List.ofFn (firstSites hm τ) ++ List.ofFn (remainingSites hm τ) := by
  apply List.ext_getElem (by simp [Nat.add_sub_of_le hm])
  intro i hi _
  by_cases h : i < m
  · rw [List.getElem_append_left (by simpa only [List.length_ofFn] using h)]
    simp only [List.getElem_ofFn, firstSites]
  · rw [List.getElem_append_right (by simpa only [List.length_ofFn] using le_of_not_gt h)]
    simp only [List.getElem_ofFn, List.length_ofFn, remainingSites]
    congr 1
    apply Fin.ext
    simp only
    omega

private theorem occupation_eq_count_take {N : ℕ} (τ : Configuration N) (k : ℕ) :
    occupation τ k = ((List.ofFn τ).take k).count true := by
  induction N generalizing k with
  | zero => simp [occupation]
  | succ N ih =>
    cases k with
    | zero => simp [occupation]
    | succ k =>
      rw [occupation, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.zero_lt_succ, true_and, Fin.val_succ, Nat.add_lt_add_iff_right,
        List.ofFn_succ, List.take_succ_cons, List.count_cons]
      rw [← ih (fun i => τ i.succ) k]
      by_cases h : τ 0 = true <;> simp [h, occupation, add_comm]

private theorem occupation_shift {N m : ℕ} (hm : m ≤ N) (τ : Configuration N) (k : ℕ) :
    occupation τ (m+k) = occupation τ m + occupation (remainingSites hm τ) k := by
  simp only [occupation_eq_count_take]
  rw [ofFn_split_sites hm τ, List.take_append, List.take_append]
  simp only [List.length_ofFn, Nat.add_sub_cancel_left, Nat.sub_self, List.take_zero,
    List.append_nil, List.count_append]
  have hlen : (List.ofFn (firstSites hm τ)).length = m := List.length_ofFn
  have hmk : (List.ofFn (firstSites hm τ)).length ≤ m + k := hlen.le.trans (Nat.le_add_right _ _)
  rw [List.take_of_length_le hmk, List.take_of_length_le hlen.le]

private theorem discreteHeight_shift {N m : ℕ} (hm : m ≤ N) (τ : Configuration N) (k : ℕ) :
    discreteHeight τ (m+k) = discreteHeight τ m + discreteHeight (remainingSites hm τ) k := by
  simp only [discreteHeight, occupation_shift hm, Nat.cast_add]
  ring

private theorem wordTiltFactor_append (a b : List ℂ) (x y : List Bool) (h : a.length = x.length) :
    wordTiltFactor (a ++ b) (x ++ y) = wordTiltFactor a x * wordTiltFactor b y := by
  rw [wordTiltFactor, List.zipWith_append h, List.prod_append]
  rfl

private theorem sum_wordSigns (x : List Bool) :
    (x.map (fun b => if b then (1 : ℤ) else -1)).sum = 2 * (x.count true : ℤ) - x.length := by
  induction x with
  | nil => simp
  | cons b x ih => cases b <;> simp [ih] <;> omega

private theorem wordTiltFactor_replicate (s : ℂ) (x : List Bool) :
    wordTiltFactor (List.replicate x.length s) x = Complex.exp
      (-(s * (((x.map (fun b => if b then (1 : ℤ) else -1)).sum : ℤ) : ℂ))) := by
  induction x with
  | nil => simp [wordTiltFactor]
  | cons b x ih =>
    simp only [wordTiltFactor, List.length_cons, List.replicate_succ, List.zipWith_cons_cons,
      List.prod_cons] at ih ⊢
    rw [ih]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.map_cons, List.sum_cons, Int.cast_add,
      Int.cast_neg, Int.cast_one]
    · rw [← Complex.exp_add]
      congr 1
      ring
    · rw [← Complex.exp_add]
      congr 1
      ring

private theorem wordTiltFactor_firstSites {N m : ℕ} (hm : m ≤ N) (s : ℂ) (τ : Configuration N) :
    wordTiltFactor (List.replicate m s) (List.ofFn (firstSites hm τ)) =
      Complex.exp (-(s * (discreteHeight τ m : ℂ))) := by
  have hcount : occupation τ m = (List.ofFn (firstSites hm τ)).count true := by
    rw [occupation_eq_count_take, ofFn_split_sites hm τ, List.take_append_of_le_length]
    · rw [List.take_of_length_le (by simp)]
    · simp
  have h := wordTiltFactor_replicate s (List.ofFn (firstSites hm τ))
  rw [List.length_ofFn, sum_wordSigns, List.length_ofFn, ← hcount, ← discreteHeight] at h
  exact h

private def firstCut {N d : ℕ} (p : FinitePartition N (d+1)) : ℕ := p.k (Fin.succ 0)

private theorem firstCut_le_last {N d : ℕ} (p : FinitePartition N (d+1)) : firstCut p ≤ N := by
  exact (p.strict.monotone (Fin.le_last (Fin.succ 0))).trans_eq p.last

private theorem firstCut_le_succ {N d : ℕ} (p : FinitePartition N (d+1)) (i : Fin (d+1)) :
    firstCut p ≤ p.k i.succ := p.strict.monotone (Fin.succ_le_succ_iff.mpr (Fin.zero_le _))

private def tailPartition {N d : ℕ} (p : FinitePartition N (d+1)) :
    FinitePartition (N - firstCut p) d where
  k i := p.k i.succ - firstCut p
  first := Nat.sub_self _
  last := by
    have h : (Fin.last d).succ = Fin.last (d+1) := Fin.ext rfl
    rw [h, p.last]
  strict := by
    intro i j hij
    have hij' := p.strict (Fin.succ_lt_succ_iff.mpr hij)
    have hm := firstCut_le_succ p i
    change p.k i.succ - firstCut p < p.k j.succ - firstCut p
    omega

private theorem tailPartition_endpoint {N d : ℕ} (p : FinitePartition N (d+1)) (i : Fin (d+1)) :
    p.k i.succ = firstCut p + (tailPartition p).k i := by
  exact (Nat.add_sub_of_le (firstCut_le_succ p i)).symm

private theorem tailPartition_blockSize {N d : ℕ} (p : FinitePartition N (d+1)) (i : Fin d) :
    blockSize (tailPartition p).k i = blockSize p.k i.succ := by
  have h₀ := firstCut_le_succ p i.castSucc
  have hi : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
  simp only [blockSize, tailPartition, ← hi]
  omega

private theorem blockTiltWord_cons {N d : ℕ} (p : FinitePartition N (d+1)) (s : Fin (d+1) → ℂ) :
    blockTiltWord (blockSize p.k) s = List.replicate (firstCut p) (s 0) ++
      blockTiltWord (blockSize (tailPartition p).k) (fun i => s i.succ) := by
  have hfirst : blockSize p.k 0 = firstCut p := by
    simp only [blockSize, firstCut, Fin.castSucc_zero, p.first, Nat.sub_zero]
  simp only [blockTiltWord, List.ofFn_succ, List.flatten_cons, hfirst, tailPartition_blockSize]

theorem blockTiltWord_length {N d : ℕ} (p : FinitePartition N d) (s : Fin d → ℂ) :
    (blockTiltWord (blockSize p.k) s).length = N := by
  induction d generalizing N with
  | zero =>
    have hN : N = 0 := p.last.symm.trans p.first
    simp [blockTiltWord, hN]
  | succ d ih =>
    rw [blockTiltWord_cons, List.length_append, List.length_replicate,
      ih (tailPartition p) (fun i => s i.succ)]
    exact Nat.add_sub_of_le (firstCut_le_last p)

private theorem heightObservable_cons {N d : ℕ} (p : FinitePartition N (d+1))
    (s : Fin (d+1) → ℂ) (τ : Configuration N) :
    heightObservable τ p.k s = Complex.exp (-(s 0 * (discreteHeight τ (firstCut p) : ℂ))) *
      heightObservable (remainingSites (firstCut_le_last p) τ) (tailPartition p).k (fun i => s i.succ) := by
  let tail := remainingSites (firstCut_le_last p) τ
  have h0 : discreteHeight τ 0 = 0 := by simp [discreteHeight, occupation]
  have htail (i : Fin (d+1)) : discreteHeight τ (p.k i.succ) =
      discreteHeight τ (firstCut p) + discreteHeight tail ((tailPartition p).k i) := by
    rw [tailPartition_endpoint p i]
    exact discreteHeight_shift (firstCut_le_last p) τ ((tailPartition p).k i)
  unfold heightObservable
  rw [Fin.sum_univ_succ]
  simp only [Fin.castSucc_zero, p.first, h0, Int.cast_zero, sub_zero, firstCut]
  rw [← Complex.exp_add]
  congr 1
  have hsum : (∑ i : Fin d, s i.succ *
      ((discreteHeight τ (p.k i.succ.succ) : ℂ) - (discreteHeight τ (p.k i.succ.castSucc) : ℂ))) =
      ∑ i : Fin d, s i.succ * ((discreteHeight tail ((tailPartition p).k i.succ) : ℂ) -
        (discreteHeight tail ((tailPartition p).k i.castSucc) : ℂ)) := by
    apply Finset.sum_congr rfl
    intro i _
    have hi : i.succ.castSucc = i.castSucc.succ := Fin.ext rfl
    rw [hi, htail i.succ, htail i.castSucc]
    push_cast
    ring
  rw [hsum]
  exact neg_add _ _

theorem wordTiltFactor_blockTiltWord {N d : ℕ} (p : FinitePartition N d) (s : Fin d → ℂ)
    (τ : Configuration N) :
    wordTiltFactor (blockTiltWord (blockSize p.k) s) (List.ofFn τ) = heightObservable τ p.k s := by
  induction d generalizing N with
  | zero => simp [blockTiltWord, wordTiltFactor, heightObservable]
  | succ d ih =>
    rw [blockTiltWord_cons, ofFn_split_sites (firstCut_le_last p) τ]
    rw [wordTiltFactor_append _ _ _ _ (by simp), wordTiltFactor_firstSites]
    rw [ih (tailPartition p) (fun i => s i.succ)]
    exact (heightObservable_cons p s τ).symm

theorem wordTiltFactor_zero (N : ℕ) (sites : List Bool) :
    wordTiltFactor (List.replicate N (0 : ℂ)) sites = 1 := by
  induction N generalizing sites with
  | zero => simp [wordTiltFactor]
  | succ N ih =>
    cases sites with
    | nil => simp [wordTiltFactor]
    | cons b sites =>
      unfold wordTiltFactor at ih ⊢
      cases b <;> simp [List.replicate_succ, ih]

private theorem liftedMatrixElement_eq_massSum {N : ℕ} (hN : 0 < N) {q : ℝ} {R : BoundaryRoots}
    (hR : physicalRoots q R) (hO : oscillatorConvergenceDomain R) (word : List ℂ)
    (hlen : word.length = N) :
    liftedMatrixElement q R word = (oscillatorScale q : ℂ)^N * dehpNormalizer N (oscillatorWeight q R) *
      (∑ τ : Configuration N, (asepMass q (rootRates q R) τ : ℂ) * wordTiltFactor word (List.ofFn τ)) := by
  subst N
  rw [liftedMatrixElement_eq_weightedWordSum hR hO]
  simp_rw [oscillatorWeight_eq_dehpNormalizer_mul hN hR hO]
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  ring

private theorem oscillator_liftedAgreement {N d : ℕ} (hN : 0 < N) (p : FinitePartition N d)
    {q : ℝ} {R : BoundaryRoots} (hR : physicalRoots q R) (hO : oscillatorConvergenceDomain R)
    (s : Fin d → ℂ) :
    let word := blockTiltWord (blockSize p.k) s
    let unweighted := List.replicate N (0 : ℂ)
    Summable (liftedAbsoluteSlice q R word) ∧ Summable (liftedAbsoluteSlice q R unweighted) ∧
      liftedMatrixElement q R unweighted ≠ 0 ∧
      continuedTransferRatio (N := N) q (complexRates (rootRates q R)) p.k s =
        liftedMatrixElement q R word / liftedMatrixElement q R unweighted := by
  let word := blockTiltWord (blockSize p.k) s
  let unweighted := List.replicate N (0 : ℂ)
  let c := (oscillatorScale q : ℂ)^N * dehpNormalizer N (oscillatorWeight q R)
  have hscale : (oscillatorScale q : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (Real.sqrt_pos.2 (sub_pos.mpr hR.2.1)).ne'
  have hc : c ≠ 0 := mul_ne_zero (pow_ne_zero _ hscale) (oscillatorWeight_normalizer_ne_zero hR hO N)
  have hnum : liftedMatrixElement q R word =
      c * stationaryHeightTransform (N := N) q (rootRates q R) p.k s := by
    rw [liftedMatrixElement_eq_massSum hN hR hO word (blockTiltWord_length p s)]
    simp_rw [word, wordTiltFactor_blockTiltWord, stationaryHeightTransform, c]
  have hden : liftedMatrixElement q R unweighted = c := by
    rw [liftedMatrixElement_eq_massSum hN hR hO unweighted (by simp [unweighted])]
    simp only [unweighted, wordTiltFactor_zero, mul_one, ← Complex.ofReal_sum,
      sum_asepMass_eq_one (rootRates_physical hR), Complex.ofReal_one, c]
  refine ⟨summable_liftedAbsoluteSlice hR.1 hR.2.1 R hO word,
    summable_liftedAbsoluteSlice hR.1 hR.2.1 R hO unweighted, hden ▸ hc, ?_⟩
  rw [← stationaryHeightTransform_eq_continuedTransferRatio, hnum, hden]
  rw [mul_comm c, mul_div_cancel_right₀ _ hc]

theorem finiteTransfer : FiniteTransferClaim := by
  intro N d hN p q R hR s
  have hRates := rootRates_physical hR
  exact ⟨asepMass_stationary hRates, asepMass_unique hRates, treeNormalizer_re_pos hRates,
    rationalTransfer_of_liftedAgreement p hR.1 hR.2.1 s (fun _ h hO =>
      oscillator_liftedAgreement hN p h hO s),
    stationaryHeightTransform_eq_continuedTransferRatio _ _ _ _⟩

noncomputable def occupationWordFactor (tilts : List ℂ) (sites : List Bool) : ℂ :=
  (List.zipWith (fun t b => if b then t^2 else 1) tilts sites).prod

private theorem occupationWordFactor_append (a b : List ℂ) (x y : List Bool) (h : a.length = x.length) :
    occupationWordFactor (a ++ b) (x ++ y) = occupationWordFactor a x * occupationWordFactor b y := by
  rw [occupationWordFactor, List.zipWith_append h, List.prod_append]
  rfl

private theorem occupationWordFactor_replicate (t : ℂ) (sites : List Bool) :
    occupationWordFactor (List.replicate sites.length t) sites = t^(2*sites.count true) := by
  induction sites with
  | nil => simp [occupationWordFactor]
  | cons b sites ih =>
    unfold occupationWordFactor at ih ⊢
    rw [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, List.prod_cons, ih, List.count_cons]
    cases b
    · simp
    · simp
      rw [← pow_add]
      congr 1
      omega

theorem occupationWordFactor_blockTiltWord {N d : ℕ} (p : FinitePartition N d) (t : Fin d → ℂ)
    (τ : Configuration N) :
    occupationWordFactor (blockTiltWord (blockSize p.k) t) (List.ofFn τ) =
      ∏ i, t i^(2*blockOccupations τ p.k i) := by
  induction d generalizing N with
  | zero => simp [occupationWordFactor, blockTiltWord]
  | succ d ih =>
    let m := firstCut p
    let pre := firstSites (firstCut_le_last p) τ
    let tail := remainingSites (firstCut_le_last p) τ
    let p' := tailPartition p
    have hhead : blockOccupations τ p.k 0 = (List.ofFn pre).count true := by
      simp only [blockOccupations, Fin.castSucc_zero, p.first, occupation_eq_count_take,
        List.take_zero, List.count_nil, Nat.sub_zero]
      rw [ofFn_split_sites (firstCut_le_last p) τ, List.take_append_of_le_length]
      · exact congrArg (List.count true) (List.take_of_length_le (by simp [firstCut]))
      · simp [firstCut]
    have htail (i : Fin d) : blockOccupations τ p.k i.succ = blockOccupations tail p'.k i := by
      unfold blockOccupations
      have hi : i.succ.castSucc = i.castSucc.succ := Fin.ext rfl
      rw [hi, tailPartition_endpoint p i.succ, tailPartition_endpoint p i.castSucc,
        occupation_shift (firstCut_le_last p), occupation_shift (firstCut_le_last p), Nat.add_sub_add_left]
    rw [blockTiltWord_cons, ofFn_split_sites (firstCut_le_last p) τ,
      occupationWordFactor_append _ _ _ _ (by simp), Fin.prod_univ_succ]
    have hp := occupationWordFactor_replicate (t 0) (List.ofFn pre)
    simp only [List.length_ofFn] at hp
    rw [hp, ih p' (fun i => t i.succ) tail, hhead]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [htail i]

end KPZJT
