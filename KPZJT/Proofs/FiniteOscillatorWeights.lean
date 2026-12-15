import KPZJT.Proofs.FiniteOscillator
import KPZJT.Proofs.FiniteDEHP
import KPZJT.Defs.FiniteSanity

open scoped BigOperators

namespace KPZJT

private def SequenceBounded (f : ℕ → ℂ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖f n‖ ≤ C

private theorem sequenceBounded_of_summable_norm {f : ℕ → ℂ} (hf : Summable fun n => ‖f n‖) :
    SequenceBounded f :=
  ⟨∑' n, ‖f n‖, tsum_nonneg (fun _ => norm_nonneg _), fun n => hf.le_tsum n (fun _ _ => norm_nonneg _)⟩

private theorem summable_of_left_summable_right_bounded {f g : ℕ → ℂ}
    (hf : Summable fun n => ‖f n‖) (hg : SequenceBounded g) : Summable (fun n => f n * g n) := by
  obtain ⟨C, _, h⟩ := hg
  refine (hf.mul_right C).of_norm_bounded (fun n => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h n) (norm_nonneg _)

private theorem norm_oscillatorCoefficient_le_one {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    ‖(Real.sqrt (1 - q^n) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (sub_le_self 1 (pow_nonneg hq n))

private theorem sequenceBounded_oscillatorLetter {q : ℝ} (hq : 0 ≤ q) (b : Bool) {f : ℕ → ℂ}
    (hf : SequenceBounded f) : SequenceBounded (oscillatorLetter q b f) := by
  obtain ⟨C, hC, hbound⟩ := hf
  have hprod (n m : ℕ) : ‖(Real.sqrt (1-q^n) : ℂ) * f m‖ ≤ C := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_oscillatorCoefficient_le_one hq n)).trans (hbound m)
  refine ⟨C+C, add_nonneg hC hC, fun n => ?_⟩
  cases b
  · exact (norm_add_le _ _).trans (add_le_add (hbound n) (hprod n (n-1)))
  · exact (norm_add_le _ _).trans (add_le_add (hbound n) (hprod (n+1) (n+1)))

private theorem sequenceBounded_oscillatorWord {q : ℝ} (hq : 0 ≤ q) (word : List Bool) {f : ℕ → ℂ}
    (hf : SequenceBounded f) : SequenceBounded (oscillatorWord q word f) := by
  induction word with
  | nil => exact hf
  | cons b word ih => exact sequenceBounded_oscillatorLetter hq b ih

noncomputable def oscillatorWeight (q : ℝ) (R : BoundaryRoots) (word : List Bool) : ℂ :=
  ∑' n, oscillatorW q R n * oscillatorWord q word (oscillatorV q R) n

private theorem oscillatorWeight_hasSum {q : ℝ} {R : BoundaryRoots} (hR : physicalRoots q R)
    (hO : oscillatorConvergenceDomain R) (word : List Bool) :
    HasSum (fun n => oscillatorW q R n * oscillatorWord q word (oscillatorV q R) n)
      (oscillatorWeight q R word) := by
  obtain ⟨hW, hV⟩ := oscillator_boundaries_summable hR.1 hR.2.1 R hO
  exact (summable_of_left_summable_right_bounded hW
    (sequenceBounded_oscillatorWord hR.1 word (sequenceBounded_of_summable_norm hV))).hasSum

theorem oscillatorWeight_nil_eq_liftedMatrixElement (q : ℝ) (R : BoundaryRoots) :
    oscillatorWeight q R [] = liftedMatrixElement q R [] := by
  unfold oscillatorWeight liftedMatrixElement
  apply tsum_congr
  intro n
  rw [liftedStartSlice_eq_collapsedRightContraction, collapsedRightContraction_nil]
  rfl

theorem oscillatorWeight_bulk {q : ℝ} {R : BoundaryRoots} (hR : physicalRoots q R)
    (hO : oscillatorConvergenceDomain R) (l r : List Bool) :
    oscillatorWeight q R (l ++ [true, false] ++ r) - (q : ℂ) * oscillatorWeight q R (l ++ [false, true] ++ r) =
      (1 - (q : ℂ)) * (oscillatorWeight q R (l ++ [true] ++ r) + oscillatorWeight q R (l ++ [false] ++ r)) := by
  have h := LinearMap.congr_fun (oscillatorWord_dehp hR.1 hR.2.1 l r) (oscillatorV q R)
  let F (word : List Bool) (n : ℕ) := oscillatorW q R n * oscillatorWord q word (oscillatorV q R) n
  have hs (b : List Bool) : HasSum (F b) (oscillatorWeight q R b) := oscillatorWeight_hasSum hR hO b
  have hleft := (hs (l ++ [true,false] ++ r)).sub ((hs (l ++ [false,true] ++ r)).mul_left (q : ℂ))
  have hright := ((hs (l ++ [true] ++ r)).add (hs (l ++ [false] ++ r))).mul_left (1 - (q : ℂ))
  have heq : (fun n => F (l ++ [true,false] ++ r) n - (q : ℂ) * F (l ++ [false,true] ++ r) n) =
      fun n => (1 - (q : ℂ)) * (F (l ++ [true] ++ r) n + F (l ++ [false] ++ r) n) := by
    funext n
    have hn := congrFun h n
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hn
    dsimp only [F]
    linear_combination oscillatorW q R n * hn
  change HasSum (fun n => F (l ++ [true,false] ++ r) n - (q : ℂ) * F (l ++ [false,true] ++ r) n) _ at hleft
  rw [heq] at hleft
  exact hleft.unique hright

theorem oscillatorWeight_right {q : ℝ} {R : BoundaryRoots} (hR : physicalRoots q R)
    (hO : oscillatorConvergenceDomain R) (l : List Bool) :
    ((rootRates q R).β : ℂ) * oscillatorWeight q R (l ++ [true]) -
        ((rootRates q R).δ : ℂ) * oscillatorWeight q R (l ++ [false]) =
      (1 - (q : ℂ)) * oscillatorWeight q R l := by
  let β := ((rootRates q R).β : ℂ)
  let δ := ((rootRates q R).δ : ℂ)
  let V := oscillatorV q R
  have hV : β • oscillatorOccupied q V - δ • oscillatorEmpty q V = (1 - (q : ℂ)) • V :=
    funext (oscillator_rightBoundary hR)
  have h := congrArg (oscillatorWord q l) hV
  let F (word : List Bool) (n : ℕ) := oscillatorW q R n * oscillatorWord q word V n
  have hs (b : List Bool) : HasSum (F b) (oscillatorWeight q R b) := oscillatorWeight_hasSum hR hO b
  have hleft := ((hs (l ++ [true])).mul_left β).sub ((hs (l ++ [false])).mul_left δ)
  have hright := (hs l).mul_left (1 - (q : ℂ))
  have heq : (fun n => β * F (l ++ [true]) n - δ * F (l ++ [false]) n) =
      fun n => (1 - (q : ℂ)) * F l n := by
    funext n
    have hn := congrFun h n
    simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hn
    dsimp only [F]
    rw [oscillatorWord_append, oscillatorWord_append]
    change β * (oscillatorW q R n * oscillatorWord q l (oscillatorOccupied q V) n) -
      δ * (oscillatorW q R n * oscillatorWord q l (oscillatorEmpty q V) n) = _
    linear_combination oscillatorW q R n * hn
  change HasSum (fun n => β * F (l ++ [true]) n - δ * F (l ++ [false]) n) _ at hleft
  rw [heq] at hleft
  exact hleft.unique hright

private theorem oscillator_dual_hasSum {q : ℝ} (hq : 0 ≤ q) {w f : ℕ → ℂ}
    (hw : Summable fun n => ‖w n‖) (hf : SequenceBounded f) :
    HasSum (fun n => oscillatorOccupied q w n * f n) (∑' n, w n * oscillatorEmpty q f n) ∧
    HasSum (fun n => oscillatorEmpty q w n * f n) (∑' n, w n * oscillatorOccupied q f n) := by
  let a (n : ℕ) := (Real.sqrt (1 - q^n) : ℂ)
  let p (n : ℕ) := w n * f n
  let u (n : ℕ) := w n * (a (n+1) * f (n+1))
  let d (n : ℕ) := w n * (a n * f (n-1))
  let uT (n : ℕ) := (a (n+1) * w (n+1)) * f n
  let dT (n : ℕ) := (a n * w (n-1)) * f n
  have hp : Summable p := summable_of_left_summable_right_bounded hw hf
  obtain ⟨C, hC, hF⟩ := hf
  have hbound (n m : ℕ) : ‖a n * f m‖ ≤ C := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_oscillatorCoefficient_le_one hq n)).trans (hF m)
  have hu : Summable u := summable_of_left_summable_right_bounded hw
    ⟨C, hC, fun n => hbound (n+1) (n+1)⟩
  have hd : Summable d := summable_of_left_summable_right_bounded hw
    ⟨C, hC, fun n => hbound n (n-1)⟩
  have dup (n : ℕ) : d (n+1) = uT n := by dsimp only [d, uT]; rw [Nat.add_sub_cancel]; ring
  have udp (n : ℕ) : u n = dT (n+1) := by dsimp only [u, dT]; rw [Nat.add_sub_cancel]; ring
  have huT : Summable uT := ((summable_nat_add_iff 1).mpr hd).congr dup
  have hdT : Summable dT := (summable_nat_add_iff 1).mp (hu.congr udp)
  have ha0 : a 0 = 0 := by simp [a]
  have hd0 : d 0 = 0 := by simp [d, ha0]
  have hdT0 : dT 0 = 0 := by simp [dT, ha0]
  have hdu : (∑' n, d n) = ∑' n, uT n := by
    rw [hd.tsum_eq_zero_add, hd0, zero_add]
    exact tsum_congr dup
  have hud : (∑' n, u n) = ∑' n, dT n := by
    rw [hdT.tsum_eq_zero_add, hdT0, zero_add]
    exact tsum_congr udp
  constructor
  · change HasSum (fun n => (w n + a (n+1) * w (n+1)) * f n) (∑' n, w n * (f n + a n * f (n-1)))
    simp only [add_mul, mul_add]
    change HasSum (fun n => p n + uT n) (∑' n, (p n + d n))
    rw [hp.tsum_add hd, hdu]
    exact hp.hasSum.add huT.hasSum
  · change HasSum (fun n => (w n + a n * w (n-1)) * f n) (∑' n, w n * (f n + a (n+1) * f (n+1)))
    simp only [add_mul, mul_add]
    change HasSum (fun n => p n + dT n) (∑' n, (p n + u n))
    rw [hp.tsum_add hu, hud]
    exact hp.hasSum.add hdT.hasSum

theorem oscillatorWeight_left {q : ℝ} {R : BoundaryRoots} (hR : physicalRoots q R)
    (hO : oscillatorConvergenceDomain R) (r : List Bool) :
    ((rootRates q R).α : ℂ) * oscillatorWeight q R (false :: r) -
        ((rootRates q R).γ : ℂ) * oscillatorWeight q R (true :: r) =
      (1 - (q : ℂ)) * oscillatorWeight q R r := by
  let α := ((rootRates q R).α : ℂ)
  let γ := ((rootRates q R).γ : ℂ)
  let W := oscillatorW q R
  let f := oscillatorWord q r (oscillatorV q R)
  obtain ⟨hW, hV⟩ := oscillator_boundaries_summable hR.1 hR.2.1 R hO
  obtain ⟨hE, hD⟩ := oscillator_dual_hasSum (w := W) (f := f) hR.1 hW
    (sequenceBounded_oscillatorWord hR.1 r (sequenceBounded_of_summable_norm hV))
  have hleft := (hE.mul_left α).sub (hD.mul_left γ)
  have hright := (oscillatorWeight_hasSum hR hO r).mul_left (1-(q : ℂ))
  have hpoint : (fun n => α * (oscillatorOccupied q W n * f n) - γ * (oscillatorEmpty q W n * f n)) =
      (fun n => (1-(q : ℂ)) * (W n * f n)) := by
    funext n
    exact (by linear_combination f n * oscillator_leftBoundary hR n)
  change HasSum (fun n => α * (oscillatorOccupied q W n * f n) -
    γ * (oscillatorEmpty q W n * f n)) _ at hleft
  rw [hpoint] at hleft
  exact hleft.unique hright

theorem oscillatorWeight_eq_dehpNormalizer_mul {N : ℕ} (hN : 0 < N) {q : ℝ} {R : BoundaryRoots}
    (hR : physicalRoots q R) (hO : oscillatorConvergenceDomain R) (τ : Configuration N) :
    oscillatorWeight q R (List.ofFn τ) =
      dehpNormalizer N (oscillatorWeight q R) * (asepMass q (rootRates q R) τ : ℂ) := by
  refine stationaryWeights_eq_mass_mul (rootRates_physical hR)
    (fun η => oscillatorWeight q R (List.ofFn η)) ?_ τ
  exact sum_dehp_weight_generator hN (q : ℂ) (complexRates (rootRates q R)) (1-(q : ℂ)) _
    (oscillatorWeight_bulk hR hO) (oscillatorWeight_left hR hO) (oscillatorWeight_right hR hO)

theorem oscillatorWeight_normalizer_ne_zero {q : ℝ} {R : BoundaryRoots}
    (hR : physicalRoots q R) (hO : oscillatorConvergenceDomain R) (N : ℕ) :
    dehpNormalizer N (oscillatorWeight q R) ≠ 0 := by
  have hn : 1 - (q : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hR.2.1 : 0 < 1 - q).ne'
  apply dehpNormalizer_ne_zero (rootRates_physical hR) hn
  · rw [oscillatorWeight_nil_eq_liftedMatrixElement]
    exact liftedMatrixElement_nil_ne_zero hR.1 hR.2.1 R hO
  · exact oscillatorWeight_bulk hR hO
  · exact oscillatorWeight_left hR hO
  · exact oscillatorWeight_right hR hO

noncomputable def wordTiltFactor (tilts : List ℂ) (sites : List Bool) : ℂ :=
  (List.zipWith (fun s b => if b then Complex.exp (-s) else Complex.exp s) tilts sites).prod

private noncomputable def oscillatorTiltWord (q : ℝ) : List ℂ → Module.End ℂ (ℕ → ℂ)
  | [] => 1
  | s :: w => (Complex.exp (-s) • oscillatorLetter q true + Complex.exp s • oscillatorLetter q false) *
      oscillatorTiltWord q w

private theorem oscillatorTiltWord_expand (q : ℝ) (word : List ℂ) :
    oscillatorTiltWord q word = ∑ τ : Configuration word.length,
      wordTiltFactor word (List.ofFn τ) • oscillatorWord q (List.ofFn τ) := by
  classical
  induction word with
  | nil => simp [oscillatorTiltWord, wordTiltFactor, oscillatorWord]
  | cons s w ih =>
    rw [oscillatorTiltWord, ih]
    let e := Fin.consEquiv (fun _ : Fin (w.length + 1) => Bool)
    let F (τ : Configuration (s :: w).length) :=
      wordTiltFactor (s :: w) (List.ofFn τ) • oscillatorWord q (List.ofFn τ)
    have hF : (∑ τ : Configuration (s::w).length, F τ) =
        ∑ p : Bool × Configuration w.length, F (e p) := (e.sum_comp F).symm
    change _ = ∑ τ : Configuration (s::w).length, F τ
    rw [hF, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [F, e, Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      wordTiltFactor, List.zipWith_cons_cons, List.prod_cons, Bool.false_eq_true, ite_false, ite_true,
      oscillatorWord, add_mul, Finset.mul_sum, mul_smul_comm, smul_mul_assoc]
    simp only [smul_add, smul_smul, Finset.sum_add_distrib, mul_comm]

private theorem oscillatorLetter_true_apply (q : ℝ) (f : ℕ → ℂ) :
    oscillatorLetter q true f = oscillatorOccupied q f := rfl

private theorem oscillatorLetter_false_apply (q : ℝ) (f : ℕ → ℂ) :
    oscillatorLetter q false f = oscillatorEmpty q f := rfl

private theorem collapsedRightContraction_eq_tiltWord (q : ℝ) (R : BoundaryRoots) (word : List ℂ) :
    collapsedRightContraction q R word =
      (oscillatorScale q : ℂ)^word.length • oscillatorTiltWord q word (oscillatorV q R) := by
  induction word with
  | nil =>
    funext n
    simp [collapsedRightContraction_nil, oscillatorTiltWord]
  | cons s w ih =>
    funext n
    simp only [collapsedRightContraction_cons, oscillatorTiltWord, List.length_cons, pow_succ,
      Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul, oscillatorLetter_true_apply, oscillatorLetter_false_apply,
      oscillatorOccupied, oscillatorEmpty, ih]
    ring

theorem liftedMatrixElement_eq_weightedWordSum {q : ℝ} {R : BoundaryRoots}
    (hR : physicalRoots q R) (hO : oscillatorConvergenceDomain R) (word : List ℂ) :
    liftedMatrixElement q R word = (oscillatorScale q : ℂ)^word.length *
      (∑ τ : Configuration word.length, wordTiltFactor word (List.ofFn τ) *
        oscillatorWeight q R (List.ofFn τ)) := by
  let F (τ : Configuration word.length) (n : ℕ) :=
    wordTiltFactor word (List.ofFn τ) * (oscillatorW q R n * oscillatorWord q (List.ofFn τ) (oscillatorV q R) n)
  have hF (τ : Configuration word.length) : Summable (F τ) :=
    ((oscillatorWeight_hasSum hR hO (List.ofFn τ)).mul_left _).summable
  have hpoint (n : ℕ) : liftedStartSlice q R word n =
      (oscillatorScale q : ℂ)^word.length * (∑ τ : Configuration word.length, F τ n) := by
    rw [liftedStartSlice_eq_collapsedRightContraction, collapsedRightContraction_eq_tiltWord,
      oscillatorTiltWord_expand]
    simp only [Pi.smul_apply, smul_eq_mul, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply]
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun τ _ => by dsimp only [F]; ring
  simp_rw [liftedMatrixElement, hpoint, tsum_mul_left]
  rw [Summable.tsum_finsetSum (fun τ _ => hF τ)]
  simp only [F, tsum_mul_left, oscillatorWeight]

end KPZJT
