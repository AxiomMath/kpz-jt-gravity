import KPZJT.Proofs.FiniteED

open scoped BigOperators

namespace KPZJT

/-- Each microscopic word has one binary choice per site for whether the step moves
in the oscillator coordinate or the second coordinate. -/
noncomputable def edStep : Bool × Bool ≃ Fin 4 :=
  Equiv.ofBijective (fun p => if p.2 then (if p.1 then 0 else 1) else if p.1 then 2 else 3)
    (by decide)

noncomputable def edEncode {N : ℕ} (τ c : Configuration N) : ASEPWalk N := fun i => edStep (τ i,c i)

noncomputable def edEncodeEquiv (N : ℕ) : Configuration N × Configuration N ≃ ASEPWalk N where
  toFun p := edEncode p.1 p.2
  invFun ω := (fun i => (edStep.symm (ω i)).1, fun i => (edStep.symm (ω i)).2)
  left_inv := fun p => by ext <;> simp [edEncode]
  right_inv := fun ω => by ext; simp [edEncode]

private theorem edEncode_cons {N : ℕ} (j c : Bool) (τ v : Configuration N) :
    edEncode (Fin.cons j τ) (Fin.cons c v) = Fin.cons (edStep (j,c)) (edEncode τ v) := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i <;> simp [edEncode]

private def edFirst (v : Fin 4) : ℤ := (![1,-1,0,0] : Fin 4 → ℤ) v

private theorem walkS_zero {N : ℕ} (ω : ASEPWalk N) : walkS ω 0 = 0 := by simp [walkS]

private theorem walkS_cons {N : ℕ} (v : Fin 4) (ω : ASEPWalk N) (j : ℕ) :
    walkS (Fin.cons v ω) (j+1) = edFirst v + walkS ω j := by
  rw [walkS,Fin.sum_univ_succ]
  simp only [Fin.val_zero,Nat.zero_lt_succ, ite_true, Fin.cons_zero,Fin.val_succ,Fin.cons_succ,
    Nat.add_lt_add_iff_right]
  rfl

private theorem edLetter_sum {q b : ℝ} (j : Bool) (f : ℕ → ℂ) (z : ℤ) :
    edLetter q b j f z.toNat = ∑ c : Bool,
      (b : ℂ) ^ edFirst (edStep (j,c)) * edBracket q z.toNat *
        f (z+edFirst (edStep (j,c))).toNat := by
  by_cases hz : z ≤ 0
  · simp only [Int.toNat_of_nonpos hz,edLetter_zero,edBracket_zero,mul_zero,zero_mul,Finset.sum_const_zero]
  have h₁ : (z+1).toNat = z.toNat+1 := by omega
  have h₂ : (z+ -1).toNat = z.toNat-1 := by omega
  cases j
  · have hF : edFirst (edStep (false,false)) = 0 := rfl
    have hT : edFirst (edStep (false,true)) = -1 := rfl
    simp only [edLetter_false,Fintype.sum_bool,hF,hT,zpow_zero,zpow_neg_one,one_mul,add_zero,h₂]
    ring
  · have hF : edFirst (edStep (true,false)) = 0 := rfl
    have hT : edFirst (edStep (true,true)) = 1 := rfl
    simp only [edLetter_true,Fintype.sum_bool,hF,hT,zpow_zero,zpow_one,one_mul,add_zero,h₁]
    ring

noncomputable def edPath (q b : ℝ) {N : ℕ} (ω : ASEPWalk N) (z : ℤ) : ℂ :=
  (b : ℂ) ^ walkS ω N * ∏ i : Fin (N+1), edBracket q (z + walkS ω i.val).toNat

private theorem edPath_cons {q b : ℝ} (hb : (b : ℂ) ≠ 0) {N : ℕ} (j : Fin 4)
    (ω : ASEPWalk N) (z : ℤ) : edPath q b (Fin.cons j ω) z =
      (b : ℂ) ^ edFirst j * edBracket q z.toNat * edPath q b ω (z+edFirst j) := by
  simp only [edPath,Fin.prod_univ_succ,Fin.val_zero,walkS_zero,add_zero,Fin.val_succ,walkS_cons,
    zpow_add₀ hb,add_assoc]
  ring

theorem edWord_eq_pathSum {q b : ℝ} (hb : b ≠ 0) {N : ℕ} (τ : Configuration N) (z : ℤ) :
    edWord q b (List.ofFn τ) (edBracket q) z.toNat =
      ∑ c : Configuration N, edPath q b (edEncode τ c) z := by
  induction N generalizing z with
  | zero => simp [edWord,edPath,walkS]
  | succ N ih =>
    let j := τ 0
    let w : Configuration N := fun i => τ i.succ
    let e := Fin.consEquiv (fun _ : Fin (N+1) => Bool)
    have hsum : (∑ c : Configuration (N+1), edPath q b (edEncode τ c) z) =
        ∑ a : Bool × Configuration N, edPath q b (edEncode τ (e a)) z := (e.sum_comp _).symm
    rw [List.ofFn_succ,edWord_cons,edLetter_sum,hsum,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro c _
    change _ * edWord q b (List.ofFn w) (edBracket q) _ = _
    rw [ih,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    have hτ : τ = Fin.cons j w := (Fin.cons_self_tail τ).symm
    simp only [e, Fin.consEquiv_apply]
    rw [hτ,edEncode_cons,edPath_cons (Complex.ofReal_ne_zero.mpr hb)]
    rfl

theorem walkMinimum_le {N : ℕ} (ω : ASEPWalk N) (i : Fin (N+1)) :
    walkMinimum ω ≤ walkS ω i.val := Finset.inf'_le _ (Finset.mem_univ i)

private theorem walkMinimum_nonpos {N : ℕ} (ω : ASEPWalk N) : walkMinimum ω ≤ 0 := by
  simpa only [Fin.val_zero,walkS_zero] using walkMinimum_le ω 0

theorem walkMinimum_attained {N : ℕ} (ω : ASEPWalk N) :
    ∃ i : Fin (N+1), walkS ω i.val = walkMinimum ω := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' (f := fun i : Fin (N+1) => walkS ω i.val)
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin (N+1))).Nonempty)
  exact ⟨i,hi.symm⟩

private theorem norm_edPath_le {q b : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    {N : ℕ} (ω : ASEPWalk N) (z : ℤ) : ‖edPath q b ω z‖ ≤ ‖(b : ℂ) ^ walkS ω N‖ := by
  rw [edPath,norm_mul, norm_prod]
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun i _ => norm_edBracket_le_one hq hq₁ _))

private theorem summable_edPath {q a b : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (hp : 0 ≤ a*b) (hp₁ : a*b < 1) {N : ℕ} (ω : ASEPWalk N) :
    Summable (fun n : ℕ => ((a*b : ℝ) : ℂ)^n * edPath q b ω n) := by
  refine ((summable_geometric_of_lt_one hp hp₁).mul_right ‖(b : ℂ) ^ walkS ω N‖).of_norm_bounded
    (fun n => ?_)
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (norm_edPath_le hq hq₁ ω _) (pow_nonneg hp n)

theorem edWeight_eq_pathSum {q a b : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hb : b ≠ 0)
    (hp : 0 ≤ a*b) (hp₁ : a*b < 1) {N : ℕ} (τ : Configuration N) :
    edWeight q a b (List.ofFn τ) = ∑ c : Configuration N, ∑' n : ℕ,
      ((a*b : ℝ) : ℂ)^n * edPath q b (edEncode τ c) n := by
  have he (n : ℕ) := edWord_eq_pathSum (q := q) hb τ (n : ℤ)
  simp only [Int.toNat_natCast] at he
  simp_rw [edWeight,he,Finset.mul_sum]
  exact Summable.tsum_finsetSum fun c _ => summable_edPath hq hq₁ hp hp₁ (edEncode τ c)

theorem positiveComplexPow_real {q : ℝ} (hq : 0 < q) (u : ℝ) :
    positiveComplexPow q u = ((q^u : ℝ) : ℂ) := by
  rw [positiveComplexPow,Real.rpow_def_of_pos hq,Complex.ofReal_exp,Complex.ofReal_mul]

theorem positiveComplexPow_mul_int {q : ℝ} (hq : 0 < q) (u : ℝ) (z : ℤ) :
    positiveComplexPow q ((u : ℂ)*z) = ((q^u : ℝ) : ℂ)^z := by
  rw [← Complex.ofReal_intCast,← Complex.ofReal_mul,positiveComplexPow_real hq,
    Real.rpow_mul hq.le,Real.rpow_intCast,Complex.ofReal_zpow]

theorem edPath_tsum_eq_mellin {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) {u v : ℝ}
    (hs : 0 < u+v) {N : ℕ} (ω : ASEPWalk N) :
    (∑' n : ℕ, (((q^u * q^v : ℝ) : ℂ)^n * edPath q (q^v) ω n)) =
      positiveComplexPow q (-((u : ℂ)+v)*(walkMinimum ω : ℂ) + (v : ℂ)*(walkS ω N : ℂ)) *
        walkMellinSum q (walkPole q ω) ((u : ℂ)+v) := by
  have hp : 0 ≤ q^u*q^v := mul_nonneg (Real.rpow_pos_of_pos hq u).le (Real.rpow_pos_of_pos hq v).le
  have hp₁ : q^u*q^v < 1 := (Real.rpow_add hq u v) ▸ Real.rpow_lt_one hq.le hq₁ hs
  have hbase : ((q^u*q^v : ℝ) : ℂ) = positiveComplexPow q ((u : ℂ)+v) := by
    push_cast
    rw [positiveComplexPow_add,positiveComplexPow_real hq,positiveComplexPow_real hq]
  let m := walkMinimum ω
  let M := (-m).toNat
  have hM : (M:ℤ) = -m := Int.toNat_of_nonneg (neg_nonneg.mpr (walkMinimum_nonpos ω))
  let F (n : ℕ) := (((q^u * q^v : ℝ) : ℂ)^n * edPath q (q^v) ω n)
  have hsF : Summable F := summable_edPath hq.le hq₁.le hp hp₁ ω
  have hz : ∑ n ∈ Finset.range M, F n = 0 := by
    obtain ⟨i,hi⟩ := walkMinimum_attained ω
    apply Finset.sum_eq_zero
    intro n hn
    have hn' := Finset.mem_range.mp hn
    have hz : ((n : ℤ) + walkS ω i.val).toNat = 0 := by omega
    simp only [F,edPath]
    have hprod : (∏ j : Fin (N+1), edBracket q ((n:ℤ)+walkS ω j.val).toNat) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz,edBracket_zero])
    rw [hprod,mul_zero,mul_zero]
  have hshift := hsF.sum_add_tsum_nat_add M
  rw [hz,zero_add] at hshift
  change (∑' n, F n) = _
  rw [← hshift,walkMellinSum,← tsum_mul_left]
  apply tsum_congr
  intro k
  have hprod : (∏ i : Fin (N+1), edBracket q (((k+M : ℕ):ℤ)+walkS ω i.val).toNat) =
      ∏ i, (1-walkPole q ω i * (q : ℂ)^k) := by
    apply Finset.prod_congr rfl
    intro i _
    have hmin := walkMinimum_le ω i
    rw [show (((k+M : ℕ):ℤ)+walkS ω i.val).toNat = (walkS ω i.val - walkMinimum ω).toNat + k by omega,
      edBracket,walkPole,pow_add]
  have heM : positiveComplexPow q ((u:ℂ)+v)^M = positiveComplexPow q (-((u:ℂ)+v)*(m:ℂ)) := by
    rw [positiveComplexPow,← Complex.exp_nat_mul,positiveComplexPow]
    have hm' : (M : ℂ) = -(m : ℂ) := by exact_mod_cast hM
    rw [hm']
    congr 1
    ring
  simp only [F,edPath,pow_add,hbase,hprod,heM]
  rw [positiveComplexPow_add q (-((u : ℂ)+v)*(walkMinimum ω : ℂ)) _, positiveComplexPow_mul_int hq]
  ring

end KPZJT
