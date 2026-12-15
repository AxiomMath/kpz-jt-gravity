import KPZJT.Proofs.FiniteEDPath
import KPZJT.Proofs.FiniteQSeries

open Set Filter
open scoped BigOperators Topology

namespace KPZJT

private def walkChange (i : Fin 4) : ℤ := (![1,-1,0,0] : Fin 4 → ℤ) i

private theorem abs_walkChange (i : Fin 4) : |walkChange i| ≤ 1 := by
  fin_cases i <;> decide

private theorem walkS_diff_succ {N : ℕ} (ω : ASEPWalk N) (k : ℕ) :
    walkS ω (k+1) - walkS ω k = ∑ i : Fin N, if i.val = k then walkChange (ω i) else 0 := by
  rw [walkS,walkS,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val = k
  · simp [hi,walkChange]
  · have he : i.val < k+1 ↔ i.val < k := by omega
    simp [he,hi]

theorem abs_walkS_diff_succ {N : ℕ} (ω : ASEPWalk N) (k : ℕ) :
    |walkS ω (k+1) - walkS ω k| ≤ 1 := by
  rw [walkS_diff_succ]
  by_cases hk : k < N
  · let i : Fin N := ⟨k,hk⟩
    have hi (j : Fin N) : j.val = k ↔ j = i := by
      change j.val = i.val ↔ _
      exact Fin.ext_iff.symm
    simp only [hi,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    exact abs_walkChange _
  · have hn (i : Fin N) : i.val ≠ k := by have hi := i.isLt; omega
    simp [hn]

private theorem abs_walkS_diff_add {N : ℕ} (ω : ASEPWalk N) (k l : ℕ) :
    |walkS ω (k+l)-walkS ω k| ≤ l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [show walkS ω (k+(l+1))-walkS ω k =
      (walkS ω ((k+l)+1)-walkS ω (k+l))+(walkS ω (k+l)-walkS ω k) by simp only [← Nat.add_assoc]; ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [abs_walkS_diff_succ ω (k+l),ih,show ((l+1:ℕ):ℤ)=(l:ℤ)+1 from rfl]

private theorem abs_walkS_diff {N : ℕ} (ω : ASEPWalk N) (i j : ℕ) :
    |walkS ω i-walkS ω j| ≤ |(i:ℤ)-(j:ℤ)| := by
  rcases le_total i j with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [abs_sub_comm (walkS ω i) (walkS ω (i+k)),Nat.cast_add,show (i:ℤ)-((i:ℤ)+(k:ℤ)) = -(k:ℤ) by ring,
      abs_neg,abs_of_nonneg (Nat.cast_nonneg (α := ℤ) k)]
    exact abs_walkS_diff_add ω i k
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.cast_add,add_sub_cancel_left,abs_of_nonneg (Nat.cast_nonneg (α := ℤ) k)]
    exact abs_walkS_diff_add ω j k

noncomputable def walkRealPoles (q : ℝ) {N : ℕ} (ω : ASEPWalk N) : List ℝ :=
  List.ofFn fun i : Fin (N+1) => q^(walkS ω i.val-walkMinimum ω).toNat

theorem walkRealPoles_mem {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) {N : ℕ} {ω : ASEPWalk N}
    {x : ℝ} (hx : x ∈ walkRealPoles q ω) : 0 < x ∧ x ≤ 1 := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact ⟨pow_pos hq _,pow_le_one₀ hq.le hq₁⟩

theorem walkRealPoles_sum {q : ℝ} {N : ℕ} (ω : ASEPWalk N) :
    (walkRealPoles q ω).sum = ∑ i : Fin (N+1), q^(walkS ω i.val-walkMinimum ω).toNat :=
  List.sum_ofFn

theorem walkRealPoles_sum_ge_one {q : ℝ} (hq : 0 ≤ q) {N : ℕ} (ω : ASEPWalk N) :
    1 ≤ (walkRealPoles q ω).sum := by
  obtain ⟨i,hi⟩ := walkMinimum_attained ω
  rw [walkRealPoles_sum]
  exact (by rw [hi,sub_self,Int.toNat_zero,pow_zero] : 1 ≤ q^(walkS ω i.val-walkMinimum ω).toNat).trans
    (Finset.single_le_sum (f := fun j : Fin (N+1) => q^(walkS ω j.val-walkMinimum ω).toNat)
      (fun _ _ => pow_nonneg hq _) (Finset.mem_univ i))

private theorem walkRealPoles_sum_ge_of_embedding {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    {N K : ℕ} (ω : ASEPWalk N) (i : Fin (N+1)) (hi : walkS ω i.val = walkMinimum ω)
    (e : Fin (K+1) ↪ Fin (N+1)) (he : ∀ j, |((e j).val:ℤ)-(i.val:ℤ)| ≤ K) :
    (K+1:ℝ)*q^K ≤ (walkRealPoles q ω).sum := by
  let f (j : Fin (N+1)) := q^(walkS ω j.val-walkMinimum ω).toNat
  have hf (j : Fin (K+1)) : (walkS ω (e j).val-walkMinimum ω).toNat ≤ K := by
    have hh := (abs_walkS_diff ω (e j).val i.val).trans (he j)
    rw [hi] at hh
    have hle := le_abs_self (walkS ω (e j).val - walkMinimum ω)
    omega
  rw [walkRealPoles_sum]
  calc
    _ = ∑ _ : Fin (K+1), q^K := by simp [Nat.cast_succ,add_mul]
    _ ≤ ∑ j : Fin (K+1), f (e j) :=
      Finset.sum_le_sum (fun j _ => by
        have hj := hf j
        change q^K ≤ q^(walkS ω (e j).val-walkMinimum ω).toNat
        calc
          _ = q^(walkS ω (e j).val-walkMinimum ω).toNat *
              q^(K-(walkS ω (e j).val-walkMinimum ω).toNat) := by rw [← pow_add,Nat.add_sub_of_le hj]
          _ ≤ _ := mul_le_of_le_one_right (pow_nonneg hq _) (pow_le_one₀ hq hq₁))
    _ = ∑ j ∈ Finset.univ.map e, f j := (Finset.sum_map _ _ _).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => pow_nonneg hq _)

theorem walkRealPoles_sum_ge {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) {N K : ℕ}
    (hN : 2*K ≤ N) (ω : ASEPWalk N) : (K+1:ℝ)*q^K ≤ (walkRealPoles q ω).sum := by
  obtain ⟨i,hi⟩ := walkMinimum_attained ω
  by_cases h : i.val+K ≤ N
  · let e : Fin (K+1) ↪ Fin (N+1) :=
      ⟨fun j => ⟨i.val+j.val,by have hj := j.isLt; omega⟩,fun j l he => by
        have he' := congrArg Fin.val he
        apply Fin.ext
        dsimp at he'
        omega⟩
    apply walkRealPoles_sum_ge_of_embedding hq hq₁ ω i hi e
    intro j
    have hK : (j.val:ℤ) ≤ K := by have hj := j.isLt; omega
    change |((i.val+j.val:ℕ):ℤ)-(i.val:ℤ)| ≤ K
    simpa only [Nat.cast_add,add_sub_cancel_left,
      abs_of_nonneg (Nat.cast_nonneg (α := ℤ) j.val)] using hK
  · have h' : K ≤ i.val := by omega
    let e : Fin (K+1) ↪ Fin (N+1) :=
      ⟨fun j => ⟨i.val-j.val,by have hi := i.isLt; omega⟩,fun j l he => by
        have he' := congrArg Fin.val he
        apply Fin.ext
        dsimp at he'
        have hj := j.isLt
        have hl := l.isLt
        omega⟩
    apply walkRealPoles_sum_ge_of_embedding hq hq₁ ω i hi e
    intro j
    have hj : j.val ≤ i.val := by have hj := j.isLt; omega
    have heq : ((i.val-j.val:ℕ):ℤ)-(i.val:ℤ) = -(j.val:ℤ) := by omega
    have hK : (j.val:ℤ) ≤ K := by have hj := j.isLt; omega
    change |((i.val-j.val:ℕ):ℤ)-(i.val:ℤ)| ≤ K
    simpa only [heq,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α := ℤ) j.val)] using hK

theorem epsilonN_tendsto_zero (L : ℝ) : Tendsto (epsilonN L) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => L / (n:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul L
  change Tendsto (fun n : ℕ => 2*Real.sqrt (L/(n:ℝ))) atTop (𝓝 0)
  simpa only [Real.sqrt_zero,mul_zero,Function.comp_apply] using
    (Real.continuous_sqrt.continuousAt.tendsto.comp h).const_mul (2:ℝ)

theorem qN_tendsto_one (L : ℝ) : Tendsto (qN L) atTop (𝓝 1) := by
  have ht := Real.continuous_exp.continuousAt.tendsto.comp ((epsilonN_tendsto_zero L).neg)
  change Tendsto (fun n : ℕ => Real.exp (-epsilonN L n)) atTop (𝓝 1)
  rw [neg_zero,Real.exp_zero] at ht
  exact ht.congr fun _ => rfl

theorem walkRealPoles_sum_eventually_ge (L : ℝ) (hL : 0 < L) (C : ℝ) :
    ∀ᶠ N in atTop, ∀ ω : ASEPWalk (N+1), C ≤ (walkRealPoles (qN L (N+1)) ω).sum := by
  obtain ⟨K,hK⟩ := exists_nat_gt C
  have ht : Tendsto (fun N : ℕ => (K+1:ℝ)*(qN L (N+1))^K) atTop (𝓝 (K+1:ℝ)) := by
    simpa only [Function.comp_apply,one_pow,mul_one] using
      (((qN_tendsto_one L).comp (tendsto_add_atTop_nat 1)).pow K).const_mul (K+1:ℝ)
  have hC : C < (K+1:ℝ) := hK.trans (by linarith)
  filter_upwards [ht.eventually_const_lt hC,eventually_ge_atTop (2*K)] with N hN hlen ω
  have hq : 0 < qN L (N+1) := Real.exp_pos _
  have hq₁ := (scaledRoots_physical (u := 0) (v := 0) hL (Nat.succ_pos N) zero_lt_one zero_lt_one).2.1
  exact hN.le.trans (walkRealPoles_sum_ge hq.le hq₁.le (hlen.trans (Nat.le_succ N)) ω)

theorem walkListRegularized_realPoles {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) {N : ℕ}
    (ω : ASEPWalk N) (s : ℂ) : walkListRegularized q (walkRealPoles q ω) s =
      regularizedQMellin q (walkPole q ω) s := by
  have hF : AnalyticOnNhd ℂ (walkListRegularized q (walkRealPoles q ω)) univ :=
    fun s _ => walkListRegularized_analytic hq hq₁ _ s
  have hq0 : qPochhammer q q ≠ 0 := qPochhammer_ne_zero_small hq.le hq₁
    (by rw [Complex.norm_of_nonneg hq.le]; exact hq₁)
  have hG : AnalyticOnNhd ℂ (regularizedQMellin q (walkPole q ω)) univ :=
    fun z _ => regularizedQMellin_analyticAt (qPochhammer_analyticOnNhd hq.le hq₁) hq0 _ z
  have he : walkListRegularized q (walkRealPoles q ω) =ᶠ[𝓝 (1:ℂ)] regularizedQMellin q (walkPole q ω) := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds (by simp : 0 < (1:ℂ).re))] with z hz
    rw [walkListRegularized_eq hq hq₁ _ hz,regularizedQMellin_eq_walkMellinSum_div_qGamma hq hq₁ _ hz,
      walkGammaInv_eq_inv,div_eq_mul_inv,walkMellinSum,walkListMellin]
    congr 1
    apply tsum_congr
    intro k
    simp only [walkProduct,walkRealPoles,List.map_ofFn,List.prod_ofFn,Function.comp_apply,Complex.ofReal_pow,walkPole]
  exact congrFun (hF.eq_of_eventuallyEq hG he) s

end KPZJT
