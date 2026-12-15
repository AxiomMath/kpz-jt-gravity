import KPZJT.Proofs.FiniteWalkMoments
import KPZJT.Proofs.FiniteScaling

open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace KPZJT

theorem abs_log_walkArea_le {L : ℝ} {N : ℕ} (hL : 0 < L) (hN : 0 < N)
    (x : Configuration N × Configuration N) :
    |Real.log (walkArea L x)| ≤ |Real.log L| + Real.log 2 + ‖gap (walkLayers L x)‖ := by
  let g := gap (walkLayers L x)
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hN₁ : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hpoint (i : Fin (N+1)) : Real.exp (-‖g‖) ≤ Real.exp (-g (walkGridPoint N i.val)) ∧
      Real.exp (-g (walkGridPoint N i.val)) ≤ Real.exp ‖g‖ := by
    have hh := abs_le.mp (g.norm_coe_le_norm (walkGridPoint N i.val))
    exact ⟨Real.exp_le_exp.mpr (by linarith [hh.2]),Real.exp_le_exp.mpr (by linarith [hh.1])⟩
  have hlower : L * Real.exp (-‖g‖) ≤ walkArea L x := by
    calc
      _ ≤ (L/N) * ((N:ℝ)+1) * Real.exp (-‖g‖) := by
        gcongr
        simp only [div_mul_eq_mul_div]
        exact (le_div_iff₀ hN').mpr (by nlinarith only [hL])
      _ ≤ _ := by
        rw [walkArea,mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          _ = ∑ _ : Fin (N+1), Real.exp (-‖g‖) := by simp [Nat.cast_succ,nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum (fun i _ => (hpoint i).1)
  have hupper : walkArea L x ≤ (L*2) * Real.exp ‖g‖ := by
    calc
      _ ≤ (L/N) * ((N:ℝ)+1) * Real.exp ‖g‖ := by
        rw [walkArea,mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          _ ≤ ∑ _ : Fin (N+1), Real.exp ‖g‖ := Finset.sum_le_sum (fun i _ => (hpoint i).2)
          _ = _ := by simp [Nat.cast_succ,nsmul_eq_mul]
      _ ≤ _ := by
        have hc := (div_le_iff₀ hN').mpr (show (N:ℝ)+1 ≤ 2*N by linarith)
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        convert mul_le_mul_of_nonneg_left hc hL.le using 1
        ring
  have hl := Real.log_le_log (mul_pos hL (Real.exp_pos _)) hlower
  have hu := Real.log_le_log (walkArea_pos hL hN x) hupper
  rw [Real.log_mul hL.ne' (Real.exp_ne_zero _),Real.log_exp] at hl
  rw [Real.log_mul (mul_ne_zero hL.ne' (by norm_num)) (Real.exp_ne_zero _),
    Real.log_mul hL.ne' (by norm_num),Real.log_exp] at hu
  exact abs_le.mpr ⟨by linarith [Real.log_nonneg (show 1 ≤ (2:ℝ) by norm_num), neg_abs_le (Real.log L)],
    by linarith [le_abs_self (Real.log L)]⟩

theorem abs_stepHeight_le {L : ℝ} {N d : ℕ} (hL : 0 < L) (hN : 0 < N)
    (p : Partition L d) (τ : Configuration N) (i : Fin (d+1)) :
    |stepHeight L τ (p.x i)| ≤ ‖interpolatedHeight L τ‖ := by
  change |(epsilonN L N/2)*(discreteHeight τ (meshIndex p N i):ℝ)| ≤ _
  rw [← interpolatedHeight_at_grid hN (meshIndex_le hL p i)]
  exact (interpolatedHeight L τ).norm_coe_le_norm _

theorem norm_walkAreaWeight_mul_stepIncrementObservable_le {L : ℝ} {N d : ℕ} (hL : 0 < L)
    (hN : 0 < N) (p : Partition L d) (z : ℂ × ℂ × (Fin d → ℂ))
    (x : Configuration N × Configuration N) {R : ℝ} (hR : ‖z‖ ≤ R) :
    ‖walkAreaWeight L z.1 z.2.1 x * stepIncrementObservable p z.2.2 x.1‖ ≤
      Real.exp (R*(2*(|Real.log L| + Real.log 2))) *
        Real.exp (R*(3 + 2*(d:ℝ)) * (‖(walkLayers L x).1‖ + ‖(walkLayers L x).2‖)) := by
  let b := walkLayers L x
  have hR₀ : 0 ≤ R := (norm_nonneg z).trans hR
  have hu : ‖z.1‖ ≤ R := (norm_fst_le z).trans hR
  have hv : ‖z.2.1‖ ≤ R := ((norm_fst_le z.2).trans (norm_snd_le z)).trans hR
  have hw (i : Fin d) : ‖z.2.2 i‖ ≤ R :=
    ((norm_le_pi_norm z.2.2 i).trans ((norm_snd_le z.2).trans (norm_snd_le z))).trans hR
  have hgap : ‖gap b‖ ≤ ‖b.1‖ + ‖b.2‖ := norm_sub_le _ _
  have hlog : |Real.log (walkArea L x)| ≤ |Real.log L| + Real.log 2 + (‖b.1‖ + ‖b.2‖) :=
    (abs_log_walkArea_le hL hN x).trans (add_le_add_right hgap _)
  have hend : |pathEnd (gap b)| ≤ ‖b.1‖ + ‖b.2‖ := ((gap b).norm_coe_le_norm 1).trans hgap
  have hinc (i : Fin d) : |stepHeight L x.1 (p.x i.succ) - stepHeight L x.1 (p.x i.castSucc)| ≤ 2*‖b.1‖ := by
    rw [← Real.norm_eq_abs,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (abs_stepHeight_le hL hN p x.1 i.succ)
      (abs_stepHeight_le hL hN p x.1 i.castSucc))
  have hs : ‖∑ i, z.2.2 i * ((stepHeight L x.1 (p.x i.succ) - stepHeight L x.1 (p.x i.castSucc):ℝ):ℂ)‖ ≤
      d * (R * (2 * ‖b.1‖)) := by
    refine (norm_sum_le _ _).trans ?_
    simpa using Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin d))
      (fun i => ‖z.2.2 i * ((stepHeight L x.1 (p.x i.succ) - stepHeight L x.1 (p.x i.castSucc):ℝ):ℂ)‖)
      (R * (2 * ‖b.1‖)) (fun i _ => by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact mul_le_mul (hw i) (hinc i) (abs_nonneg _) hR₀)
  rw [walkAreaWeight,stepIncrementObservable,← Complex.exp_add,← Real.exp_add]
  refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) hs).trans ?_)
  rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have huv : ‖z.1+z.2.1‖ ≤ 2*R := (norm_add_le _ _).trans (by linarith)
  refine (add_le_add (add_le_add
    (mul_le_mul huv hlog (abs_nonneg _) (by positivity)) (mul_le_mul hv hend (abs_nonneg _) hR₀)) le_rfl).trans ?_
  change _ ≤ R*(2*(|Real.log L| + Real.log 2)) + R*(3 + 2*(d:ℝ)) * (‖b.1‖ + ‖b.2‖)
  linarith [show 0 ≤ (d:ℝ) * R * ‖b.2‖ by positivity]

theorem asepFiniteNumerator_compact_bound {L : ℝ} {d : ℕ} (hL : 0 < L) (p : Partition L d)
    {K : Set (ℂ × ℂ × (Fin d → ℂ))} (hK : IsCompact K) :
    ∃ M : ℝ, ∀ N : ℕ, 0 < N → ∀ z ∈ K, ‖asepFiniteNumerator p N z.1 z.2.1 z.2.2‖ ≤ M := by
  obtain ⟨R₀,hR₀⟩ := hK.isBounded.exists_norm_le
  let R : ℝ := max 0 R₀
  let c : ℝ := R*(3+2*(d:ℝ))
  let B : ℝ := 2 * Real.exp (R*(2*(|Real.log L|+Real.log 2)))
  let M : ℝ := B * (Real.exp (c*Real.sqrt L) * (1+2*Real.exp (2*c^2*L)))^2
  have hR : ∀ z ∈ K, ‖z‖ ≤ R := fun z hz => (hR₀ z hz).trans (le_max_right _ _)
  have hc : 0 ≤ c := mul_nonneg (le_max_left _ _) (by positivity)
  let S := (fun z : ℂ × ℂ × (Fin d → ℂ) => z.1 + z.2.1) '' K
  have hS : IsCompact S := hK.image (by fun_prop)
  obtain ⟨m,hm⟩ := eventually_atTop.mp (walkMellin_eventually_uniform hL hS zero_lt_one)
  have hlarge (n : ℕ) (hn : m ≤ n) (z : ℂ × ℂ × (Fin d → ℂ)) (hz : z ∈ K) :
      ‖asepFiniteNumerator p (n+1) z.1 z.2.1 z.2.2‖ ≤ M := by
    rw [asepFiniteNumerator_eq_layerIntegral hL (Nat.succ_pos _) p]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ x, B * Real.exp (c*(‖(walkLayers L x).1‖ + ‖(walkLayers L x).2‖))
          ∂(fairWords (n+1)).prod (fairWords (n+1)) := by
        apply integral_mono Integrable.of_finite Integrable.of_finite
        intro x
        have hh : ‖normalizedWalkMellin L (layerEncode (n+1) x) (z.1+z.2.1)‖ ≤ 2 := by
          have h := hm n hn (layerEncode (n+1) x) (z.1+z.2.1) ⟨z,hz,rfl⟩
          change dist (normalizedWalkMellin L (layerEncode (n+1) x) (z.1+z.2.1)) 1 < 1 at h
          calc
            _ ≤ dist (normalizedWalkMellin L (layerEncode (n+1) x) (z.1+z.2.1)) 1 + ‖(1:ℂ)‖ :=
              by simpa only [dist_zero_right] using
                dist_triangle (normalizedWalkMellin L (layerEncode (n+1) x) (z.1+z.2.1)) 1 0
            _ ≤ 2 := by rw [norm_one]; linarith
        dsimp only
        rw [mul_assoc,norm_mul]
        have hk := norm_walkAreaWeight_mul_stepIncrementObservable_le hL (Nat.succ_pos n) p z x (hR z hz)
        unfold B c
        exact (mul_le_mul hh hk (norm_nonneg _) (by norm_num)).trans_eq (by ring)
      _ ≤ M := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (fairLayers_exp_norm_le hL (Nat.succ_pos n) hc) (by unfold B; positivity)
  have hsmall (i : Fin m) : ∃ A : ℝ, ∀ z ∈ K, ‖asepFiniteNumerator p (i.val+1) z.1 z.2.1 z.2.2‖ ≤ A :=
    hK.exists_bound_of_continuousOn
      ((asepFiniteNumerator_analyticOnNhd hL (Nat.succ_pos i.val) p).continuousOn.mono (subset_univ _))
  choose A hA using hsmall
  refine ⟨max M (∑ i : Fin m, max 0 (A i)),?_⟩
  intro N hN z hz
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  by_cases h : m ≤ n
  · exact (hlarge n h z hz).trans (le_max_left _ _)
  · let i : Fin m := ⟨n,lt_of_not_ge h⟩
    have hsum : max 0 (A i) ≤ ∑ j : Fin m, max 0 (A j) :=
      Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => le_max_left 0 (A j)) (Finset.mem_univ i)
    exact (hA i z hz).trans ((le_max_right _ _).trans (hsum.trans (le_max_right _ _)))

end KPZJT
