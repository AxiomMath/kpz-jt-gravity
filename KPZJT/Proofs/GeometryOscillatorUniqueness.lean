import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Real

open MeasureTheory ProbabilityTheory Set

namespace KPZJT.Geometry

/-- The constant error in an exponentially damped Volterra comparison accumulates at most
linearly in time. The bound is uniform in the damping rate. -/
theorem le_mul_of_damped_volterra {T M error : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hError : 0 ≤ error) {u : ℝ → ℝ} (h₀ : 0 ≤ u 0)
    (hB : ∃ C, ∀ t ∈ Icc 0 T, u t ≤ C)
    (hInt : ∀ t ∈ Icc 0 T, IntervalIntegrable u volume 0 t)
    (hLe : ∀ t ∈ Icc 0 T, u t ≤ ∫ s in 0..t, Real.exp (-M*(t-s)) * (M*u s+error)) :
    ∀ t ∈ Icc 0 T, u t ≤ error*t := by
  let v : ℝ → ℝ := fun t => u t - error*t
  let S := v '' Icc 0 T
  let C := sSup S
  have hS₀ : v 0 ∈ S := mem_image_of_mem _ ⟨le_rfl, hT⟩
  have hUpper : BddAbove S := by
    obtain ⟨B,hB⟩ := hB
    refine ⟨B, ?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact (sub_le_self _ (mul_nonneg hError ht.1)).trans (hB t ht)
  have hC : 0 ≤ C := (by simpa [v] using h₀ : 0 ≤ v 0).trans (le_csSup hUpper hS₀)
  have hStep (t : ℝ) (ht : t ∈ Icc 0 T) : v t ≤ C*(1-Real.exp (-M*t)) := by
    let E : ℝ → ℝ := fun s => Real.exp (-M*(t-s))
    have hE : Continuous E := by unfold E; fun_prop
    have hDeriv (s : ℝ) : HasDerivAt E (M * E s) s := by
      have hArg := ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-M)
      have hExp := (Real.hasDerivAt_exp (-M*(t-s))).comp s hArg
      apply hExp.congr_deriv
      dsimp only [E]
      ring
    have hLin : (∫ s in 0..t, E s * (M*(error*s)+error)) = error*t := by
      have hDerivLin (s : ℝ) : HasDerivAt (fun s => E s * (error*s))
          (E s * (M*(error*s)+error)) s := by
        apply ((hDeriv s).mul ((hasDerivAt_id s).const_mul error)).congr_deriv
        simp only [id_eq]
        ring
      have hCont : Continuous (fun s => E s * (M*(error*s)+error)) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hDerivLin s)
        (hCont.intervalIntegrable _ _)]
      simp [E]
    have hKernel : (∫ s in 0..t, E s * (M*C)) = C*(1-Real.exp (-M*t)) := by
      have hDerivC (s : ℝ) : HasDerivAt (fun s => C * E s) (E s * (M*C)) s := by
        exact ((hDeriv s).const_mul C).congr_deriv (by ring)
      have hCont : Continuous (fun s => E s * (M*C)) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hDerivC s)
        (hCont.intervalIntegrable _ _)]
      simp only [E, sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]
      ring
    have hIntU : IntervalIntegrable (fun s => E s * (M*u s+error)) volume 0 t :=
      (((hInt t ht).const_mul M).add (intervalIntegrable_const)).continuousOn_mul hE.continuousOn
    have hIntLin : IntervalIntegrable (fun s => E s * (M*(error*s)+error)) volume 0 t :=
      (show Continuous (fun s => E s * (M*(error*s)+error)) by fun_prop).intervalIntegrable _ _
    have hIntC : IntervalIntegrable (fun s => E s * (M*C)) volume 0 t :=
      (hE.mul continuous_const).intervalIntegrable _ _
    calc
      v t ≤ (∫ s in 0..t, E s * (M*u s+error)) - error*t := sub_le_sub_right (hLe t ht) _
      _ = ∫ s in 0..t, E s * (M*v s) := by
        rw [← hLin, ← intervalIntegral.integral_sub hIntU hIntLin]
        apply intervalIntegral.integral_congr
        intro s _
        dsimp only [v]
        ring
      _ ≤ ∫ s in 0..t, E s * (M*C) := by
        have hIntV : IntervalIntegrable (fun s => E s * (M*v s)) volume 0 t :=
          (((hInt t ht).sub ((continuous_const.mul continuous_id).intervalIntegrable _ _)).const_mul M)
            |>.continuousOn_mul hE.continuousOn
        refine intervalIntegral.integral_mono_on ht.1 hIntV hIntC fun s hs => ?_
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_csSup hUpper (mem_image_of_mem _ ⟨hs.1, hs.2.trans ht.2⟩)) hM)
          (Real.exp_pos _).le
      _ = _ := hKernel
  have hCLe : C ≤ C*(1-Real.exp (-M*T)) := by
    apply csSup_le ⟨v 0,hS₀⟩
    rintro _ ⟨t,ht,rfl⟩
    refine (hStep t ht).trans (mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) hC)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.2 (neg_nonpos.mpr hM))
  have hCzero : C ≤ 0 := by
    by_contra! hPos
    have hStrict := mul_pos hPos (Real.exp_pos (-M*T))
    linarith [hStrict, mul_sub C 1 (Real.exp (-M*T))]
  intro t ht
  exact sub_nonpos.mp ((le_csSup hUpper (mem_image_of_mem v ht)).trans hCzero)

/-- A nonnegative difference bounded by the damped comparison for every positive cutoff
vanishes if the discarded term is bounded by a constant divided by the cutoff. -/
theorem eq_zero_of_damped_volterra {T B : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B) {u : ℝ → ℝ}
    (hNonneg : ∀ t ∈ Icc 0 T, 0 ≤ u t) (hBound : ∃ C, ∀ t ∈ Icc 0 T, u t ≤ C)
    (hInt : ∀ t ∈ Icc 0 T, IntervalIntegrable u volume 0 t)
    (hLe : ∀ M > 0, ∀ t ∈ Icc 0 T,
      u t ≤ ∫ s in 0..t, Real.exp (-M*(t-s)) * (M*u s+B/M)) :
    ∀ t ∈ Icc 0 T, u t = 0 := by
  intro t ht
  apply le_antisymm _ (hNonneg t ht)
  by_contra! hPos
  obtain ⟨M,hM⟩ := exists_gt (B*t / u t)
  have hMpos : 0 < M := (div_nonneg (mul_nonneg hB ht.1) hPos.le).trans_lt hM
  have hEstimate := le_mul_of_damped_volterra hT hMpos.le (div_nonneg hB hMpos.le)
    (hNonneg 0 ⟨le_rfl,hT⟩) hBound hInt (hLe M hMpos) t ht
  rw [div_mul_eq_mul_div] at hEstimate
  exact (not_le.mpr ((div_lt_iff₀ hPos).mp hM)) (by
    simpa only [mul_comm (u t) M] using (le_div_iff₀ hMpos).mp hEstimate)

noncomputable def oscillatorLaplacePotential (ω lam x : ℝ) : ℝ :=
  lam * Real.exp (2*x) + (ω^2/2) * Real.exp (4*x)

theorem integrable_oscillatorLaplacePotential_gaussian (t ω lam : ℝ) :
    Integrable (oscillatorLaplacePotential ω lam) (gaussianReal 0 t.toNNReal) :=
  ((integrable_exp_mul_gaussianReal 2).const_mul _).add ((integrable_exp_mul_gaussianReal 4).const_mul _)

theorem integral_oscillatorLaplacePotential_gaussian_le {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T)
    (ω : ℝ) {lam : ℝ} (hLam : 0 ≤ lam) :
    (∫ x, oscillatorLaplacePotential ω lam x ∂gaussianReal 0 t.toNNReal) ≤
      lam * Real.exp (2*T) + (ω^2/2) * Real.exp (8*T) := by
  unfold oscillatorLaplacePotential
  rw [integral_add ((integrable_exp_mul_gaussianReal 2).const_mul _) ((integrable_exp_mul_gaussianReal 4).const_mul _),
    integral_const_mul,integral_const_mul]
  have hExp (q : ℝ) : (∫ x, Real.exp (q*x) ∂gaussianReal 0 t.toNNReal) = Real.exp (t*q^2/2) := by
    simpa [mgf, Real.coe_toNNReal _ ht] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := t.toNNReal)) q
  rw [hExp,hExp]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hLam
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

/-- Gaussian domination bounds the error from truncating the oscillator potential
uniformly on a bounded time interval. -/
theorem oscillatorLaplacePotential_cutoff_error {t T M : ℝ} (ht : 0 ≤ t) (hT : t ≤ T)
    (hM : 0 < M) (ω : ℝ) {lam : ℝ} (hLam : 0 ≤ lam) {μ : Measure ℝ}
    (hμ : μ ≤ gaussianReal 0 t.toNNReal) :
    (∫ x, max 0 (oscillatorLaplacePotential ω lam x - M) ∂μ) ≤
      (2*lam^2*Real.exp (8*T) + 2*(ω^2/2)^2*Real.exp (32*T))/M := by
  let V := oscillatorLaplacePotential ω lam
  let W : ℝ → ℝ := fun x => (2*lam^2*Real.exp (4*x) + 2*(ω^2/2)^2*Real.exp (8*x))/M
  have hExpInt (q : ℝ) : Integrable (fun x => Real.exp (q*x)) μ :=
    (integrable_exp_mul_gaussianReal q).mono_measure hμ
  have hW : Integrable W μ :=
    (((hExpInt 4).const_mul _).add ((hExpInt 8).const_mul _)).div_const _
  have hV (x : ℝ) : max 0 (V x - M) ≤ W x := by
    have hSq : (V x)^2 ≤ 2*lam^2*Real.exp (4*x) + 2*(ω^2/2)^2*Real.exp (8*x) := by
      have hE₂ : Real.exp (2*x)^2 = Real.exp (4*x) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hE₄ : Real.exp (4*x)^2 = Real.exp (8*x) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have h := sq_nonneg (lam * Real.exp (2*x) - (ω^2/2) * Real.exp (4*x))
      unfold V oscillatorLaplacePotential
      calc
        _ ≤ 2*(lam * Real.exp (2*x))^2 + 2*((ω^2/2) * Real.exp (4*x))^2 := by linarith [h]
        _ = _ := by rw [mul_pow, mul_pow, hE₂, hE₄]; ring
    refine (max_le ?_ ?_ : max 0 (V x-M) ≤ (V x)^2/M).trans
      (div_le_div_of_nonneg_right hSq hM.le)
    · positivity
    · apply (le_div_iff₀ hM).mpr
      nlinarith [sq_nonneg (V x-M), mul_nonneg hM.le (show 0 ≤ V x by
        unfold V oscillatorLaplacePotential; positivity)]
  have hLeft : Integrable (fun x => max 0 (V x-M)) μ := by
    have hc : Continuous V := by unfold V oscillatorLaplacePotential; fun_prop
    refine hW.mono' (continuous_const.max (hc.sub continuous_const)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact hV x
  have hExp (q : ℝ) : (∫ x, Real.exp (q*x) ∂μ) ≤ Real.exp (T*q^2/2) := by
    calc
      _ ≤ ∫ x, Real.exp (q*x) ∂gaussianReal 0 t.toNNReal :=
        integral_mono_measure hμ (ae_of_all _ fun _ => (Real.exp_pos _).le) (integrable_exp_mul_gaussianReal q)
      _ = Real.exp (t*q^2/2) := by
        simpa [mgf, Real.coe_toNNReal _ ht] using
          congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := t.toNNReal)) q
      _ ≤ _ := Real.exp_le_exp.mpr (by gcongr)
  calc
    _ ≤ ∫ x, W x ∂μ := integral_mono hLeft hW hV
    _ = (2*lam^2*(∫ x, Real.exp (4*x) ∂μ) + 2*(ω^2/2)^2*(∫ x, Real.exp (8*x) ∂μ))/M := by
      dsimp only [W]
      rw [integral_div, integral_add ((hExpInt 4).const_mul _) ((hExpInt 8).const_mul _),
        integral_const_mul, integral_const_mul]
    _ ≤ _ := by
      have h₄ : (∫ x, Real.exp (4*x) ∂μ) ≤ Real.exp (8*T) := by
        convert hExp 4 using 2
        ring
      have h₈ : (∫ x, Real.exp (8*x) ∂μ) ≤ Real.exp (32*T) := by
        convert hExp 8 using 2
        ring
      apply div_le_div_of_nonneg_right _ hM.le
      exact add_le_add (mul_le_mul_of_nonneg_left h₄ (by positivity))
        (mul_le_mul_of_nonneg_left h₈ (by positivity))

theorem integral_damped_affine (t M C error : ℝ) :
    (∫ s in (0 : ℝ)..t, Real.exp (-M*(t-s)) * (M*(C+error*s)+error)) =
      C*(1-Real.exp (-M*t)) + error*t := by
  let E := fun s : ℝ => Real.exp (-M*(t-s))
  have hDeriv (s : ℝ) : HasDerivAt (fun s => E s * (C+error*s))
      (E s * (M*(C+error*s)+error)) s := by
    have hE : HasDerivAt E (E s * (-M*(0-1))) s :=
      (((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-M)).exp
    apply (hE.mul (((hasDerivAt_id s).const_mul error).const_add C)).congr_deriv
    simp only [id_eq]
    ring
  have hCont : Continuous (fun s => E s * (M*(C+error*s)+error)) := by unfold E; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hDeriv s) (hCont.intervalIntegrable _ _)]
  simp only [E,sub_self,mul_zero,Real.exp_zero,one_mul,add_zero,sub_zero]
  ring

/-- A cutoff comparison with affine majorants determines a bounded nonnegative error
without requiring the supremum defining the error to be measurable in time. -/
theorem eq_zero_of_damped_affine_comparison {T B : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B) {u : ℝ → ℝ}
    (hNonneg : ∀ t ∈ Icc 0 T, 0 ≤ u t) (hBound : ∃ C, ∀ t ∈ Icc 0 T, u t ≤ C)
    (hCompare : ∀ M > 0, ∀ C ≥ 0, (∀ s ∈ Icc 0 T, u s ≤ C + (B/M)*s) →
      ∀ t ∈ Icc 0 T, u t ≤ C*(1-Real.exp (-M*t)) + (B/M)*t) :
    ∀ t ∈ Icc 0 T, u t = 0 := by
  have hCutoff (M : ℝ) (hM : 0 < M) : ∀ t ∈ Icc 0 T, u t ≤ (B/M)*t := by
    let S := (fun t => u t - (B/M)*t) '' Icc 0 T
    let C := sSup S
    have hS₀ : u 0 - (B/M)*0 ∈ S := mem_image_of_mem _ ⟨le_rfl,hT⟩
    have hUpper : BddAbove S := by
      obtain ⟨A,hA⟩ := hBound
      refine ⟨A,?_⟩
      rintro _ ⟨t,ht,rfl⟩
      exact (sub_le_self _ (mul_nonneg (div_nonneg hB hM.le) ht.1)).trans (hA t ht)
    have hC : 0 ≤ C := (by simpa using hNonneg 0 ⟨le_rfl,hT⟩ : 0 ≤ u 0 - (B/M)*0).trans
      (le_csSup hUpper hS₀)
    have hMajorant (s : ℝ) (hs : s ∈ Icc 0 T) : u s ≤ C+(B/M)*s :=
      sub_le_iff_le_add.mp (le_csSup hUpper (mem_image_of_mem _ hs))
    have hCL : C ≤ C*(1-Real.exp (-M*T)) := by
      apply csSup_le ⟨_,hS₀⟩
      rintro _ ⟨t,ht,rfl⟩
      refine (sub_le_iff_le_add.mpr (hCompare M hM C hC hMajorant t ht)).trans ?_
      apply mul_le_mul_of_nonneg_left _ hC
      exact sub_le_sub_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.2 (neg_nonpos.mpr hM.le))) _
    have hCzero : C ≤ 0 := by
      by_contra! hp
      linarith [mul_pos hp (Real.exp_pos (-M*T)),mul_sub C 1 (Real.exp (-M*T))]
    intro t ht
    linarith [hMajorant t ht]
  intro t ht
  apply le_antisymm _ (hNonneg t ht)
  by_contra! hPos
  obtain ⟨M,hM⟩ := exists_gt (B*t/u t)
  have hMpos : 0 < M := (div_nonneg (mul_nonneg hB ht.1) hPos.le).trans_lt hM
  have hEstimate := hCutoff M hMpos t ht
  rw [div_mul_eq_mul_div] at hEstimate
  exact (not_le.mpr ((div_lt_iff₀ hPos).mp hM)) (by
    simpa only [mul_comm (u t) M] using (le_div_iff₀ hMpos).mp hEstimate)

end KPZJT.Geometry
