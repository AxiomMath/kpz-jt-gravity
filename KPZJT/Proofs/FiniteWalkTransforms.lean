import KPZJT.Proofs.FiniteWords
import KPZJT.Proofs.FiniteWalkBounds
import KPZJT.Proofs.FiniteCosLimit

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators

namespace KPZJT

private def consSpin (N : ℕ) : Bool × Configuration N ≃ Configuration (N+1) where
  toFun x := Fin.cons x.1 x.2
  invFun τ := (τ 0, fun i => τ i.succ)
  left_inv x := by ext i <;> simp
  right_inv τ := by ext i; exact Fin.cases (by simp) (fun j => by simp) i

theorem fairWords_wordTiltFactor {N : ℕ} (word : List ℂ) (hword : word.length = N) :
    (∫ τ, wordTiltFactor word (List.ofFn τ) ∂fairWords N) = (word.map Complex.cosh).prod := by
  subst N
  induction word with
  | nil => simp [wordTiltFactor]
  | cons s word ih =>
    let c := consSpin word.length
    let μ := uniformOn (univ : Set Bool)
    let F (τ : Configuration (word.length+1)) := wordTiltFactor (s::word) (List.ofFn τ)
    have hc : MeasurePreserving c (μ.prod (fairWords word.length)) (fairWords (word.length+1)) := by
      rw [fairWords,← uniform_univ_prod]
      exact uniform_univ_equiv c
    change (∫ τ, F τ ∂fairWords (word.length+1)) = _
    rw [← hc.map_eq,integral_map hc.measurable.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
    have he (x : Bool × Configuration word.length) : F (c x) =
        (if x.1 then Complex.exp (-s) else Complex.exp s) * wordTiltFactor word (List.ofFn x.2) := by
      simp only [F,c,consSpin,Equiv.coe_fn_mk,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,
        wordTiltFactor,List.zipWith_cons_cons,List.prod_cons]
    simp_rw [he]
    rw [integral_prod_mul (fun b : Bool => if b then Complex.exp (-s) else Complex.exp s)
      (fun τ : Configuration word.length => wordTiltFactor word (List.ofFn τ)),ih]
    simp only [μ,integral_uniform_fintype,Fintype.card_bool,Fintype.sum_bool,List.map_cons,List.prod_cons,
      Bool.false_eq_true,ite_false,ite_true,Complex.real_smul,Complex.ofReal_inv]
    rw [Complex.cosh]
    norm_num
    simp
    left
    ring

private theorem map_cosh_blockTiltWord {d : ℕ} (m : Fin d → ℕ) (s : Fin d → ℂ) :
    ((blockTiltWord m s).map Complex.cosh).prod = ∏ i, (Complex.cosh (s i))^(m i) := by
  have hr (k : ℕ) (t : ℂ) : (List.replicate k (Complex.cosh t)).prod = (Complex.cosh t)^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [List.replicate_succ,List.prod_cons,ih,pow_succ']
  induction d with
  | zero => simp [blockTiltWord]
  | succ d ih =>
    rw [blockTiltWord,List.ofFn_succ,List.flatten_cons,List.map_append,List.prod_append,List.map_replicate,
      hr,Fin.prod_univ_succ]
    exact congrArg ((Complex.cosh (s 0))^(m 0) * ·) (ih (fun i => m i.succ) (fun i => s i.succ))

theorem fairWords_heightObservable {N d : ℕ} (mesh : FinitePartition N d) (s : Fin d → ℂ) :
    (∫ τ, heightObservable τ mesh.k s ∂fairWords N) =
      ∏ i, (Complex.cosh (s i))^(blockSize mesh.k i) := by
  simp_rw [← wordTiltFactor_blockTiltWord mesh s]
  rw [fairWords_wordTiltFactor _ (blockTiltWord_length mesh s),map_cosh_blockTiltWord]

theorem fairWords_stepIncrementObservable {L : ℝ} {N d : ℕ} (p : Partition L d)
    (mesh : FinitePartition N d) (hm : mesh.k = meshIndex p N) (θ : Fin d → ℝ) :
    (∫ τ, stepIncrementObservable p (fun i => (θ i:ℂ) * Complex.I) τ ∂fairWords N) =
      ∏ i, ((Real.cos ((epsilonN L N/2)*θ i):ℝ):ℂ)^(blockSize mesh.k i) := by
  let s (i : Fin d) : ℂ := -((epsilonN L N/2:ℝ):ℂ) * (θ i:ℂ) * Complex.I
  have he (τ : Configuration N) : stepIncrementObservable p (fun i => (θ i:ℂ)*Complex.I) τ =
      heightObservable τ mesh.k s := by
    unfold stepIncrementObservable heightObservable stepHeight
    simp only [hm,meshIndex,s,← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  simp_rw [he,fairWords_heightObservable]
  apply Finset.prod_congr rfl
  intro i _
  dsimp only [s]
  rw [Complex.cosh_mul_I,neg_mul,Complex.cos_neg,← Complex.ofReal_mul,Complex.ofReal_cos]

theorem meshIndex_div_tendsto {L : ℝ} {d : ℕ} (hL : 0 < L) (p : Partition L d) (i : Fin (d+1)) :
    Tendsto (fun n : ℕ => (meshIndex p (n+1) i:ℝ)/(n+1:ℕ))
      atTop (𝓝 (p.x i/L)) := by
  have hx : 0 ≤ p.x i := p.left ▸ p.strictMono.monotone (Fin.zero_le i)
  have hN : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  refine ((tendsto_nat_floor_mul_div_atTop (div_nonneg hx hL.le)).comp hN).congr fun n => ?_
  simp only [Function.comp_apply,meshIndex,mul_comm (p.x i/L),← mul_div_assoc]

theorem blockSize_meshIndex_div_tendsto {L : ℝ} {d : ℕ} (hL : 0 < L) (p : Partition L d) (i : Fin d) :
    Tendsto (fun n : ℕ => (blockSize (meshIndex p (n+1)) i:ℝ)/(n+1:ℕ)) atTop (𝓝 (p.width i/L)) := by
  have h := (meshIndex_div_tendsto hL p i.succ).sub (meshIndex_div_tendsto hL p i.castSucc)
  rw [← sub_div,← Partition.width] at h
  refine h.congr' ?_
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (meshIndex_eventually_strictMono p hL)] with n hn
  rw [blockSize,Nat.cast_sub (hn i.castSucc_lt_succ).le,sub_div]

theorem fairWords_step_charFun_tendsto {L : ℝ} {d : ℕ} (hL : 0 < L) (p : Partition L d) (θ : Fin d → ℝ) :
    Tendsto (fun n : ℕ => ∫ τ, stepIncrementObservable p (fun i => (θ i:ℂ)*Complex.I) τ ∂fairWords (n+1)) atTop
      (𝓝 (Complex.exp (∑ i, (-p.width i * (θ i)^2 / 2:ℝ)))) := by
  let m (n : ℕ) (i : Fin d) := blockSize (meshIndex p (n+1)) i
  have hp (i : Fin d) : Tendsto
      (fun n : ℕ => ((Real.cos ((epsilonN L (n+1)/2)*θ i):ℝ):ℂ)^(m n i)) atTop
      (𝓝 (Complex.exp (-p.width i * (θ i)^2 / 2:ℝ))) := by
    have h := tendsto_cos_pow_rademacher hL (θ i) (blockSize_meshIndex_div_tendsto hL p i)
    rw [show -(p.width i/L)*L*(θ i)^2/2 = -p.width i*(θ i)^2/2 by field_simp] at h
    have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp h
    rw [Complex.ofReal_exp] at ht
    exact ht.congr fun n => by simp [Function.comp_apply,m]
  have h := tendsto_finsetProd Finset.univ (fun i _ => hp i)
  rw [← Complex.exp_sum] at h
  refine h.congr' ?_
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (meshIndex_eventually_strictMono p hL)] with n hn
  obtain ⟨hfirst,hlast⟩ := meshIndex_endpoints p hL (n+1)
  let mesh : FinitePartition (n+1) d := ⟨meshIndex p (n+1),hfirst,hlast,hn⟩
  exact (fairWords_stepIncrementObservable p mesh rfl θ).symm

theorem wiener_increments_standard {L : ℝ} {d : ℕ} (hL : 0 < L) (p : Partition L d) (lam : Fin d → ℂ) :
    (∫ f, incrementObservable p lam f ∂wienerLaw L 1) =
      Complex.exp (∑ i, (p.width i:ℂ) * (lam i)^2 / 2) := by
  have hs : (wienerLaw L 1).map (fun f : Profile => Real.sqrt 2 • f) = wienerLaw L 2 := by
    rw [wienerLaw,Geometry.wienerMeasure_map_smul, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
      wienerLaw,one_mul,Real.toNNReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  let r := ((Real.sqrt 2):ℂ)
  let obs := incrementObservable p (fun i => lam i / r)
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num)).ne'
  have hr' : r^2 = 2 := by
    dsimp [r]
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))
  have hobs (f : Profile) : obs (Real.sqrt 2 • f) = incrementObservable p lam f := by
    unfold obs incrementObservable
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Partition.increment, ContinuousMap.smul_apply, smul_eq_mul, ← mul_sub, Complex.ofReal_mul]
    change lam i / r * (r * _) = _
    field_simp
  have hmap : (∫ f, obs f ∂wienerLaw L 2) = ∫ f, obs (Real.sqrt 2 • f) ∂wienerLaw L 1 := by
    rw [← hs,integral_map (measurable_const_smul _).aemeasurable]
    unfold obs incrementObservable Partition.increment
    exact (show Continuous _ from by fun_prop).aestronglyMeasurable
  have h := wiener_increments hL p (fun i => lam i / r) Finset.univ
  change (∫ f, obs f ∂wienerLaw L 2) = _ at h
  rw [hmap] at h
  simp only [hobs] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_pow,hr']
  ring

theorem abs_sub_increment_step {L : ℝ} {N d : ℕ} (hL : 0 < L) (p : Partition L d)
    (τ : Configuration N) (i : Fin d) :
    |p.increment (interpolatedHeight L τ) i - (stepHeight L τ (p.x i.succ)-stepHeight L τ (p.x i.castSucc))|
      ≤ epsilonN L N := by
  rw [Partition.increment,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by linarith [abs_interpolatedHeight_sub_step hL τ p i.succ,
    abs_interpolatedHeight_sub_step hL τ p i.castSucc])

theorem fairWords_interpolated_charFun_tendsto {L : ℝ} {d : ℕ} (hL : 0 < L) (p : Partition L d)
    (θ : Fin d → ℝ) :
    Tendsto (fun n : ℕ => ∫ τ, incrementObservable p (fun i => (θ i:ℂ)*Complex.I) (interpolatedHeight L τ)
      ∂fairWords (n+1)) atTop
      (𝓝 (∫ f, incrementObservable p (fun i => (θ i:ℂ)*Complex.I) f ∂wienerLaw L 1)) := by
  let s (i : Fin d) := (θ i:ℂ)*Complex.I
  let A (n : ℕ) (τ : Configuration (n+1)) := ∑ i, s i * (p.increment (interpolatedHeight L τ) i:ℂ)
  let B (n : ℕ) (τ : Configuration (n+1)) := ∑ i, s i *
    ((stepHeight L τ (p.x i.succ)-stepHeight L τ (p.x i.castSucc):ℝ):ℂ)
  let b := ∑ i, ‖s i‖
  have hAB (n : ℕ) (τ : Configuration (n+1)) : ‖A n τ - B n τ‖ ≤ b * epsilonN L (n+1) := by
    simp only [A,B,b,← Finset.sum_sub_distrib,Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_sub_increment_step hL p τ i) (norm_nonneg _)
  have hb : Tendsto (fun n : ℕ => b * epsilonN L (n+1)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using ((epsilonN_tendsto_zero L).comp (tendsto_add_atTop_nat 1)).const_mul b
  have hdist : Tendsto (fun n => dist (∫ τ, Complex.exp (B n τ) ∂fairWords (n+1))
      (∫ τ, Complex.exp (A n τ) ∂fairWords (n+1))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hb.const_mul 2) (.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [hb.eventually_lt_const zero_lt_one] with n hn
    rw [dist_comm,dist_eq_norm,← integral_sub Integrable.of_finite Integrable.of_finite]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ _ : Configuration (n+1), 2 * (b * epsilonN L (n+1)) ∂fairWords (n+1) := by
        apply integral_mono Integrable.of_finite Integrable.of_finite
        intro τ
        have hre : (B n τ).re = 0 := by
          simp only [B,s,Complex.re_sum,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
            Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,Finset.sum_const_zero]
        dsimp only
        rw [show Complex.exp (A n τ) = Complex.exp (A n τ - B n τ) * Complex.exp (B n τ) by
          rw [← Complex.exp_add,sub_add_cancel],← sub_one_mul,norm_mul,Complex.norm_exp,hre,Real.exp_zero,mul_one]
        exact (Complex.norm_exp_sub_one_le ((hAB n τ).trans hn.le)).trans
          (mul_le_mul_of_nonneg_left (hAB n τ) (by norm_num))
      _ = _ := by simp
  have ht := fairWords_step_charFun_tendsto hL p θ
  change Tendsto (fun n => ∫ τ, Complex.exp (B n τ) ∂fairWords (n+1)) atTop _ at ht
  rw [wiener_increments_standard hL p]
  have hs : (∑ i, (p.width i:ℂ)*(s i)^2/2) = (∑ i, (-p.width i*(θ i)^2/2:ℝ):ℂ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    simp only [s,mul_pow,Complex.I_sq]
    ring
  rw [hs]
  exact ht.congr_dist hdist

end KPZJT
