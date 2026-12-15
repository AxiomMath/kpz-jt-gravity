import KPZJT.Proofs.FiniteWalkArea
import KPZJT.Proofs.FiniteWalkWeak
import KPZJT.Proofs.FiniteWalkTransforms

open Set Filter MeasureTheory
open scoped Topology BigOperators BoundedContinuousFunction

namespace KPZJT

theorem norm_sub_exp_le (a b : ℂ) :
    ‖Complex.exp a-Complex.exp b‖ ≤ ‖a-b‖ * Real.exp (‖a-b‖+‖b‖) := by
  rw [show Complex.exp a-Complex.exp b = (Complex.exp (a-b)-1)*Complex.exp b by
    rw [sub_mul,one_mul,← Complex.exp_add,sub_add_cancel],norm_mul,Real.exp_add,← mul_assoc]
  have h₁ : ‖Complex.exp (a-b)-1‖ ≤ ‖a-b‖*Real.exp ‖a-b‖ := by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp (a-b) 1
  exact mul_le_mul h₁ (Complex.norm_exp_le_exp_norm _) (norm_nonneg _) (by positivity)

theorem brownianIntegrand_eq_exp_form {L : ℝ} {d : ℕ} (p : Partition L d) (z : BarnesParams d)
    (b : Profile × Profile) : brownianIntegrand p z.1 z.2.1 z.2.2 b = Complex.exp (brownianForm p b z) :=
  (Complex.exp_add _ _).symm

theorem continuous_brownianIntegrand {L : ℝ} {d : ℕ} (hL : 0 < L) (p : Partition L d)
    (z : BarnesParams d) : Continuous (brownianIntegrand p z.1 z.2.1 z.2.2) := by
  have hg : Continuous gap := continuous_fst.sub continuous_snd
  have hlog : Continuous fun b : Profile × Profile => Real.log (pathArea L (-gap b)) :=
    ((Geometry.continuous_pathArea L).comp hg.neg).log fun b => (area_pos hL _).ne'
  unfold brownianIntegrand pathEnd incrementObservable Partition.increment
  fun_prop

private noncomputable def walkGrowth (L R : ℝ) : ℝ := Real.exp (R*(2*(|Real.log L| + Real.log 2)))
private noncomputable def brownianSlope (d : ℕ) (R : ℝ) : ℝ := R*(3+2*(d:ℝ))

theorem norm_brownianIntegrand_le_exp {L : ℝ} {d : ℕ} (hL : 0 < L) (p : Partition L d)
    (z : BarnesParams d) (b : Profile × Profile) {R : ℝ} (hR : ‖z‖ ≤ R) :
    ‖brownianIntegrand p z.1 z.2.1 z.2.2 b‖ ≤ walkGrowth L R * Real.exp (brownianSlope d R * layerSize b) := by
  have hr : 0 ≤ R := (norm_nonneg z).trans hR
  rw [brownianIntegrand_eq_exp_form,walkGrowth,brownianSlope,← Real.exp_add]
  refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ((brownianForm_bound hL p b z).trans ?_))
  apply (mul_le_mul_of_nonneg_right hR (by unfold brownianBound; positivity)).trans
  unfold brownianBound layerSize
  nlinarith only [show 0 ≤ R*Real.log 2 from mul_nonneg hr (Real.log_nonneg (by norm_num))]

private noncomputable def walkForm {L : ℝ} {N d : ℕ} (p : Partition L d)
    (x : Configuration N × Configuration N) (z : BarnesParams d) : ℂ :=
  -(z.1+z.2.1) * Real.log (walkArea L x) - z.2.1 * pathEnd (gap (walkLayers L x)) +
  ∑ i, z.2.2 i * ((stepHeight L x.1 (p.x i.succ) - stepHeight L x.1 (p.x i.castSucc) : ℝ):ℂ)

theorem exp_walkForm {L : ℝ} {N d : ℕ} (p : Partition L d)
    (x : Configuration N × Configuration N) (z : BarnesParams d) :
    Complex.exp (walkForm p x z) = walkAreaWeight L z.1 z.2.1 x * stepIncrementObservable p z.2.2 x.1 :=
  Complex.exp_add _ _

private theorem norm_walkForm_sub_brownianForm_le {L : ℝ} {N d : ℕ} (hL : 0 < L) (hN : 0 < N)
    (p : Partition L d) (x : Configuration N × Configuration N) (z : BarnesParams d)
    {R S : ℝ} (hz : ‖z‖ ≤ R) (hx : layerSize (walkLayers L x) ≤ S) :
    ‖walkForm p x z - brownianForm p (walkLayers L x) z‖ ≤
      2*R*(epsilonN L N + Real.exp (2*S)/(N:ℝ)) + (d:ℝ)*R*epsilonN L N := by
  let b := walkLayers L x
  let ε := epsilonN L N
  have hr := (norm_nonneg z).trans hz
  have hu : ‖z.1‖ ≤ R := (norm_fst_le z).trans hz
  have hv : ‖z.2.1‖ ≤ R := ((norm_fst_le z.2).trans (norm_snd_le z)).trans hz
  have hw (i : Fin d) : ‖z.2.2 i‖ ≤ R :=
    ((norm_le_pi_norm z.2.2 i).trans ((norm_snd_le z.2).trans (norm_snd_le z))).trans hz
  have hgap : ‖gap (walkLayers L x)‖ ≤ S := (norm_sub_le b.1 b.2).trans hx
  have hexp : Real.exp (2*‖gap (walkLayers L x)‖) ≤ Real.exp (2*S) := Real.exp_le_exp.mpr (by linarith)
  have hlog := (walkArea_log_sub_pathArea_log_le hL hN x).trans (add_le_add_right
    (div_le_div_of_nonneg_right hexp (Nat.cast_nonneg N)) ε)
  let F (i : Fin d) := ((stepHeight L x.1 (p.x i.succ)-stepHeight L x.1 (p.x i.castSucc):ℝ):ℂ)
  let G (i : Fin d) := (p.increment b.1 i:ℂ)
  have he : walkForm p x z - brownianForm p b z =
      -(z.1+z.2.1)*((Real.log (walkArea L x):ℂ)-(Real.log (pathArea L (-gap b)):ℂ)) +
        ∑ i, z.2.2 i * (F i-G i) := by
    simp only [walkForm,brownianForm,LinearMap.coe_mk,AddHom.coe_mk,F,G,b,mul_sub,Finset.sum_sub_distrib]
    ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,norm_neg,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul ((norm_add_le _ _).trans (by linarith)) hlog (abs_nonneg _) (by positivity)
  · refine (norm_sum_le _ _).trans ?_
    have hh (i : Fin d) : ‖z.2.2 i*(F i-G i)‖ ≤ R*ε := by
      simp only [F,G,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul (hw i) ((abs_sub_comm ..).trans_le (abs_sub_increment_step hL p x.1 i)) (abs_nonneg _) hr
    calc
      _ ≤ ∑ _ : Fin d, R*ε := Finset.sum_le_sum (fun i _ => hh i)
      _ = _ := by simp [nsmul_eq_mul,ε,mul_assoc]

noncomputable def finiteWalkIntegrand {L : ℝ} {N d : ℕ} (p : Partition L d)
    (z : BarnesParams d) (x : Configuration N × Configuration N) : ℂ :=
  normalizedWalkMellin L (layerEncode N x) (z.1+z.2.1) * Complex.exp (walkForm p x z)

private theorem finiteWalkIntegrand_integral {L : ℝ} {N d : ℕ} (hL : 0 < L) (hN : 0 < N)
    (p : Partition L d) (z : BarnesParams d) :
    asepFiniteNumerator p N z.1 z.2.1 z.2.2 =
      ∫ x, finiteWalkIntegrand p z x ∂(fairWords N).prod (fairWords N) := by
  rw [asepFiniteNumerator_eq_layerIntegral hL hN p]
  simp only [finiteWalkIntegrand,exp_walkForm,mul_assoc]

theorem finiteWalkIntegrand_tendsto_brownian_mul_of_seq {L : ℝ} {d : ℕ} (hL : 0 < L)
    (p : Partition L d) {K : Set (BarnesParams d)} (hK : IsCompact K)
    {ν : ℕ → ℕ} (hν : Tendsto ν atTop atTop) {z : ℕ → BarnesParams d} {w : BarnesParams d}
    (hzK : ∀ n, z n ∈ K) (hwK : w ∈ K) (hz : Tendsto z atTop (𝓝 w)) (Ψ : Profile →ᵇ ℂ) :
    Tendsto (fun n => ∫ x, finiteWalkIntegrand p (z n) x * Ψ (interpolatedHeight L x.1)
      ∂(fairWords (ν n+1)).prod (fairWords (ν n+1))) atTop
      (𝓝 (∫ b, brownianIntegrand p w.1 w.2.1 w.2.2 b * Ψ b.1 ∂layerLaw L)) := by
  obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
  have hr := (norm_nonneg w).trans (hR w hwK)
  let C := walkGrowth L R
  let c := brownianSlope d R
  have hC : 0 ≤ C := (Real.exp_pos _).le
  have hc : 0 ≤ c := mul_nonneg hr (by positivity)
  let F (n : ℕ) (x : Configuration (ν n+1) × Configuration (ν n+1)) := finiteWalkIntegrand p (z n) x
  let G (n : ℕ) (x : Configuration (ν n+1) × Configuration (ν n+1)) :=
    brownianIntegrand p w.1 w.2.1 w.2.2 (walkLayers L x)
  let Ksum := (fun y : BarnesParams d => y.1+y.2.1) '' K
  have hsum : IsCompact Ksum := hK.image (by fun_prop)
  have hmel {a : ℝ} (ha : 0 < a) : ∀ᶠ n in atTop, ∀ x : Configuration (ν n+1) × Configuration (ν n+1),
      ‖normalizedWalkMellin L (layerEncode (ν n+1) x) ((z n).1+(z n).2.1)-1‖ < a := by
    filter_upwards [hν.eventually (walkMellin_eventually_uniform hL hsum ha)] with n hn x
    simpa only [dist_eq_norm,normalizedWalkMellin] using hn (layerEncode (ν n+1) x) _ ⟨z n,hzK n,rfl⟩
  have hcont : Continuous (fun b => brownianIntegrand p w.1 w.2.1 w.2.2 b * Ψ b.1) :=
    (continuous_brownianIntegrand hL p w).mul (Ψ.continuous.comp continuous_fst)
  have ht : Tendsto (fun n => ∫ x, G n x * Ψ (interpolatedHeight L x.1)
      ∂(fairWords (ν n+1)).prod (fairWords (ν n+1))) atTop
      (𝓝 (∫ b, brownianIntegrand p w.1 w.2.1 w.2.2 b * Ψ b.1 ∂layerLaw L)) := by
    have hbound (b : Profile × Profile) :
        ‖brownianIntegrand p w.1 w.2.1 w.2.2 b * Ψ b.1‖ ≤ (C*‖Ψ‖) * Real.exp (c*layerSize b) := by
      rw [norm_mul]
      exact (mul_le_mul (norm_brownianIntegrand_le_exp hL p w b (hR w hwK)) (Ψ.norm_coe_le_norm _) (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    have h := (fairLayers_tendsto_integral_exp_growth hL hcont (mul_nonneg hC (norm_nonneg _)) hc hbound).comp hν
    refine h.congr fun n => ?_
    rw [Function.comp_apply,fairLayerLaw_coe,integral_map Measurable.of_discrete.aemeasurable
      hcont.aestronglyMeasurable]
    rfl
  have hglobal : ∀ᶠ n in atTop, ∀ x, ‖F n x-G n x‖ ≤ 3*C*Real.exp (c*layerSize (walkLayers L x)) := by
      filter_upwards [hmel zero_lt_one] with n hn x
      let m := normalizedWalkMellin L (layerEncode (ν n+1) x) ((z n).1+(z n).2.1)
      have hm : ‖m‖ ≤ 2 := by
        have hp : ‖m‖ ≤ ‖m-1‖+1 := by simpa only [sub_add_cancel,norm_one] using norm_add_le (m-1) 1
        linarith [hn x]
      have hF := norm_walkAreaWeight_mul_stepIncrementObservable_le hL (Nat.succ_pos (ν n)) p (z n) x (hR _ (hzK n))
      have hG := norm_brownianIntegrand_le_exp hL p w (walkLayers L x) (hR w hwK)
      change ‖m * Complex.exp (walkForm p x (z n)) - G n x‖ ≤ _
      rw [exp_walkForm]
      apply (norm_sub_le _ _).trans
      rw [norm_mul]
      have hF' : ‖walkAreaWeight L (z n).1 (z n).2.1 x * stepIncrementObservable p (z n).2.2 x.1‖ ≤
          C * Real.exp (c * layerSize (walkLayers L x)) := hF
      exact (add_le_add (mul_le_mul hm hF' (norm_nonneg _) (by norm_num)) hG).trans_eq (by ring)
  have hlocal (S δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop, ∀ x,
      layerSize (walkLayers L x) ≤ S → ‖F n x-G n x‖ ≤ δ := by
      let S' := max 0 S
      let M := ‖w‖ * (2*|Real.log L|+(3+2*(d:ℝ))*S')
      let D := 2*|Real.log L|+(3+2*(d:ℝ))*S'
      let B := C * Real.exp (c*S')
      let a := min 1 (δ / (2 * Real.exp (1+M)))
      have ha : 0 < a := lt_min zero_lt_one (by positivity)
      have hB : 0 < B := mul_pos (Real.exp_pos _) (Real.exp_pos _)
      have hu (n : ℕ) (x : Configuration (ν n+1) × Configuration (ν n+1))
          (hx : layerSize (walkLayers L x) ≤ S) :
          ‖walkForm p x (z n) - brownianForm p (walkLayers L x) w‖ ≤
            2*R*(epsilonN L (ν n+1)+Real.exp (2*S')/(ν n+1:ℕ)) + (d:ℝ)*R*epsilonN L (ν n+1) + ‖z n-w‖*D := by
        rw [← sub_add_sub_cancel (walkForm p x (z n)) (brownianForm p (walkLayers L x) (z n))
          (brownianForm p (walkLayers L x) w),← map_sub]
        refine (norm_add_le _ _).trans (add_le_add
          (norm_walkForm_sub_brownianForm_le hL (Nat.succ_pos (ν n)) p x (z n) (hR _ (hzK n))
            (hx.trans (le_max_right _ _))) ?_)
        refine (brownianForm_bound hL p (walkLayers L x) (z n-w)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        unfold brownianBound D
        exact add_le_add_right (mul_le_mul_of_nonneg_left (hx.trans (le_max_right _ _)) (by positivity)) _
      have hε : Tendsto (fun n => epsilonN L (ν n+1)) atTop (𝓝 0) :=
        (epsilonN_tendsto_zero L).comp ((tendsto_add_atTop_nat 1).comp hν)
      have hdiv : Tendsto (fun n => Real.exp (2*S')/((ν n+1:ℕ):ℝ)) atTop (𝓝 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat _).comp ((tendsto_add_atTop_nat 1).comp hν)
      have hparam : Tendsto (fun n => ‖z n-w‖) atTop (𝓝 0) := by
        simpa only [sub_self,norm_zero] using (hz.sub_const w).norm
      have hy : ∀ᶠ n in atTop, 2*R*(epsilonN L (ν n+1)+Real.exp (2*S')/(ν n+1:ℕ)) +
          (d:ℝ)*R*epsilonN L (ν n+1) + ‖z n-w‖*D < a := by
        have h := (((hε.add hdiv).const_mul (2*R)).add (hε.const_mul ((d:ℝ)*R))).add (hparam.mul_const D)
        simp only [add_zero,mul_zero,zero_mul] at h
        exact h.eventually_lt_const ha
      filter_upwards [hy,hmel (show 0 < δ/(2*B) by positivity)] with n hn hm x hx
      have hx' := hx.trans (le_max_right 0 S)
      let f := Complex.exp (walkForm p x (z n))
      let g := brownianIntegrand p w.1 w.2.1 w.2.2 (walkLayers L x)
      let m := normalizedWalkMellin L (layerEncode (ν n+1) x) ((z n).1+(z n).2.1)
      have hf : ‖f‖ ≤ B := by
        dsimp only [f]
        rw [exp_walkForm]
        exact (norm_walkAreaWeight_mul_stepIncrementObservable_le hL (Nat.succ_pos (ν n)) p (z n) x
          (hR _ (hzK n))).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left hx' hc)) hC)
      have hfg : ‖f-g‖ ≤ δ/2 := by
        change ‖Complex.exp (walkForm p x (z n)) - brownianIntegrand p w.1 w.2.1 w.2.2 _‖ ≤ _
        rw [brownianIntegrand_eq_exp_form]
        have hh := (hu n x hx).trans hn.le
        have hM : ‖brownianForm p (walkLayers L x) w‖ ≤ M := by
          refine (brownianForm_bound hL p _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          unfold brownianBound
          exact add_le_add_right (mul_le_mul_of_nonneg_left hx' (by positivity)) _
        apply (norm_sub_exp_le _ _).trans
        apply (mul_le_mul (hh.trans (min_le_right _ _)) (Real.exp_le_exp.mpr
          (add_le_add (hh.trans (min_le_left _ _)) hM)) (Real.exp_pos _).le (by positivity)).trans_eq
        field_simp
      change ‖m*f-g‖ ≤ δ
      rw [show m*f-g = (m-1)*f+(f-g) by ring]
      refine (norm_add_le _ _).trans ((add_le_add (show ‖(m-1)*f‖ ≤ δ/2 from ?_) hfg).trans_eq (by ring))
      rw [norm_mul]
      calc
        _ ≤ (δ/(2*B))*B := mul_le_mul (hm x).le hf (norm_nonneg _) (by positivity)
        _ = _ := by field_simp
  have hdist : Tendsto (fun n => dist
      (∫ x, F n x * Ψ (interpolatedHeight L x.1) ∂(fairWords (ν n+1)).prod (fairWords (ν n+1)))
      (∫ x, G n x * Ψ (interpolatedHeight L x.1) ∂(fairWords (ν n+1)).prod (fairWords (ν n+1)))) atTop (𝓝 0) := by
    apply fairWords_integral_dist_tendsto_zero hL (C := 3*C*‖Ψ‖) (by positivity) hc
    · filter_upwards [hglobal] with n hn x
      rw [← sub_mul,norm_mul]
      exact (mul_le_mul (hn x) (Ψ.norm_coe_le_norm _) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    · intro S δ hδ
      filter_upwards [hlocal S (δ/(‖Ψ‖+1)) (by positivity)] with n hn x hx
      rw [← sub_mul,norm_mul]
      calc
        _ ≤ (δ/(‖Ψ‖+1))*(‖Ψ‖+1) := mul_le_mul (hn x hx)
          ((Ψ.norm_coe_le_norm _).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _) (by positivity)
        _ = _ := div_mul_cancel₀ _ (by positivity)
  exact ht.congr_dist (hdist.congr fun n => dist_comm _ _)

theorem finiteWalkIntegrand_tendsto_brownian_of_seq {L : ℝ} {d : ℕ} (hL : 0 < L)
    (p : Partition L d) {K : Set (BarnesParams d)} (hK : IsCompact K)
    {ν : ℕ → ℕ} (hν : Tendsto ν atTop atTop) {z : ℕ → BarnesParams d} {w : BarnesParams d}
    (hzK : ∀ n, z n ∈ K) (hwK : w ∈ K) (hz : Tendsto z atTop (𝓝 w)) :
    Tendsto (fun n => asepFiniteNumerator p (ν n+1) (z n).1 (z n).2.1 (z n).2.2)
      atTop (𝓝 (brownianNumerator p w.1 w.2.1 w.2.2)) := by
  have h := finiteWalkIntegrand_tendsto_brownian_mul_of_seq hL p hK hν hzK hwK hz 1
  simp only [FunLike.coe_one,Pi.one_apply,mul_one,← finiteWalkIntegrand_integral hL (Nat.succ_pos _) p,
    brownianNumerator] at h ⊢
  exact h

theorem asepFiniteNumerator_tendstoUniformlyOn_brownian {L : ℝ} {d : ℕ} (hL : 0 < L)
    (p : Partition L d) {K : Set (BarnesParams d)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n z => asepFiniteNumerator p (n+1) z.1 z.2.1 z.2.2)
      (fun z => brownianNumerator p z.1 z.2.1 z.2.2) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  by_contra! h
  obtain ⟨ε,hε,hbad⟩ := h
  have hb (n : ℕ) : ∃ k ≥ n, ∃ z ∈ K,
      ε ≤ dist (asepFiniteNumerator p (k+1) z.1 z.2.1 z.2.2) (brownianNumerator p z.1 z.2.1 z.2.2) := by
    obtain ⟨k,hk,z,hz,hd⟩ := frequently_atTop.mp hbad n
    exact ⟨k,hk,z,hz,by simpa only [dist_comm] using hd⟩
  choose ν hν z hz hb' using hb
  obtain ⟨w,hw,φ,hφ,hz'⟩ := hK.tendsto_subseq hz
  have hν' : Tendsto ν atTop atTop := tendsto_atTop.mpr fun k => (eventually_ge_atTop k).mono fun n hn => hn.trans (hν n)
  have hf := finiteWalkIntegrand_tendsto_brownian_of_seq hL p hK (hν'.comp hφ.tendsto_atTop)
    (fun n => hz (φ n)) hw hz'
  have hg := (brownian_entire hL p w (mem_univ _)).continuousAt.tendsto.comp hz'
  have ht := hf.dist hg
  rw [dist_self] at ht
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const hε).exists
  exact (not_lt.mpr (hb' (φ n))) hn

end KPZJT
