import KPZJT.Proofs.FiniteWalkTests

open Set Filter MeasureTheory
open scoped Topology BigOperators BoundedContinuousFunction ENNReal

namespace KPZJT

theorem integral_asepProfileLaw_eq_wordTest {L : ℝ} {N : ℕ} (hL : 0 < L) (hN : 0 < N)
    (u v : ℝ) (f : Profile →ᵇ ℝ) :
    ((∫ b, f b ∂asepProfileLaw L N u v 1 1 : ℝ):ℂ) =
      stationaryWordTest (N := N) L u v (fun τ => (f (interpolatedHeight L τ):ℂ)) := by
  have hR : physicalRates (qN L N) (scaledRates L N u v 1 1) :=
    rootRates_physical (scaledRoots_physical hL hN zero_lt_one zero_lt_one)
  rw [asepProfileLaw,integral_finsetSum_measure (fun _ _ => (integrable_dirac (by finiteness)).smul_measure
    (by finiteness)),stationaryWordTest]
  simp only [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (asepMass_nonneg hR _),smul_eq_mul,
    Complex.ofReal_sum,Complex.ofReal_mul]

theorem integral_layerWeight_test_eq_profileLaw {L : ℝ} (hL : 0 < L) (u v : ℝ) (f : Profile →ᵇ ℝ) :
    (∫ b, (layerWeight L u v b:ℂ) * (f b.1:ℂ) ∂layerLaw L)/(brownianZ L u v:ℂ) =
      ((∫ b, f b ∂profileLaw L u v : ℝ):ℂ) := by
  have hZ := brownianZ_pos hL u v
  rw [profileLaw,integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable,
    tiltedLayerLaw,integral_withDensity_eq_integral_toReal_smul₀
      ((integrable_layerWeight hL u v).aemeasurable.div_const _).ennreal_ofReal]
  · simp_rw [ENNReal.toReal_ofReal (div_nonneg (layerWeight_pos hL u v _).le hZ.le),smul_eq_mul,
      ← integral_complex_ofReal,Complex.ofReal_mul,Complex.ofReal_div]
    rw [← integral_div]
    exact integral_congr_ae (ae_of_all _ fun b => by ring)
  · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top

theorem weakProfileLimit_liggett {L : ℝ} (hL : 0 < L) (u v : ℝ) :
    WeakProfileLimit (fun N => asepProfileLaw L N u v 1 1) (profileLaw L u v) := by
  refine ⟨profileLaw_probability hL u v,fun N hN => asepProfileLaw_isProbabilityMeasure hL hN zero_lt_one zero_lt_one,?_⟩
  intro f
  let p := oneBlock L hL
  let z : BarnesParams 1 := (u,v,0)
  let Ψ : Profile →ᵇ ℂ := f.comp _ Complex.isometry_ofReal.lipschitzWith
  have hnum := finiteWalkIntegrand_tendsto_brownian_mul_of_seq hL p (isCompact_singleton (x := z))
    (ν := id) tendsto_id (z := fun _ => z) (fun _ => mem_singleton _) (mem_singleton _) tendsto_const_nhds Ψ
  have hnum' : Tendsto (fun n : ℕ => walkWeightedTest (N := n+1) L u v
      (fun τ => (f (interpolatedHeight L τ):ℂ))) atTop
      (𝓝 (∫ b, (layerWeight L u v b:ℂ)*(f b.1:ℂ) ∂layerLaw L)) := by
    simp only [id_eq,z,brownianIntegrand_zero hL] at hnum
    apply hnum.congr
    intro n
    apply integral_congr_ae
    refine ae_of_all _ fun b => ?_
    change finiteWalkIntegrand p ((u:ℂ), (v:ℂ), 0) b * (f (interpolatedHeight L b.1):ℂ) =
      walkDensity L u v b * (f (interpolatedHeight L b.1):ℂ)
    unfold finiteWalkIntegrand walkDensity
    rw [exp_walkForm]
    simp [stepIncrementObservable]
  have hden := finiteWalkIntegrand_tendsto_brownian_of_seq hL p (isCompact_singleton (x := z))
    (ν := id) tendsto_id (z := fun _ => z) (fun _ => mem_singleton _) (mem_singleton _) tendsto_const_nhds
  simp only [z,id_eq,brownian_zero hL] at hden
  have hne : (brownianZ L u v:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (brownianZ_pos hL u v).ne'
  have hz := (hnum'.div hden hne)
  rw [integral_layerWeight_test_eq_profileLaw hL] at hz
  have hs := Complex.continuous_re.continuousAt.tendsto.comp hz
  simp only [Complex.ofReal_re] at hs
  refine hs.congr' ?_
  filter_upwards [hden.eventually_ne hne] with n hn
  rw [Function.comp_apply,Pi.div_apply,← walkWeightedTest_factor hL (Nat.succ_pos n),mul_div_cancel_right₀ _ hn]
  rw [← integral_asepProfileLaw_eq_wordTest hL (Nat.succ_pos n) u v f]
  rfl

private theorem compactUniform_of_seq {X E : Type*} [MetricSpace X] [MetricSpace E]
    {K : Set X} (hK : IsCompact K) {F : ℕ → X → E} {G : X → E} (hG : Continuous G)
    (h : ∀ {ν : ℕ → ℕ}, Tendsto ν atTop atTop → ∀ {z : ℕ → X} {w : X},
      (∀ n, z n ∈ K) → w ∈ K → Tendsto z atTop (𝓝 w) →
      Tendsto (fun n => F (ν n) (z n)) atTop (𝓝 (G w))) :
    TendstoUniformlyOn F G atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  by_contra! hb
  obtain ⟨ε,hε,hbad⟩ := hb
  have hs (n : ℕ) : ∃ k ≥ n, ∃ z ∈ K, ε ≤ dist (F k z) (G z) := by
    obtain ⟨k,hk,z,hz,hd⟩ := frequently_atTop.mp hbad n
    exact ⟨k,hk,z,hz,by simpa only [dist_comm] using hd⟩
  choose ν hν z hz hs' using hs
  obtain ⟨w,hw,φ,hφ,hz'⟩ := hK.tendsto_subseq hz
  have hν' : Tendsto ν atTop atTop := tendsto_atTop.mpr fun k => (eventually_ge_atTop k).mono fun n hn => hn.trans (hν n)
  have hf := h (hν'.comp hφ.tendsto_atTop) (fun n => hz (φ n)) hw hz'
  have hg := hG.continuousAt.tendsto.comp hz'
  have ht := hf.dist hg
  rw [dist_self] at ht
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const hε).exists
  exact (not_lt.mpr (hs' (φ n))) hn

set_option maxHeartbeats 650000 in
theorem scaledStepTransform_tendstoUniformlyOn_liggett {L : ℝ} {d : ℕ} (hL : 0 < L)
    (p : Partition L d) {K : Set (ℝ × ℝ × (Fin d → ℂ))} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n z => scaledStepTransform p (n+1) z.1 z.2.1 z.2.2)
      (fun z => brownianNumerator p z.1 z.2.1 z.2.2 / (brownianZ L z.1 z.2.1:ℂ)) atTop K := by
  let f (z : ℝ × ℝ × (Fin d → ℂ)) : BarnesParams d := (z.1,z.2.1,z.2.2)
  let g (z : ℝ × ℝ × (Fin d → ℂ)) : BarnesParams 1 := (z.1,z.2.1,0)
  let one := oneBlock L hL
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hb {a : ℕ} (p' : Partition L a) : Continuous (fun z : BarnesParams a => brownianNumerator p' z.1 z.2.1 z.2.2) :=
    continuous_iff_continuousAt.mpr (fun z => (brownian_entire hL p' z (mem_univ z)).continuousAt)
  have hd : Continuous (fun z : ℝ × ℝ × (Fin d → ℂ) => (brownianZ L z.1 z.2.1:ℂ)) := by
    have h := (hb one).comp hg
    change Continuous (fun z : ℝ × ℝ × (Fin d → ℂ) => brownianNumerator one z.1 z.2.1 0) at h
    simpa only [brownian_zero hL] using h
  apply compactUniform_of_seq hK ((hb p |>.comp hf).div hd
    (fun z => Complex.ofReal_ne_zero.mpr (brownianZ_pos hL _ _).ne'))
  intro ν hν z w hz hw ht
  have hnum := finiteWalkIntegrand_tendsto_brownian_of_seq hL p (hK.image hf) hν
    (fun n => ⟨z n,hz n,rfl⟩) ⟨w,hw,rfl⟩ (hf.continuousAt.tendsto.comp ht)
  have hden := finiteWalkIntegrand_tendsto_brownian_of_seq hL one (hK.image hg) hν
    (fun n => ⟨z n,hz n,rfl⟩) ⟨w,hw,rfl⟩ (hg.continuousAt.tendsto.comp ht)
  simp only [f] at hnum
  simp only [g,brownian_zero hL] at hden
  have hne : (brownianZ L w.1 w.2.1:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (brownianZ_pos hL _ _).ne'
  refine (hnum.div hden hne).congr' ?_
  filter_upwards [hden.eventually_ne hne] with n hn
  rw [Pi.div_apply,← asepFiniteNumerator_factor hL (Nat.succ_pos (ν n)),mul_div_cancel_right₀ _ hn]

theorem scaledTransferRatio_tendstoUniformlyOn_liggett {L : ℝ} {d : ℕ} (hL : 0 < L)
    (p : Partition L d) (u v : ℝ) {K : Set (Fin d → ℂ)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n lam => scaledTransferRatio p (n+1) u v 1 1 lam)
      (fun lam => brownianNumerator p u v lam / (brownianZ L u v:ℂ)) atTop K := by
  let i (lam : Fin d → ℂ) : ℝ × ℝ × (Fin d → ℂ) := (u,v,lam)
  have hi : Continuous i := by unfold i; fun_prop
  have ht := scaledStepTransform_tendstoUniformlyOn_liggett hL p (hK.image hi)
  rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
  intro ε hε
  filter_upwards [ht ε hε] with n hn z hz
  rw [← scaledStepTransform_eq_scaledTransferRatio]
  exact hn (i z) ⟨z,hz,rfl⟩

private theorem weightedStepInterp_dist_tendsto {L : ℝ} {d : ℕ} (hL : 0 < L) (p : Partition L d)
    {ν : ℕ → ℕ} (hν : Tendsto ν atTop atTop) {z : ℕ → BarnesParams d} {K : Set (BarnesParams d)}
    (hK : IsCompact K) (hz : ∀ n, z n ∈ K) :
    Tendsto (fun n => dist
      (walkWeightedTest L (z n).1 (z n).2.1 (fun τ : Configuration (ν n+1) =>
         incrementObservable p (z n).2.2 (interpolatedHeight L τ)))
      (asepFiniteNumerator p (ν n+1) (z n).1 (z n).2.1 (z n).2.2)) atTop (𝓝 0) := by
  obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
  have hr := (norm_nonneg (z 0)).trans (hR _ (hz 0))
  let C := Real.exp (R*(2*(|Real.log L|+Real.log 2)))
  let c := R*(5+2*(d:ℝ))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let m (n : ℕ) := (d:ℝ)*R*epsilonN L (ν n+1)
  let M := (Real.exp (c*Real.sqrt L) * (1+2*Real.exp (2*c^2*L)))^2
  have ht : Tendsto m atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero,m,Function.comp_apply] using
      (((epsilonN_tendsto_zero L).comp ((tendsto_add_atTop_nat 1).comp hν)).const_mul ((d:ℝ)*R))
  have hMt : Tendsto (fun n => (2*C*(m n*Real.exp (m n)))*M) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero,Function.comp_apply] using
      ((ht.mul (Real.continuous_exp.continuousAt.tendsto.comp ht)).const_mul (2*C)).mul_const M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hMt (.of_forall fun _ => dist_nonneg) ?_
  let Ksum := (fun y : BarnesParams d => y.1+y.2.1) '' K
  have hsum : IsCompact Ksum := hK.image (by fun_prop)
  filter_upwards [hν.eventually (walkMellin_eventually_uniform hL hsum zero_lt_one)] with n hn
  let N := ν n+1
  have hN : 0 < N := Nat.succ_pos _
  let q := z n
  have hq : ‖q‖ ≤ R := hR _ (hz n)
  have hθ (i : Fin d) : ‖q.2.2 i‖ ≤ R :=
    ((norm_le_pi_norm q.2.2 i).trans ((norm_snd_le q.2).trans (norm_snd_le q))).trans hq
  change dist (walkWeightedTest L q.1 q.2.1 (fun τ : Configuration N => incrementObservable p q.2.2 (interpolatedHeight L τ)))
    (asepFiniteNumerator p N q.1 q.2.1 q.2.2) ≤ _
  rw [walkWeightedTest,asepFiniteNumerator_eq_layerIntegral hL hN p,dist_eq_norm,
    ← integral_sub Integrable.of_finite Integrable.of_finite]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ x : Configuration N × Configuration N,
          (2*C*(m n*Real.exp (m n)))*Real.exp (c*layerSize (walkLayers L x))
            ∂(fairWords N).prod (fairWords N) := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro x
      let b := walkLayers L x
      let A := ∑ i, q.2.2 i*(p.increment b.1 i:ℂ)
      let S := ∑ i, q.2.2 i*((stepHeight L x.1 (p.x i.succ)-stepHeight L x.1 (p.x i.castSucc):ℝ):ℂ)
      have hm : ‖A-S‖ ≤ m n := by
        simp only [A,S,← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ _ : Fin d, R*epsilonN L N := Finset.sum_le_sum fun i _ => by
            rw [← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
            exact mul_le_mul (hθ i) (abs_sub_increment_step hL p x.1 i) (abs_nonneg _) hr
          _ = _ := by simp [nsmul_eq_mul,m,N,mul_assoc]
      have hS : ‖S‖ ≤ 2*(d:ℝ)*R*layerSize b := by
        change ‖∑ i, q.2.2 i*((stepHeight L x.1 (p.x i.succ)-stepHeight L x.1 (p.x i.castSucc):ℝ):ℂ)‖ ≤ _
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ _ : Fin d, R*(2*layerSize b) := Finset.sum_le_sum fun i _ => by
            rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
            apply mul_le_mul (hθ i) _ (abs_nonneg _) hr
            rw [← Real.norm_eq_abs]
            refine (norm_sub_le _ _).trans ((add_le_add (abs_stepHeight_le hL hN p x.1 i.succ)
              (abs_stepHeight_le hL hN p x.1 i.castSucc)).trans ?_)
            change ‖b.1‖ + ‖b.1‖ ≤ 2*(‖b.1‖+‖b.2‖)
            linarith [norm_nonneg b.2]
          _ = _ := by simp [nsmul_eq_mul]; ring
      have hu : ‖Complex.exp A-Complex.exp S‖ ≤ (m n*Real.exp (m n))*Real.exp (2*(d:ℝ)*R*layerSize b) := by
        rw [mul_assoc,← Real.exp_add]
        exact (norm_sub_exp_le _ _).trans (mul_le_mul hm (Real.exp_le_exp.mpr (add_le_add hm hS))
          (Real.exp_pos _).le ((norm_nonneg _).trans hm))
      let Q := normalizedWalkMellin L (layerEncode N x) (q.1+q.2.1)
      have hQ : ‖Q‖ ≤ 2 := by
        have hh := hn (layerEncode N x) _ ⟨q,hz n,rfl⟩
        change dist Q 1 < 1 at hh
        rw [dist_eq_norm] at hh
        have hp := norm_add_le (Q-1) (1:ℂ)
        rw [sub_add_cancel,norm_one] at hp
        linarith
      let W := walkAreaWeight L q.1 q.2.1 x
      have hW : ‖W‖ ≤ C * Real.exp (R*5*layerSize b) := by
        let y : BarnesParams 1 := (q.1,q.2.1,0)
        have hy : ‖y‖ ≤ R := by
          rw [Prod.norm_def,Prod.norm_def]
          refine max_le ((norm_fst_le q).trans hq) (max_le (((norm_fst_le q.2).trans (norm_snd_le q)).trans hq) ?_)
          change ‖(0 : Fin 1 → ℂ)‖ ≤ R
          simpa only [norm_zero] using hr
        have h := norm_walkAreaWeight_mul_stepIncrementObservable_le hL hN (oneBlock L hL) y x hy
        norm_num [C,W,y,b,layerSize,stepIncrementObservable] at h ⊢
        exact h
      change ‖Q*W*Complex.exp A-Q*W*Complex.exp S‖ ≤ _
      rw [← mul_sub,norm_mul,norm_mul]
      refine (mul_le_mul (mul_le_mul hQ hW (norm_nonneg _) (by norm_num)) hu (norm_nonneg _) (by positivity)).trans_eq ?_
      unfold c
      change _ = (2*C*(m n*Real.exp (m n)))*Real.exp (R*(5+2*(d:ℝ))*layerSize b)
      rw [show R*(5+2*(d:ℝ))*layerSize b = R*5*layerSize b+2*(d:ℝ)*R*layerSize b by ring,Real.exp_add]
      ring
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (fairLayers_exp_norm_le hL hN hc)
        (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)
          (mul_nonneg (by unfold m epsilonN; positivity) (Real.exp_pos _).le))

set_option maxHeartbeats 650000 in
theorem scaledProfileTransform_tendstoUniformlyOn_liggett {L : ℝ} {d : ℕ} (hL : 0 < L)
    (p : Partition L d) {K : Set (ℝ × ℝ × (Fin d → ℂ))} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n z => scaledProfileTransform p (n+1) z.1 z.2.1 z.2.2)
      (fun z => brownianNumerator p z.1 z.2.1 z.2.2 / (brownianZ L z.1 z.2.1:ℂ)) atTop K := by
  let f (z : ℝ × ℝ × (Fin d → ℂ)) : BarnesParams d := (z.1,z.2.1,z.2.2)
  let g (z : ℝ × ℝ × (Fin d → ℂ)) : BarnesParams 1 := (z.1,z.2.1,0)
  let one := oneBlock L hL
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hb {a : ℕ} (p' : Partition L a) : Continuous (fun z : BarnesParams a => brownianNumerator p' z.1 z.2.1 z.2.2) :=
    continuous_iff_continuousAt.mpr (fun z => (brownian_entire hL p' z (mem_univ z)).continuousAt)
  have hd : Continuous (fun z : ℝ × ℝ × (Fin d → ℂ) => (brownianZ L z.1 z.2.1:ℂ)) := by
    have h := (hb one).comp hg
    change Continuous (fun z : ℝ × ℝ × (Fin d → ℂ) => brownianNumerator one z.1 z.2.1 0) at h
    simpa only [brownian_zero hL] using h
  apply compactUniform_of_seq hK ((hb p |>.comp hf).div hd
    (fun z => Complex.ofReal_ne_zero.mpr (brownianZ_pos hL _ _).ne'))
  intro ν hν z w hz hw ht
  have hnum := finiteWalkIntegrand_tendsto_brownian_of_seq hL p (hK.image hf) hν
    (fun n => ⟨z n,hz n,rfl⟩) ⟨w,hw,rfl⟩ (hf.continuousAt.tendsto.comp ht)
  have hden := finiteWalkIntegrand_tendsto_brownian_of_seq hL one (hK.image hg) hν
    (fun n => ⟨z n,hz n,rfl⟩) ⟨w,hw,rfl⟩ (hg.continuousAt.tendsto.comp ht)
  have hh := weightedStepInterp_dist_tendsto hL p hν (hK.image hf) (fun n => ⟨z n,hz n,rfl⟩)
  have hy := hnum.congr_dist (hh.congr fun n => dist_comm _ _)
  simp only [f] at hy
  simp only [g,brownian_zero hL] at hden
  have hne : (brownianZ L w.1 w.2.1:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (brownianZ_pos hL _ _).ne'
  refine (hy.div hden hne).congr' ?_
  filter_upwards [hden.eventually_ne hne] with n hn
  rw [Pi.div_apply,← walkWeightedTest_factor hL (Nat.succ_pos (ν n)),mul_div_cancel_right₀ _ hn]
  rfl

theorem asepLimitAll_of_barnes (barnes : BarnesContourClaim) : ASEPLimitAllClaim := by
  intro L hL d p
  refine ⟨barnes.resolve hL p, fun N hN _ u v lam => asepFiniteNumerator_factor hL hN p u v lam,
    fun N hN => asepFiniteNumerator_analyticOnNhd hL hN p, ?_,
    fun K hK => scaledProfileTransform_tendstoUniformlyOn_liggett hL p hK, weakProfileLimit_liggett hL⟩
  intro K hK
  have h := asepFiniteNumerator_tendstoUniformlyOn_brownian hL p hK
  refine ⟨asepFiniteNumerator_compact_bound hL p hK, ?_, h⟩
  simp_rw [(barnes L hL d p).2.2.2.2.1]
  exact h

theorem asepLimit_liggett (finite : FiniteTransferClaim) {L : ℝ} (hL : 0 < L) (u v : ℝ) :
    WeakProfileLimit (fun N => asepProfileLaw L N u v 1 1) (profileLaw L u v) ∧
    ∀ {d : ℕ} (p : Partition L d), ScaledRationalTransfer p u v 1 1 ∧
      ∀ K : Set (Fin d → ℂ), IsCompact K →
        TendstoUniformlyOn (fun N lam => scaledTransferRatio p (N+1) u v 1 1 lam)
          (fun lam => brownianNumerator p u v lam / (brownianZ L u v:ℂ)) atTop K := by
  refine ⟨weakProfileLimit_liggett hL u v, fun p => ⟨finite.scaled p (Or.inl ⟨hL,rfl,rfl⟩),?_⟩⟩
  exact fun K hK => scaledTransferRatio_tendstoUniformlyOn_liggett hL p u v hK

theorem asepLimit_of_auxiliary (finite : FiniteTransferClaim)
    (haux : ∀ u v r s : ℝ, 0 < u+v → 0 < r → 0 < s →
      WeakProfileLimit (fun N => asepProfileLaw 1 N u v r s) (profileLaw 1 u v) ∧
      ∀ {d : ℕ} (p : Partition 1 d) (K : Set (Fin d → ℂ)), IsCompact K →
        TendstoUniformlyOn (fun N lam => scaledTransferRatio p (N+1) u v r s lam)
          (fun lam => brownianNumerator p u v lam / (brownianZ 1 u v:ℂ)) atTop K) : ASEPLimitClaim := by
  intro L u v r s regime
  rcases regime with ⟨hL,rfl,rfl⟩ | ⟨rfl,hu,hr,hs⟩
  · exact asepLimit_liggett finite hL u v
  · obtain ⟨hw,ht⟩ := haux u v r s hu hr hs
    exact ⟨hw,fun p => ⟨finite.scaled p (Or.inr ⟨rfl,hu,hr,hs⟩), ht p⟩⟩

end KPZJT
