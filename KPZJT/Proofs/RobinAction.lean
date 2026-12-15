import KPZJT.Proofs.RobinVariation
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KPZJT.Robin

variable {L t T : ℝ} {F : Heat}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem K_mass_bd (hL : 0 < L) (a b : ℝ) (hT : 0 < T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t, 0 < t → t ≤ T → ∀ x, ∫ y, K L a b t x y ≤ C := by
  obtain ⟨C,hC,h⟩ := K_dom hL hT a b
  refine ⟨C+1,by linarith,fun t ht htT x => ?_⟩
  have hN := Regular.spatial (regular_N hL) ht x
  have hK := Regular.spatial (good_K hL a b).reg ht x
  have he (y : U) : K L a b t x y ≤ C * N L t x y :=
    (le_abs_self _).trans ((h _ ht htT x y).trans
      (mul_le_mul_of_nonneg_left (N_compare hL ht htT _ _).1 hC.le))
  apply (integral_mono (intU hK) ((intU hN).const_mul C) he).trans
  rw [integral_const_mul,N_mass hL ht]
  linarith

def act (F : Heat) (t : ℝ) (f : C(U,E)) (x : U) :=
  if 0 < t then ∫ y, F t x y • f y else f x

theorem act_pos (ht : 0 < t) (F : Heat) (f : C(U,E)) (x : U) :
    act F t f x = ∫ y, F t x y • f y := ite_eq_left ht

theorem act_int (hf : Regular F) (ht : 0 < t) (f : C(U,E)) (x : U) :
    Integrable (fun y => F t x y • f y) :=
  intU ((hf.spatial ht x).smul f.continuous)

theorem act_norm (hf : Regular F) (ht : 0 < t) (hp : ∀ x y, 0 ≤ F t x y)
    (f : C(U,E)) (x : U) : ‖act F t f x‖ ≤ (∫ y, F t x y) * ‖f‖ := by
  rw [act_pos ht,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((intU (hf.spatial ht x)).mul_const _)
  filter_upwards with y
  rw [norm_smul,Real.norm_of_nonneg (hp x y)]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (hp x y)

theorem act_bd (hL : 0 < L) (a b : ℝ) (hT : 0 < T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t, t ≤ T → ∀ (f : C(U,E)) (x : U), ‖act (K L a b) t f x‖ ≤ C * ‖f‖ := by
  obtain ⟨C,hC,h⟩ := K_mass_bd hL a b hT
  refine ⟨C,hC,fun t htT f x => ?_⟩
  by_cases ht : 0 < t
  · exact (act_norm (good_K hL a b).reg ht (fun x y => (K_pos hL a b ht x y).le) f x).trans
      (mul_le_mul_of_nonneg_right (h _ ht htT _) (norm_nonneg _))
  rw [act,ite_eq_right ht]
  exact (f.norm_coe_le_norm _).trans (le_mul_of_one_le_left (norm_nonneg _) hC)

theorem act_sub (hf : Regular F) (t : ℝ) (f g : C(U,E)) (x : U) :
    act F t (f-g) x = act F t f x - act F t g x := by
  unfold act
  split
  · simp only [ContinuousMap.sub_apply,smul_sub]
    exact integral_sub (act_int hf ‹_› _ _) (act_int hf ‹_› _ _)
  rfl

theorem act_cont_pos (hf : Regular F) (ht : 0 < t) (f : C(U,E)) (x : U) :
    ContinuousAt (fun p : ℝ × U => act F p.1 f p.2) (t,x) := by
  let D (p : ℝ × U) (y : U) := F (max p.1 (t/2)) p.2 y • f y
  have hc : Continuous (Function.uncurry D) := by
    rw [continuous_iff_continuousAt]
    intro p
    exact (hf.comp (by fun_prop : ContinuousAt (fun p : (ℝ × U) × U => max p.1.1 (t/2)) p)
      continuous_fst.snd.continuousAt continuousAt_snd ((half_pos ht).trans_le (le_max_right _ _))).smul
      (f.continuous.comp continuous_snd).continuousAt
  have hh : Continuous (fun p => ∫ y, D p y) := by
    simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous hc
      isCompact_univ (μ := volume)
  apply (hh.continuousAt (x := (t,x))).congr
  filter_upwards [(continuous_fst.tendsto (t,x)).eventually
    (lt_mem_nhds (show t/2 < (t,x).1 by dsimp;linarith))] with p hp
  have h : t/2 < p.1 := hp
  simp only [D,max_eq_left h.le,act_pos ((half_pos ht).trans h)]

theorem act_near_scalar (hL : 0 < L) (a b : ℝ) (f : Profile) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x : U, ‖act (K L a b) t f x - f x‖ < ε := by
  obtain ⟨D,hD,h⟩ := K_diff hL zero_lt_one a b
  have hl : Tendsto (fun t => D * Real.sqrt t * ‖f‖) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t => D * Real.sqrt t * ‖f‖) := by fun_prop
    simpa only [Real.sqrt_zero,mul_zero,zero_mul] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [near_identity hL f (half_pos hε), hl.eventually_lt_const (half_pos hε),
    self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with t hn hd ht ht1
  change 0 < t at ht
  change t < 1 at ht1
  intro x
  let g := ∫ y, N L t x y * f y
  have hdiff : ‖act (K L a b) t f x - g‖ ≤ D * Real.sqrt t * ‖f‖ := by
    rw [act_pos ht,show g = ∫ y, N L t x y • f y from rfl,
      ← integral_sub (act_int (good_K hL a b).reg ht _ _) (act_int (regular_N hL) ht _ _)]
    have hN := intU (Regular.spatial (regular_N hL) ht x)
    refine le_trans (norm_integral_le_of_norm_le ((hN.const_mul (D*Real.sqrt t)).mul_const ‖f‖) ?_) ?_
    · filter_upwards with y
      rw [← sub_smul,norm_smul]
      exact mul_le_mul ((h _ ht ht1.le x y).trans (mul_le_mul_of_nonneg_left
        (N_compare hL ht ht1.le _ _).1 (by positivity))) (f.norm_coe_le_norm _)
          (norm_nonneg _) (mul_nonneg (by positivity) (N_pos hL ht _ _).le)
    rw [integral_mul_const,integral_const_mul,N_mass hL ht,mul_one]
  have h' : ‖g-f x‖ < ε/2 := hn x
  exact lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ g _) (by linarith)


theorem act_near (hL : 0 < L) (a b : ℝ) (f : Profile) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x : U, ‖act (K L a b) t f x - f x‖ < ε := by
  have hn := act_near_scalar hL a b f hε
  rw [eventually_nhdsWithin_iff] at hn
  filter_upwards [hn] with t ht
  by_cases hp : 0 < t
  · exact ht hp
  simpa [act,hp]

theorem act_cont_zero (hL : 0 < L) (a b : ℝ) (f : C(U,E)) (x : U) :
    ContinuousAt (fun p : ℝ × U => act (K L a b) p.1 f p.2) (0,x) := by
  let g : Profile := ⟨fun y => ‖f y - f x‖,by fun_prop⟩
  have h0 : g x = 0 := by simp [g]
  have h1 (t : ℝ) (y : U) :
      ‖act (K L a b) t f y - act (K L a b) t (1 : Profile) y • f x‖ ≤
        act (K L a b) t g y := by
    by_cases ht : 0 < t
    · simp only [act_pos ht,ContinuousMap.one_apply,smul_eq_mul,mul_one]
      rw [← integral_smul_const,← integral_sub (act_int (good_K hL a b).reg ht f y)
        ((intU (Regular.spatial (good_K hL a b).reg ht y)).smul_const _)]
      apply (norm_integral_le_integral_norm _).trans_eq
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [← smul_sub,norm_smul,Real.norm_of_nonneg (K_pos hL a b ht y z).le]
      rfl
    simp [act,ht,g]
  have h2 (u : Profile) :
      Tendsto (fun p : ℝ × U => act (K L a b) p.1 u p.2) (𝓝 (0,x)) (𝓝 (u x)) := by
    have hh : Tendsto (fun p : ℝ × U => act (K L a b) p.1 u p.2 - u p.2)
        (𝓝 (0,x)) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(continuous_fst.tendsto (0,x)).eventually (act_near hL a b u hε)] with p hp
      simpa only [dist_zero_right] using hp p.2
    simpa only [Function.comp_apply,sub_add_cancel,zero_add] using hh.add
      ((u.continuous.comp continuous_snd).tendsto (0,x))
  have h3 := h2 g
  rw [h0] at h3
  have h4 := (h2 1).smul (tendsto_const_nhds (x := f x))
  have h5 : Tendsto (fun p : ℝ × U => act (K L a b) p.1 f p.2 -
      act (K L a b) p.1 (1 : Profile) p.2 • f x) (𝓝 (0,x)) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (f := fun p : ℝ × U => ‖act (K L a b) p.1 f p.2 -
      act (K L a b) p.1 (1 : Profile) p.2 • f x‖) (fun _ => norm_nonneg _)
      (fun p => h1 _ _) h3)
  change Tendsto _ _ (𝓝 (act (K L a b) 0 f x))
  rw [show act (K L a b) 0 f x = f x by simp [act]]
  simpa only [ContinuousMap.one_apply,one_smul,sub_add_cancel,zero_add] using h5.add h4

theorem act_cont (hL : 0 < L) (a b : ℝ) (f : C(U,E)) :
    Continuous (fun p : ℝ × U => act (K L a b) p.1 f p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t,x⟩
  rcases lt_trichotomy t 0 with ht|rfl|ht
  · apply (f.continuous.comp continuous_snd).continuousAt.congr
    filter_upwards [(continuous_fst.tendsto (t,x)).eventually (gt_mem_nhds ht)] with p hp
    exact (ite_eq_right (not_lt.mpr (show p.1 < 0 from hp).le)).symm
  · exact act_cont_zero hL a b f x
  exact act_cont_pos (good_K hL a b).reg ht f x

end KPZJT.Robin
