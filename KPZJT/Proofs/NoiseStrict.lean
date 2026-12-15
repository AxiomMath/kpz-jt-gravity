import KPZJT.Proofs.NoiseDrop
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


variable {L T R : ℝ} {f : Profile}

theorem caloric_min (hL : 0 < L) (a b : ℝ) (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc 0 R, ∀ x, c ≤ caloric hL a b t x := by
  have hc : Continuous (fun p : ℝ × U => caloric hL a b p.1 p.2) :=
    ((caloric_cont hL a b).comp continuous_fst).eval continuous_snd
  obtain ⟨p,_,hp⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMinOn
    ((nonempty_Icc.mpr hR.le).prod univ_nonempty) hc.continuousOn
  exact ⟨_,evolve_one hL a b p.1 p.2,fun t ht x => hp (show (t,x) ∈ Icc 0 R ×ˢ univ from ⟨ht,trivial⟩)⟩

theorem drop_bound (hL : 0 < L) (a b : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, ∀ T (hT : 0 < T), T ≤ R → dropProb hL a b hT ≤ C*T^2 := by
  obtain ⟨c,hc,h⟩ := caloric_min hL a b hR
  obtain ⟨D,hD,hd⟩ := sheet_bound hL a b hR
  refine ⟨D*‖(1:Profile)‖^32 / c^32,fun T hT hr => ?_⟩
  let F (ω : Ω) := ‖sheet hL a b hT 1 ω - heatPath hL a b T 1‖^32
  have he : failure hL a b hT ⊆ {ω | c^32 ≤ F ω} := by
    intro ω hω
    have hm : c ≤ ‖sheet hL a b hT 1 ω - heatPath hL a b T 1‖ := by
      by_contra! hh
      apply hω
      intro r x
      have hl := h (T*r)
        ⟨mul_nonneg hT.le r.2.1,(mul_le_of_le_one_right hT.le r.2.2).trans hr⟩ x
      have hu := ((sheet hL a b hT 1 ω - heatPath hL a b T 1).norm_coe_le_norm (r,x)).trans_lt hh
      change ‖process hL a b hT 1 ω r x - caloric hL a b (T*r) x‖ < c at hu
      rw [Real.norm_eq_abs,abs_lt] at hu
      linarith
    exact pow_le_pow_left₀ hc.le hm 32
  obtain ⟨hi,hb⟩ := hd T hT hr 1
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono he) (by positivity : 0 ≤ c^32)).trans ?_
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => by positivity) hi (c^32)).trans hb

theorem drop_zero (hL : 0 < L) (a b : ℝ) (hT : 0 < T) : dropProb hL a b hT = 0 := by
  obtain ⟨C,hc⟩ := drop_bound hL a b hT
  have h (n : ℕ) : ∀ t (ht : 0 < t), t ≤ T → dropProb hL a b ht ≤ C*t^2 / 2^n := by
    induction n with
    | zero => simpa using hc
    | succ n ih =>
      intro t ht h
      have he := drop_add hL a b (half_pos ht) (half_pos ht)
      have hd := ih _ (half_pos ht) ((half_le_self ht.le).trans h)
      simp only [add_halves] at he
      refine he.trans ((add_le_add hd hd).trans_eq ?_)
      rw [pow_succ]
      ring
  apply le_antisymm _ measureReal_nonneg
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).const_div_atTop (C*T^2))
    (Eventually.of_forall fun n => h n T hT le_rfl)

theorem process_pos (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (hf : Strict f) :
    ∀ᵐ ω ∂noiseLaw T, Alive (process hL a b hT f ω) := by
  have hi : ∀ᵐ ω ∂noiseLaw T, Alive (process hL a b hT 1 ω) :=
    (measureReal_eq_zero_iff (μ := noiseLaw T) (s := failure hL a b hT)).mp
      (drop_zero hL a b hT)
  exact hi.mp (strict_compare hL a b hT hf)

theorem process_mild (hL : 0 < L) (u v : ℝ) (hT : 0 < T) (f : AnchoredProfile) :
    IsRobinMild L u v T f (process hL (robinSlopes u v).1 (-(robinSlopes u v).2) hT (expInitial f)) :=
  (mild_iff hL u v hT f _).mpr ⟨process_equation ..,process_pos hL _ _ hT (fun x => Real.exp_pos _)⟩

theorem mild_unique (hL : 0 < L) (u v : ℝ) (hT : 0 < T) (f : AnchoredProfile)
    {Z V : SHEField} (hz : IsRobinMild L u v T f Z) (hv : IsRobinMild L u v T f V) :
    Z =ᵐ[noiseLaw T] V := by
  obtain ⟨h,hp⟩ := (mild_iff hL u v hT f _).mp hz
  obtain ⟨h',hp'⟩ := (mild_iff hL u v hT f _).mp hv
  exact (stable_positive hL hT h hp).unique (stable_positive hL hT h' hp') hL hT

end KPZJT.Robin
