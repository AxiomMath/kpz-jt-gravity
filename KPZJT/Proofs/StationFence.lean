import KPZJT.Proofs.RobinFlow
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


abbrev Trace := C(U,Profile)

variable {R S T : ℝ} {f g : Profile} {F G : Trace}

structure Fence (R : ℝ) (f : Profile) : Prop where
  norm : ‖f‖ ≤ R
  lower : ∀ x, R⁻¹ ≤ f x

theorem Fence.strict (hf : Fence R f) (hr : 0 < R) : Strict f :=
  fun x => (inv_pos.mpr hr).trans_le (hf.lower x)

def Compare (R : ℝ) (f g : Profile) := ∀ x, f x ≤ R*g x ∧ g x ≤ R*f x

theorem compare_exists (hf : Strict f) (hg : Strict g) :
    ∃ R : ℝ, 1 ≤ R ∧ Compare R f g := by
  obtain ⟨c,hc,h⟩ := hf.lower
  obtain ⟨d,hd,k⟩ := hg.lower
  refine ⟨max 1 (max (‖g‖/c) (‖f‖/d)),le_max_left ..,fun x => ⟨?_,?_⟩⟩
  · refine ((le_abs_self _).trans (f.norm_coe_le_norm x)).trans ?_
    have h' : ‖f‖/d ≤ max 1 (max (‖g‖/c) (‖f‖/d)) := (le_max_right ..).trans (le_max_right ..)
    exact ((div_le_iff₀ hd).mp h').trans (mul_le_mul_of_nonneg_left (k x) (by positivity))
  refine ((le_abs_self _).trans (g.norm_coe_le_norm x)).trans ?_
  have h' : ‖g‖/c ≤ max 1 (max (‖g‖/c) (‖f‖/d)) := (le_max_left ..).trans (le_max_right ..)
  exact ((div_le_iff₀ hc).mp h').trans (mul_le_mul_of_nonneg_left (h x) (by positivity))

theorem Fence.compare (hf : Fence R f) (hg : Fence R g) (hr : 0 < R) : Compare (R^2) f g := by
  have h {f g : Profile} (hf : Fence R f) (hg : Fence R g) (x : U) : f x ≤ R^2*g x := by
    refine ((le_abs_self _).trans ((f.norm_coe_le_norm x).trans hf.norm)).trans ?_
    exact le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left (hg.lower x) (sq_nonneg R))
  exact fun x => ⟨h hf hg x,h hg hf x⟩

theorem Compare.process {L : ℝ} (h : Compare R f g) (hr : 1 ≤ R) (hL : 0 < L)
    (a b : ℝ) (hT : 0 < T) : ∀ᵐ ω ∂noiseLaw T, ∀ s,
      Compare R (Robin.process hL a b hT f ω s) (Robin.process hL a b hT g ω s) := by
  have hp : 0 < R := by linarith
  have h1 := process_le hL a b hT R⁻¹ (g := f) (f := g) (fun x => (inv_mul_le_iff₀ hp).mpr (h x).1)
  have h2 := process_le hL a b hT R⁻¹ (g := g) (f := f) (fun x => (inv_mul_le_iff₀ hp).mpr (h x).2)
  filter_upwards [h1,h2] with ω hω hω'
  exact fun s x => ⟨(inv_mul_le_iff₀ hp).mp (hω s x),(inv_mul_le_iff₀ hp).mp (hω' s x)⟩

def bottomVal (F : Trace) := sInf (F.uncurry '' univ)

theorem bottom_cont : Continuous bottomVal :=
  isCompact_univ.continuous_sInf (f := fun F : Trace => ⇑F.uncurry)
    ((ContinuousMap.continuous_uncurry.comp continuous_fst).eval continuous_snd)

theorem bottom_le (F : Trace) (r x : U) : bottomVal F ≤ F r x :=
  csInf_le (isCompact_univ.image F.uncurry.continuous).bddBelow ⟨(r,x),trivial,rfl⟩

theorem le_bottom {c : ℝ} (h : ∀ r x, c ≤ F r x) : c ≤ bottomVal F :=
  le_csInf (univ_nonempty.image _) (by rintro _ ⟨⟨r,x⟩,_,rfl⟩; exact h r x)

theorem Alive.bottom (h : Alive F) : 0 < bottomVal F := by
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty F.uncurry.continuous.continuousOn
  exact (h p.1 p.2).trans_le (le_bottom fun r x => hp (show (r,x) ∈ univ from trivial))

def guardVal (R : ℝ) (F : Trace) :=
  max 0 (min 1 (min (R*bottomVal F-1) (R-‖F‖)))

theorem guard_cont (R : ℝ) : Continuous (guardVal R) := by
  have hc : Continuous (fun F : C(U,Profile) => ‖F‖) := continuous_norm (E := Trace)
  exact continuous_const.max (continuous_const.min
    (((continuous_const.mul bottom_cont).sub continuous_const).min
      ((continuous_const (y := R)).sub hc)))

theorem guard_mem (R : ℝ) (F : Trace) : guardVal R F ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩

theorem guard_fence (hr : 0 < R) (h : guardVal R F ≠ 0) (s : U) : Fence R (F s) := by
  have hp := lt_of_le_of_ne (guard_mem R F).1 h.symm
  simp only [guardVal,lt_max_iff,lt_self_iff_false,false_or,lt_min_iff,sub_pos] at hp
  exact ⟨(F.norm_coe_le_norm s).trans hp.2.2.le,
    fun x => ((inv_le_iff_one_le_mul₀ hr).mpr (by rw [mul_comm];exact hp.2.1.le)).trans (bottom_le F s x)⟩

theorem Alive.guard (h : Alive F) : ∀ᶠ R in atTop, guardVal R F = 1 := by
  filter_upwards [eventually_ge_atTop (2/bottomVal F),eventually_ge_atTop (1+‖F‖)] with R h1 h2
  have h3 := (div_le_iff₀ h.bottom).mp h1
  rw [guardVal,min_eq_left (le_min (by linarith) (by linarith)),max_eq_right zero_le_one]

theorem guard_decrease (hr : 0 ≤ R) (h : ∀ r, ∃ s, F r = G s) :
    guardVal R G ≤ guardVal R F := by
  have hm : bottomVal G ≤ bottomVal F := by
    apply le_bottom
    intro r x
    obtain ⟨s,h⟩ := h r
    rw [h]
    exact bottom_le ..
  have hn : ‖F‖ ≤ ‖G‖ := by
    apply (F.norm_le (norm_nonneg G)).mpr
    intro r
    obtain ⟨s,h⟩ := h r
    rw [h]
    exact G.norm_coe_le_norm _
  unfold guardVal
  gcongr

end KPZJT.Robin
