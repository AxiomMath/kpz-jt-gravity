import KPZJT.Proofs.Translations

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace KPZJT.FK
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [FiniteDimensional ℝ E]

theorem move_zero (ℓ : E →L[ℝ] ℝ) (z : E) (f : SpectralL2 E) :
    move ℓ 0 z f = translate z f := by
  apply Lp.ext
  filter_upwards [translate_ae z f, move_ae ℓ le_rfl z f] with x hx hy
  simp [hx, hy, survival]

theorem move_deriv (ℓ : E →L[ℝ] ℝ) (a : ℝ) (z : E) (f : Test E) (t : ℝ) :
    HasDerivAt (fun s => (f.move ℓ (s*a) z).vec)
      ((-a * Real.exp (ℓ z)) • ((f.times (V ℓ) (smoothV ℓ)).move ℓ (t*a) z).vec) t := by
  let F := fun s : ℝ => f.move ℓ (s*a) z
  let G := fun s : ℝ => (F s).times (fun x => -a * V ℓ x) (by unfold V; fun_prop)
  have he : (G t).vec =
      (-a * Real.exp (ℓ z)) • ((f.times (V ℓ) (smoothV ℓ)).move ℓ (t*a) z).vec := by
    apply Lp.ext
    filter_upwards [(G t).vec_ae, Lp.coeFn_smul (-a * Real.exp (ℓ z))
      ((f.times (V ℓ) (smoothV ℓ)).move ℓ (t*a) z).vec,
      ((f.times (V ℓ) (smoothV ℓ)).move ℓ (t*a) z).vec_ae] with x hx hy hz
    rw [hx, hy, Pi.smul_apply, hz, Complex.real_smul]
    have hv : Real.exp (ℓ z) * V ℓ (x+z) = V ℓ x := by
      rw [V_add, mul_left_comm, show V ℓ z = Real.exp (-ℓ z) from rfl, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    change ((-a * V ℓ x : ℝ) : ℂ) * ((survival ℓ (t*a) x : ℂ) * f (x+z)) =
      _ * ((survival ℓ (t*a) x : ℂ) * ((V ℓ (x+z) : ℂ) * f (x+z)))
    rw [← hv]
    push_cast
    ring
  rw [← he]
  refine Test.vec_deriv (f := F) (g := G) t ?_ ?_ (K := tsupport (f.shift z).fn)
    (f.shift z).support ?_
  · intro s x
    have h := ((((hasDerivAt_id' s).mul_const a).neg.mul_const (V ℓ x)).exp).ofReal_comp
    change HasDerivAt (fun b : ℝ => (Real.exp (-(b*a)*V ℓ x) : ℂ) * f (x+z))
      (((-a * V ℓ x : ℝ) : ℂ) * ((Real.exp (-(s*a)*V ℓ x) : ℂ) * f (x+z))) s
    convert h.mul_const (f (x+z)) using 1
    simp
    ring
  · have hf := f.continuous
    change Continuous (fun p : ℝ × E => ((-a * V ℓ p.2 : ℝ) : ℂ) *
      ((survival ℓ (p.1*a) p.2 : ℂ) * f (p.2+z)))
    unfold survival V
    fun_prop
  intro s _ x hx
  have he : f (x+z) = 0 := notMem_tsupport_iff_eventuallyEq.mp hx |>.eq_of_nhds
  simp [G,F,Test.times,Test.move,Test.shift,he]

def meanKill (ℓ : E →L[ℝ] ℝ) (a : ℝ) (z : E) (f : SpectralL2 E) : SpectralL2 E :=
  ∫ s in (0 : ℝ)..1, move ℓ (max (s*a) 0) z f

theorem meanKill_continuous (ℓ : E →L[ℝ] ℝ) (f : SpectralL2 E) :
    Continuous (fun p : ℝ × E => meanKill ℓ p.1 p.2 f) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun p : ℝ × E => fun s => move ℓ (max (s*p.1) 0) p.2 f)
      ((move_continuous ℓ f).comp (f := fun p : (ℝ × E) × ℝ => (p.2*p.1.1,p.1.2))
        (by fun_prop)) continuous_const

theorem meanKill_norm (ℓ : E →L[ℝ] ℝ) (a : ℝ) (z : E) (f : SpectralL2 E) :
    ‖meanKill ℓ a z f‖ ≤ ‖f‖ := by
  unfold meanKill
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 1) (fun s _ => move_norm ℓ (max (s*a) 0) z f)

theorem meanKill_zero (ℓ : E →L[ℝ] ℝ) (f : SpectralL2 E) :
    meanKill ℓ 0 0 f = f := by
  simp [meanKill, move_zero, translate_zero]

theorem killing_increment (ℓ : E →L[ℝ] ℝ) {a : ℝ} (ha : 0 ≤ a) (z : E) (f : Test E) :
    move ℓ a z f.vec - translate z f.vec =
      (-a * Real.exp (ℓ z)) • meanKill ℓ a z (f.times (V ℓ) (smoothV ℓ)).vec := by
  let g := f.times (V ℓ) (smoothV ℓ)
  let H := fun s => (-a * Real.exp (ℓ z)) • move ℓ (max (s*a) 0) z g.vec
  have hc : Continuous H := (continuous_const (y := -a * Real.exp (ℓ z))).smul
    ((move_continuous ℓ g.vec).comp (f := fun s => (s*a,z)) (by fun_prop))
  have hd (s : ℝ) (hs : s ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun s => (f.move ℓ (s*a) z).vec) (H s) s := by
    rw [Set.uIcc_of_le zero_le_one] at hs
    have h := mul_nonneg hs.1 ha
    unfold H
    rw [max_eq_left h, move_test ℓ h]
    exact move_deriv ℓ a z f s
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  unfold H at he
  rw [intervalIntegral.integral_smul, one_mul, zero_mul, ← move_test ℓ ha,
    ← move_test ℓ le_rfl, move_zero] at he
  exact he.symm

def moveRemainder (ℓ : E →L[ℝ] ℝ) (f : Test E) (r a : ℝ) (z : E) : SpectralL2 E :=
  remainder₂ (fun s : ℝ => translate (s • z) ((f.D z).D z).vec) r -
    (a * Real.exp (ℓ (r • z))) • meanKill ℓ (r^2*a) (r • z) (f.times (V ℓ) (smoothV ℓ)).vec

theorem move_expansion (ℓ : E →L[ℝ] ℝ) (f : Test E) (r a : ℝ) (ha : 0 ≤ a) (z : E) :
    move ℓ (r^2*a) (r • z) f.vec - f.vec =
      r • (f.D z).vec + r^2 • moveRemainder ℓ f r a z := by
  have he := expand₂ (translate_deriv f z) (translate_deriv (f.D z) z)
    ((continuous_translate _).comp (continuous_id.smul continuous_const)) r
  simp only [zero_smul, translate_zero] at he
  have hk := killing_increment ℓ (mul_nonneg (sq_nonneg r) ha) (r • z) f
  unfold moveRemainder
  rw [← sub_add_sub_cancel _ (translate (r • z) f.vec) f.vec, hk, he]
  module

theorem moveRemainder_limit (ℓ : E →L[ℝ] ℝ) (f : Test E) {a : ℝ → ℝ}
    (ha : Tendsto a (𝓝 (0 : ℝ)) (𝓝 1)) (z : E) :
    Tendsto (fun r => moveRemainder ℓ f r (a r) z) (𝓝 0)
      (𝓝 ((1/2 : ℝ) • ((f.D z).D z).vec - (f.times (V ℓ) (smoothV ℓ)).vec)) := by
  have h₁ := (remainder₂_continuous (g := fun s : ℝ => translate (s • z) ((f.D z).D z).vec)
    ((continuous_translate _).comp (continuous_id.smul continuous_const))).tendsto 0
  have h₂ := ((meanKill_continuous ℓ (f.times (V ℓ) (smoothV ℓ)).vec).tendsto _).comp
    (((tendsto_id.pow 2).mul ha).prodMk_nhds (tendsto_id.smul_const z))
  have h₃ := ha.mul ((ℓ.continuous.tendsto _).comp (tendsto_id.smul_const z)).rexp
  simpa only [Function.comp_def, id_eq, remainder₂_zero, zero_smul, translate_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, meanKill_zero, map_zero,
    Real.exp_zero, one_mul, one_smul, moveRemainder] using h₁.sub (h₃.smul h₂)

end KPZJT.FK
