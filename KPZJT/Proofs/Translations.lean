import KPZJT.Proofs.Killing

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace KPZJT.FK
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [FiniteDimensional ℝ E]

theorem move_continuous (ℓ : E →L[ℝ] ℝ) (f : SpectralL2 E) :
    Continuous (fun p : ℝ × E => move ℓ (max p.1 0) p.2 f) := by
  have hc (g : Test E) : Continuous (fun p : ℝ × E => move ℓ (max p.1 0) p.2 g.vec) := by
    simp_rw [move_test ℓ (le_max_right _ _)]
    refine Test.compact_continuous (f := fun p : ℝ × E => g.move ℓ (max p.1 0) p.2) ?_ ?_
    · simp only [Test.move_apply, survival, V]
      have h := g.continuous
      fun_prop
    intro a
    obtain ⟨K,hK,h⟩ := g.support_family continuous_snd (isCompact_closedBall a 1)
    exact ⟨K,hK,fun b hb x hx => by rw [Test.move_apply, h _ hb _ hx, mul_zero]⟩
  have hb (p : ℝ × E) (g h : SpectralL2 E) :
      dist (move ℓ (max p.1 0) p.2 g) (move ℓ (max p.1 0) p.2 h) ≤ dist g h := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact move_norm _ _ _ _
  rw [continuous_iff_continuousAt]
  intro p
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  obtain ⟨_,⟨g,rfl⟩,hg⟩ := Metric.mem_closure_iff.mp (Test.vec_dense f) (ε/3) (by positivity)
  filter_upwards [(Metric.continuousAt_iff'.mp (hc g).continuousAt (ε/3) (by positivity))] with q hq
  apply (dist_triangle4 _ (move ℓ (max q.1 0) q.2 g.vec) (move ℓ (max p.1 0) p.2 g.vec) _).trans_lt
  have h1 := (hb q f g.vec).trans_lt hg
  have h2 := (hb p g.vec f).trans_lt ((dist_comm _ _).trans_lt hg)
  linarith

theorem continuous_move_of_nonneg {X : Type*} [TopologicalSpace X] {a : X → ℝ} {z : X → E}
    (ℓ : E →L[ℝ] ℝ) (f : SpectralL2 E) (ha : Continuous a) (hz : Continuous z)
    (hn : ∀ x, 0 ≤ a x) : Continuous (fun x => move ℓ (a x) (z x) f) := by
  simpa only [Function.comp_def, max_eq_left (hn _)] using
    (move_continuous ℓ f).comp (ha.prodMk hz)

omit [FiniteDimensional ℝ E] in
theorem translate_test (f : Test E) (z : E) : translate z f.vec = (f.shift z).vec := by
  apply Lp.ext
  filter_upwards [translate_ae z f.vec, (f.shift z).vec_ae,
    (measurePreserving_add_right volume z).quasiMeasurePreserving.ae
      (show ∀ᵐ y, f.vec y = f y from f.vec_ae)] with x hx hy hz
  rw [hx, hy, hz]; rfl

theorem translate_deriv (f : Test E) (z : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => translate (s • z) f.vec) (translate (t • z) (f.D z).vec) t := by
  simp_rw [translate_test]
  obtain ⟨K,hK,h⟩ := (f.D z).support_family (continuous_id.smul (continuous_const (y := z)))
    (isCompact_closedBall t 1)
  refine Test.vec_deriv (f := fun s : ℝ => f.shift (s • z)) (g := fun s => (f.D z).shift (s • z))
    t ?_ ?_ hK h
  · intro s x
    have hg : HasDerivAt (fun a : ℝ => x + a • z) z s := by
      simpa using ((hasDerivAt_id' s).smul_const z).const_add x
    exact (f.differentiable _).hasFDerivAt.comp_hasDerivAt _ hg
  · exact (f.D z).continuous.comp (continuous_snd.add (continuous_fst.smul continuous_const))

theorem continuous_translate (f : SpectralL2 E) :
    Continuous (fun z : E => translate z f) := by
  have he (z : E) : translate z f = move (0 : E →L[ℝ] ℝ) 0 z f := by
    apply Lp.ext
    filter_upwards [translate_ae z f, move_ae (0 : E →L[ℝ] ℝ) le_rfl z f] with x hx hy
    simp [hx, hy, survival]
  simp_rw [he]
  exact continuous_move_of_nonneg _ _ continuous_const continuous_id fun _ => le_rfl

omit [FiniteDimensional ℝ E] in
theorem translate_zero (f : SpectralL2 E) : translate 0 f = f := by
  apply Lp.ext
  simpa using translate_ae 0 f

section Taylor
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

def remainder₂ (g : ℝ → H) (r : ℝ) : H :=
  ∫ s in (0 : ℝ)..1, (1-s) • g (r*s)

theorem remainder₂_continuous {g : ℝ → H} (hg : Continuous g) :
    Continuous (remainder₂ g) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun r s => (1-s) • g (r*s)) (by unfold Function.uncurry; fun_prop) continuous_const

theorem remainder₂_zero (g : ℝ → H) : remainder₂ g 0 = (1/2 : ℝ) • g 0 := by
  simp only [remainder₂, zero_mul, intervalIntegral.integral_smul_const]
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    ((show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable _ _), integral_id, intervalIntegral.integral_const]
  norm_num

theorem remainder₂_norm {g : ℝ → H} {C : ℝ} (hg : ∀ r, ‖g r‖ ≤ C) (r : ℝ) :
    ‖remainder₂ g r‖ ≤ C := by
  unfold remainder₂
  suffices h : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ‖(1-s) • g (r*s)‖ ≤ C by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const h
  intro s hs
  rw [Set.uIoc_of_le zero_le_one] at hs
  rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hs.1.le)).trans (hg _)

theorem expand₂ {f g k : ℝ → H} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (k t) t) (hk : Continuous k) (r : ℝ) :
    f r - f 0 = r • g 0 + r^2 • remainder₂ k r := by
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hd (s : ℝ) : HasDerivAt (fun t => f (r*t) + (r*(1-t)) • g (r*t))
      (r^2 • (1-s) • k (r*s)) s := by
    have h := (hasDerivAt_id' s).const_mul r
    have h' := ((hasDerivAt_id' s).const_sub (1 : ℝ)).const_mul r
    convert ((hf _).scomp s h).add (h'.smul ((hg _).scomp s h)) using 1
    all_goals first | rfl | (simp only [Function.comp_apply, mul_one, mul_neg]; module)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (fun s _ => hd s) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_smul] at he
  simp only [mul_one, mul_zero, sub_self, sub_zero, zero_smul, add_zero] at he
  unfold remainder₂
  rw [he]
  abel
end Taylor
end KPZJT.FK
