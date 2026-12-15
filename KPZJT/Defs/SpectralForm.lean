module

public import KPZJT.Defs.SpectralL2
public import PaperLib.Analysis.MagneticSchrodinger.FormOperator
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Function.L2Space

/-! Closed Schrödinger forms with a nonnegative multiplication potential. -/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal ContDiff InnerProductSpace ComplexConjugate Topology NNReal LinearPMap

namespace KPZJT
set_option maxHeartbeats 300000

section GraphOperator

variable {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- eq:continuum-form, L3962–3967. Kato operator on a Hilbert graph submodule. -/
def graphFormOperator (V : Submodule ℂ G) (i : V →L[ℂ] H)
    (q : V →L⋆[ℂ] V →L[ℂ] ℂ) (hi : Function.Injective i) (hd : DenseRange i) :
    H →ₗ.[ℂ] H :=
  MagneticSchrodinger.formOperator (V := V) (H := H) i q hi hd

private theorem graphFormOperator_selfAdjoint [CompleteSpace H] (V : Submodule ℂ G)
    [CompleteSpace V] (i : V →L[ℂ] H) (q : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (hi : Function.Injective i) (hd : DenseRange i)
    (hs : ∀ v w, conj (q v w) = q w v) (hn : ∀ v, 0 ≤ (q v v).re)
    (hc : ∃ a > 0, ∀ v, a * ‖v‖^2 ≤ (q v v).re + ‖i v‖^2) :
    IsSelfAdjoint (graphFormOperator V i q hi hd) :=
  MagneticSchrodinger.isSelfAdjoint_formOperator (V := V) (H := H) (ι := i) (q := q) hi hd hs hn hc

/-- eq:intro-H, L527–535. The form semigroup on a Hilbert graph submodule. -/
def graphFormSemigroup [CompleteSpace H] (V : Submodule ℂ G) [CompleteSpace V]
    (i : V →L[ℂ] H) (q : V →L⋆[ℂ] V →L[ℂ] ℂ) (hi : Function.Injective i) (hd : DenseRange i)
    (hs : ∀ v w, conj (q v w) = q w v) (hn : ∀ v, 0 ≤ (q v v).re)
    (hc : ∃ a > 0, ∀ v, a * ‖v‖^2 ≤ (q v v).re + ‖i v‖^2) (t : ℝ≥0) :
    H →L[ℂ] H :=
  MagneticSchrodinger.formSemigroup (V := V) (H := H) i q hi hd hs hn hc t

/-- eq:bulk-resolvent, L3998–4005. The form resolvent on a Hilbert graph submodule. -/
def graphFormResolvent (V : Submodule ℂ G) [CompleteSpace V]
    (i : V →L[ℂ] H) (q : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (hs : ∀ v w, conj (q v w) = q w v) (hn : ∀ v, 0 ≤ (q v v).re)
    (hc : ∃ a > 0, ∀ v, a * ‖v‖^2 ≤ (q v v).re + ‖i v‖^2) (a : ℝ) (ha : 0 < a) :
    H →L[ℂ] H :=
  MagneticSchrodinger.formResolvent (V := V) (H := H) i q hs hn hc a ha

end GraphOperator

section Form

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] {n : ℕ}

variable [(volume : Measure E).IsAddHaarMeasure]

/-- `eq:continuum-form`, L3962–3967. The first slot is the function, the other slots are
its weak first derivatives and its product with the square root of the potential. -/
abbrev FormGraphSpace (E : Type*) [MeasureSpace E] (n : ℕ) :=
  WithLp 2 (SpectralL2 E × PiLp 2 (fun _ : Fin (n + 1) => SpectralL2 E))

/-- `eq:continuum-form`, L3962–3967. A continuous compactly supported function in `L²`. -/
def compactL2 (f : E → ℂ) (hc : Continuous f) (hs : HasCompactSupport f) : SpectralL2 E :=
  (hc.memLp_of_hasCompactSupport hs).toLp f

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem compactL2_ae (f : E → ℂ) (hc : Continuous f) (hs : HasCompactSupport f) :
    compactL2 f hc hs =ᵐ[volume] f := (hc.memLp_of_hasCompactSupport hs).coeFn_toLp

/-- `eq:continuum-form`, L3962–3967. Coordinate differential of a smooth test function. -/
def partialL2 (f : E → ℂ) (hc : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (v : E) : SpectralL2 E :=
  compactL2 (fun x => fderiv ℝ f x v) (hc.continuous_fderiv (by simp) |>.clm_apply continuous_const)
    (by
      change HasCompactSupport ((fun F : E →L[ℝ] ℂ => F v) ∘ fderiv ℝ f)
      exact (hs.fderiv ℝ).comp_left rfl)

/-- `eq:continuum-form`, L3962–3967. Multiplication of a test function by the real weight. -/
def weightedL2 (weight : E → ℝ) (hw : Continuous weight) (f : E → ℂ) (hc : Continuous f)
    (hs : HasCompactSupport f) : SpectralL2 E :=
  compactL2 (fun x => (weight x : ℂ) * f x) (Complex.continuous_ofReal.comp hw |>.mul hc)
    hs.mul_left

/-- `eq:continuum-form`, L3962–3967. The distributional graph on compactly supported smooth
complex tests. Testing the multiplication in this manner means that its distribution is
represented by an `L²` function. -/
def schrodingerFormDomain (dirs : Fin n → E) (weight : E → ℝ) (hw : Continuous weight) :
    Submodule ℂ (FormGraphSpace E n) where
  carrier := {x | ∀ (f : E → ℂ) (hc : ContDiff ℝ ∞ f) (hs : HasCompactSupport f),
    (∀ i : Fin n, ⟪compactL2 f hc.continuous hs, x.snd i.castSucc⟫_ℂ =
      -⟪partialL2 f hc hs (dirs i), x.fst⟫_ℂ) ∧
    ⟪compactL2 f hc.continuous hs, x.snd (Fin.last n)⟫_ℂ =
      ⟪weightedL2 weight hw f hc.continuous hs, x.fst⟫_ℂ}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy f hc hs
    rcases hx f hc hs with ⟨hx, hxw⟩
    rcases hy f hc hs with ⟨hy, hyw⟩
    exact ⟨fun i => by
      simp only [WithLp.add_snd, PiLp.add_apply, inner_add_right, hx i, hy i, WithLp.add_fst]
      ring, by simp [inner_add_right, hxw, hyw]⟩
  smul_mem' := by
    intro c x hx f hc hs
    rcases hx f hc hs with ⟨hx, hxw⟩
    exact ⟨fun i => by simp [inner_smul_right, hx i], by simp [inner_smul_right, hxw]⟩

omit [FiniteDimensional ℝ E] in
private theorem schrodingerDomain_closed (dirs : Fin n → E) (weight : E → ℝ) (hw : Continuous weight) :
    IsClosed (schrodingerFormDomain dirs weight hw : Set (FormGraphSpace E n)) := by
  change IsClosed {x : FormGraphSpace E n | ∀ (f : E → ℂ) (hc : ContDiff ℝ ∞ f) (hs : HasCompactSupport f), _}
  simp only [Set.ofPred_forall, Set.ofPred_and]
  refine isClosed_iInter fun f => isClosed_iInter fun hc => isClosed_iInter fun hs =>
    (isClosed_iInter fun i => isClosed_eq ?_ ?_).inter (isClosed_eq ?_ ?_)
  · exact continuous_const.inner ((PiLp.proj (𝕜 := ℂ) 2 (fun _ => SpectralL2 E) i.castSucc).continuous.comp
      (WithLp.sndL 2 ℂ _ _).continuous)
  · exact (continuous_const.inner (WithLp.fstL 2 ℂ _ _).continuous).neg
  · exact continuous_const.inner ((PiLp.proj (𝕜 := ℂ) 2 (fun _ => SpectralL2 E) (Fin.last n)).continuous.comp
      (WithLp.sndL 2 ℂ _ _).continuous)
  · exact continuous_const.inner (WithLp.fstL 2 ℂ _ _).continuous

/-- `eq:continuum-form`, L3962–3967. The graph is complete in the form norm. -/
instance instCompleteSchrodingerFormDomain (dirs : Fin n → E) (weight : E → ℝ) (hw : Continuous weight) :
    CompleteSpace (schrodingerFormDomain dirs weight hw) :=
  (schrodingerDomain_closed dirs weight hw).completeSpace_coe

/-- `eq:continuum-form`, L3962–3967. The inclusion of the form domain into `L²`. -/
def schrodingerEmbedding (dirs : Fin n → E) (weight : E → ℝ) (hw : Continuous weight) :
    schrodingerFormDomain dirs weight hw →L[ℂ] SpectralL2 E :=
  (WithLp.fstL 2 ℂ _ _).comp (schrodingerFormDomain dirs weight hw).subtypeL

private theorem smooth_compact_dense : Dense {x : SpectralL2 E |
    ∃ (f : E → ℂ) (hc : ContDiff ℝ ∞ f) (hs : HasCompactSupport f), x = compactL2 f hc.continuous hs} := by
  apply (Lp.dense_hasCompactSupport_contDiff (μ := (volume : Measure E)) (F := ℂ) (by simp : (2 : ℝ≥0∞) ≠ ⊤)).mono
  rintro x ⟨f, hxf, hs, hc⟩
  exact ⟨f, hc, hs, Lp.ext (hxf.trans (compactL2_ae f hc.continuous hs).symm)⟩

private theorem inner_smooth_eq_zero {g : SpectralL2 E}
    (h : ∀ (f : E → ℂ) (hc : ContDiff ℝ ∞ f) (hs : HasCompactSupport f),
      ⟪compactL2 f hc.continuous hs, g⟫_ℂ = 0) : g = 0 :=
  inner_self_eq_zero.mp <| closure_minimal
    (by rintro _ ⟨f, hc, hs, rfl⟩; exact h f hc hs)
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const) (smooth_compact_dense g)

/-- `eq:continuum-form`, L3962–3967. The weak graph determines each derivative and the potential component uniquely. -/
theorem schrodingerEmbedding_injective (dirs : Fin n → E) (weight : E → ℝ)
    (hw : Continuous weight) : Function.Injective (schrodingerEmbedding dirs weight hw) := by
  change Function.Injective (schrodingerEmbedding dirs weight hw).toLinearMap
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  change x.val.fst = 0 at hx
  have hmem := x.property
  change (∀ (f : E → ℂ) (hc : ContDiff ℝ ∞ f) (hs : HasCompactSupport f), _) at hmem
  apply Subtype.ext
  apply WithLp.ofLp_injective
  apply Prod.ext
  · exact hx
  · apply PiLp.ext
    intro i
    change x.val.snd i = 0
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact inner_smooth_eq_zero (fun f hc hs => by rw [(hmem f hc hs).2, hx, inner_zero_right])
    · exact inner_smooth_eq_zero (fun f hc hs => by rw [(hmem f hc hs).1 j, hx, inner_zero_right, neg_zero])

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem compact_inner (f g : E → ℂ) (hf : Continuous f) (hg : Continuous g)
    (hf' : HasCompactSupport f) (hg' : HasCompactSupport g) :
    ⟪compactL2 f hf hf', compactL2 g hg hg'⟫_ℂ = ∫ x, conj (f x) * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [compactL2_ae f hf hf', compactL2_ae g hg hg'] with x hx hy
  rw [hx, hy, RCLike.inner_apply']

private theorem smooth_partial_pairing (f g : E → ℂ) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hf' : HasCompactSupport f) (hg' : HasCompactSupport g) (v : E) :
    ⟪compactL2 f hf.continuous hf', partialL2 g hg hg' v⟫_ℂ =
      -⟪partialL2 f hf hf' v, compactL2 g hg.continuous hg'⟫_ℂ := by
  rw [partialL2, compact_inner, partialL2, compact_inner]
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ).bilinearComp
    (Complex.conjCLE : ℂ →L[ℝ] ℂ) (ContinuousLinearMap.id ℝ ℂ)
  apply integral_bilinear_fderiv_right_eq_neg_left_of_integrable (B := B)
  · exact ((Complex.conjCLE.continuous.comp (hf.continuous_fderiv (by simp) |>.clm_apply continuous_const)).mul
      hg.continuous).integrable_of_hasCompactSupport hg'.mul_left
  · exact ((Complex.conjCLE.continuous.comp hf.continuous).mul
      (hg.continuous_fderiv (by simp) |>.clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hf'.comp_left (map_zero Complex.conjCLE)).mul_right
  · exact ((Complex.conjCLE.continuous.comp hf.continuous).mul hg.continuous).integrable_of_hasCompactSupport
      hg'.mul_left
  · exact fun x _ => hf.differentiable (by simp) x
  · exact fun x _ => hg.differentiable (by simp) x

omit [FiniteDimensional ℝ E] in
private theorem smooth_weight_pairing (weight : E → ℝ) (hw : Continuous weight) (f g : E → ℂ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hf' : HasCompactSupport f) (hg' : HasCompactSupport g) :
    ⟪compactL2 f hf.continuous hf', weightedL2 weight hw g hg.continuous hg'⟫_ℂ =
      ⟪weightedL2 weight hw f hf.continuous hf', compactL2 g hg.continuous hg'⟫_ℂ := by
  unfold weightedL2
  rw [compact_inner, compact_inner]
  congr 1
  ext x
  rw [map_mul, Complex.conj_ofReal]
  ring

/-- `eq:continuum-form`, L3962–3967. Smooth compactly supported functions give a dense range in Lebesgue L². -/
theorem schrodingerEmbedding_dense (dirs : Fin n → E) (weight : E → ℝ) (hw : Continuous weight) :
    DenseRange (schrodingerEmbedding dirs weight hw) := by
  apply smooth_compact_dense.mono
  rintro _ ⟨g, hg, hs, rfl⟩
  let derivs : Fin (n + 1) → SpectralL2 E := Fin.lastCases
    (weightedL2 weight hw g hg.continuous hs) (fun i => partialL2 g hg hs (dirs i))
  refine ⟨⟨WithLp.toLp 2 (compactL2 g hg.continuous hs, WithLp.toLp 2 derivs), ?_⟩, rfl⟩
  intro f hf ht
  constructor
  · intro i
    change ⟪compactL2 f hf.continuous ht, derivs i.castSucc⟫_ℂ = _
    simpa only [derivs, Fin.lastCases_castSucc, WithLp.fst, WithLp.ofLp_toLp] using smooth_partial_pairing f g hf hg ht hs (dirs i)
  · change ⟪compactL2 f hf.continuous ht, derivs (Fin.last n)⟫_ℂ = _
    simpa only [derivs, Fin.lastCases_last, WithLp.fst, WithLp.ofLp_toLp] using smooth_weight_pairing weight hw f g hf hg ht hs

/-- `eq:continuum-form`, L3962–3967. The form is the sum of weak-derivative and weighted
potential inner products. -/
def schrodingerForm (dirs : Fin n → E) (weight : E → ℝ) (hw : Continuous weight) :
    schrodingerFormDomain dirs weight hw →L⋆[ℂ] schrodingerFormDomain dirs weight hw →L[ℂ] ℂ :=
  let D : schrodingerFormDomain dirs weight hw →L[ℂ] PiLp 2 (fun _ : Fin (n+1) => SpectralL2 E) :=
    (WithLp.sndL 2 ℂ _ _).comp (schrodingerFormDomain dirs weight hw).subtypeL
  (innerSL ℂ).bilinearComp D D

omit [FiniteDimensional ℝ E] in
/-- `eq:continuum-form`, L3962–3967. Conjugating exchanges the two inputs of the closed form. -/
theorem schrodingerForm_herm (dirs : Fin n → E) (weight : E → ℝ) (hw : Continuous weight) :
    ∀ x y, conj (schrodingerForm dirs weight hw x y) = schrodingerForm dirs weight hw y x := by
  intro x y
  change conj (⟪x.val.snd, y.val.snd⟫_ℂ) = ⟪y.val.snd, x.val.snd⟫_ℂ
  exact inner_conj_symm (𝕜 := ℂ) y.val.snd x.val.snd

omit [FiniteDimensional ℝ E] in
/-- `eq:continuum-form`, L3962–3967. The diagonal is a sum of nonnegative squared norms. -/
theorem schrodingerForm_nonnegative (dirs : Fin n → E) (weight : E → ℝ) (hw : Continuous weight) :
    ∀ x, 0 ≤ (schrodingerForm dirs weight hw x x).re := by
  intro x
  change 0 ≤ (⟪x.val.snd, x.val.snd⟫_ℂ).re
  exact inner_self_nonneg (𝕜 := ℂ)

omit [FiniteDimensional ℝ E] in
/-- `eq:continuum-form`, L3962–3967. The form plus the ambient L² norm controls the Hilbert graph norm. -/
theorem schrodingerForm_coercive (dirs : Fin n → E) (weight : E → ℝ) (hw : Continuous weight) :
    ∃ a > 0, ∀ x, a * ‖x‖ ^ 2 ≤ (schrodingerForm dirs weight hw x x).re +
      ‖schrodingerEmbedding dirs weight hw x‖ ^ 2 := by
  refine ⟨1, zero_lt_one, fun x => ?_⟩
  rw [one_mul]
  change ‖x.val‖ ^ 2 ≤ (⟪x.val.snd, x.val.snd⟫_ℂ).re + ‖x.val.fst‖ ^ 2
  rw [WithLp.prod_norm_sq_eq_of_L2, ← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ), add_comm]

attribute [irreducible] schrodingerFormDomain

/-- `eq:bulk-tilted-H`, L4087–4103. Operator associated to a continuous form
on this same closed form domain, including the real tilted form. -/
def schrodingerAssociatedOperator (dirs : Fin n → E) (weight : E → ℝ) (hw : Continuous weight)
    (q : schrodingerFormDomain dirs weight hw →L⋆[ℂ] schrodingerFormDomain dirs weight hw →L[ℂ] ℂ) :
    SpectralL2 E →ₗ.[ℂ] SpectralL2 E :=
  graphFormOperator (schrodingerFormDomain dirs weight hw) (schrodingerEmbedding dirs weight hw) q
    (schrodingerEmbedding_injective dirs weight hw) (schrodingerEmbedding_dense dirs weight hw)

/-- `eq:continuum-form`, L3962–3967. The operator of the genuine closed form. -/
def schrodingerOperator (dirs : Fin n → E) (weight : E → ℝ) (hw : Continuous weight) :
    SpectralL2 E →ₗ.[ℂ] SpectralL2 E :=
  schrodingerAssociatedOperator dirs weight hw (schrodingerForm dirs weight hw)

/-- `eq:continuum-form`, L3962–3967. Self-adjointness of the constructed operator. -/
theorem schrodingerOperator_selfAdjoint (dirs : Fin n → E) (weight : E → ℝ) (hw : Continuous weight) :
    IsSelfAdjoint (schrodingerOperator dirs weight hw) :=
  graphFormOperator_selfAdjoint (schrodingerFormDomain dirs weight hw)
    (schrodingerEmbedding dirs weight hw) (schrodingerForm dirs weight hw)
    (schrodingerEmbedding_injective dirs weight hw)
    (schrodingerEmbedding_dense dirs weight hw) (schrodingerForm_herm dirs weight hw)
    (schrodingerForm_nonnegative dirs weight hw) (schrodingerForm_coercive dirs weight hw)

/-- `eq:intro-H` and `eq:continuum-form`, L527–535 and L3962–3967. The contraction semigroup
generated by the negative of the closed form operator. -/
def schrodingerSemigroup (dirs : Fin n → E) (weight : E → ℝ) (hw : Continuous weight) (t : ℝ≥0) :
    SpectralL2 E →L[ℂ] SpectralL2 E :=
  graphFormSemigroup (schrodingerFormDomain dirs weight hw)
    (schrodingerEmbedding dirs weight hw) (schrodingerForm dirs weight hw)
    (schrodingerEmbedding_injective dirs weight hw) (schrodingerEmbedding_dense dirs weight hw)
    (schrodingerForm_herm dirs weight hw) (schrodingerForm_nonnegative dirs weight hw)
    (schrodingerForm_coercive dirs weight hw) t

/-- `thm:bulk-mosco`, L3988–4009. The resolvent of the positive shift of the form operator. -/
def schrodingerResolvent (dirs : Fin n → E) (weight : E → ℝ) (hw : Continuous weight) (a : ℝ)
    (ha : 0 < a) : SpectralL2 E →L[ℂ] SpectralL2 E :=
  graphFormResolvent (schrodingerFormDomain dirs weight hw)
    (schrodingerEmbedding dirs weight hw) (schrodingerForm dirs weight hw)
    (schrodingerForm_herm dirs weight hw) (schrodingerForm_nonnegative dirs weight hw)
    (schrodingerForm_coercive dirs weight hw) a ha

end Form

end KPZJT
