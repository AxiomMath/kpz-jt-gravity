module

public import KPZJT.Defs.Brownian
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! The Robin mild flow in the time and noise convention of `eq:intro-Robin`.
The coordinates of the noise are independent Brownian motions in a complete orthonormal
cosine basis of physical space. The mild equation below specifies its Walsh integral by
predictable finite sums and convergence in mean square. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace KPZJT

/-- `eq:intro-Robin`, L392–406. Both derivatives point toward increasing x. -/
def robinSlopes (u v : ℝ) : ℝ × ℝ := (u-1/2, -v+1/2)

/-- `eq:intro-Robin`, L395–406. Whole-line kernel for diffusion coefficient 1/2. -/
def heatGaussian (t x : ℝ) : ℝ :=
  Real.exp (-x^2/(2*t)) / Real.sqrt (2*Real.pi*t)

/-- `eq:intro-Robin`, L395–406. Reflected interval heat kernel in physical coordinates. -/
def neumannKernel (L t x y : ℝ) : ℝ :=
  ∑' k : ℤ, (heatGaussian t (x-y+2*k*L) + heatGaussian t (x+y+2*k*L))

/-- `eq:intro-Robin`, L395–406. The boundary Duhamel series, with form coefficients
`a/2,b/2` for the two inward derivatives and the Neumann heat kernel at boundary points. -/
def robinTerm (L a b : ℝ) : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, t, x, y => neumannKernel L t x y
  | n+1, t, x, y =>
      -(1/2 : ℝ) * ∫ s in (0 : ℝ)..t,
        a * neumannKernel L (t-s) x 0 * robinTerm L a b n s 0 y +
        b * neumannKernel L (t-s) x L * robinTerm L a b n s L y

/-- `eq:intro-Robin`, L395–406. Robin kernel for arbitrary real boundary slopes.
The mild-flow specification requires convergence of this series at positive times. -/
def robinHeat (L u v t x y : ℝ) : ℝ :=
  ∑' n, robinTerm L (robinSlopes u v).1 (-(robinSlopes u v).2) n t x y

/-- `eq:intro-Robin`, L395–405. Convergence of both series and of every time convolution
at positive times. Spatial continuity gives integrability against each continuous profile. -/
def RobinHeatRegular (L u v : ℝ) : Prop :=
  let a := (robinSlopes u v).1
  let b := -(robinSlopes u v).2
  ∀ t : ℝ, 0 < t → ∀ x ∈ Icc (0 : ℝ) L,
    ContinuousOn (robinHeat L u v t x) (Icc 0 L) ∧ ∀ y ∈ Icc (0 : ℝ) L,
      Summable (fun k : ℤ => heatGaussian t (x-y+2*k*L) + heatGaussian t (x+y+2*k*L)) ∧
      (∀ n, IntervalIntegrable (fun s =>
        a * neumannKernel L (t-s) x 0 * robinTerm L a b n s 0 y +
        b * neumannKernel L (t-s) x L * robinTerm L a b n s L y) volume 0 t) ∧
      Summable (fun n => robinTerm L a b n t x y)

/-- `eq:intro-kpz`, L387–406. Complete cosine basis of physical `L²([0,L],dx)` for white noise. -/
def noiseMode (L : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1 / Real.sqrt L
  | k+1, y => Real.sqrt (2/L) * Real.cos ((k+1 : ℕ) * Real.pi * y / L)

/-- `eq:intro-kpz`, L387–406. One Brownian time trajectory per spatial noise mode. -/
abbrev NoiseSpace := ℕ → Profile

/-- `eq:intro-kpz`, L387–406. White noise coefficients on physical times `[0,T]`. -/
def noiseLaw (T : ℝ) : Measure NoiseSpace :=
  Measure.infinitePi fun _ : ℕ =>
    (ProbabilityTheory.wienerMeasure T.toNNReal : Measure Profile)

/-- `eq:intro-kpz`, L387–406. Information up to time `r*T` from the canonical noises. -/
@[instance_reducible] def noisePast (r : unitInterval) : MeasurableSpace NoiseSpace :=
  ⨆ (k : ℕ) (s : {s : unitInterval // s ≤ r}),
    MeasurableSpace.comap (fun (ω : NoiseSpace) => ω k s.1) (borel ℝ)

/-- `eq:intro-Robin`, L395–406. Continuous field in normalized time and space, before anchoring. -/
abbrev SHEField := NoiseSpace → C(unitInterval, Profile)

/-- `eq:intro-Robin`, L395–406. Evaluation of the deterministic Robin heat semigroup at time `r*T`. -/
def robinInitial (L u v T : ℝ) (h : AnchoredProfile) (r x : unitInterval) : ℝ :=
  L * ∫ y : unitInterval, robinHeat L u v (T*r) (L*x) (L*y) * Real.exp (h.1 y)

/-- `eq:intro-Robin`, L395–406. Itô sum for one cosine mode over `n` left-endpoint cells
of `[0,T*r]`. The physical spatial integral has Jacobian L. -/
def walshModeSum (L u v T : ℝ) (Z : SHEField) (r x : unitInterval) (k n : ℕ)
    (ω : NoiseSpace) : ℝ :=
  ∑ j ∈ Finset.range n,
    let s := unitPosition n ((j : ℝ)*r)
    let s' := unitPosition n (((j : ℝ)+1)*r)
    (L * ∫ y : unitInterval, robinHeat L u v (T*((r : ℝ)-s)) (L*x) (L*y) *
      Z ω s y * noiseMode L k (L*y)) * (ω k s' - ω k s)

/-- `eq:intro-Robin`, L395–406. Mean-square convergence includes membership in L² so
Lean's total Bochner integral cannot turn a divergent second moment into a zero error. -/
def MeanSquareLimit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : ℕ → Ω → ℝ) (f : Ω → ℝ) : Prop :=
  MemLp f 2 μ ∧ (∀ᶠ n in atTop, MemLp (F n) 2 μ) ∧
    Tendsto (fun n => ∫ ω, (F n ω - f ω)^2 ∂μ) atTop (𝓝 0)

/-- `eq:intro-Robin`, L395–405. Changing each approximant and the limit on null sets
preserves the mean-square limit and all its integrability guards. -/
theorem MeanSquareLimit.congr {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F G : ℕ → Ω → ℝ} {f g : Ω → ℝ} (h : MeanSquareLimit μ F f)
    (hFG : ∀ n, F n =ᵐ[μ] G n) (hfg : f =ᵐ[μ] g) : MeanSquareLimit μ G g := by
  refine ⟨h.1.ae_eq hfg, h.2.1.mono fun n hn => hn.ae_eq (hFG n), ?_⟩
  refine h.2.2.congr' (Eventually.of_forall fun n => integral_congr_ae ?_)
  filter_upwards [hFG n, hfg] with ω hω hω'
  simp only [hω, hω']

/-- `eq:intro-Robin`, L395–405 and `thm:known-stationarity`, L2292–2301. A Borel continuous
version with initial data exp h and simultaneous a.s. positivity. Each fixed time admits a
raw-past measurable representative up to a terminal null set. Take the mean-square time
limit in each mode before the mean-square Fourier limit. -/
def IsRobinMild (L u v T : ℝ) (h : AnchoredProfile) (Z : SHEField) : Prop :=
  Measurable Z ∧
  (∀ r : unitInterval, ∃ f : NoiseSpace → Profile,
    Measurable[noisePast r] f ∧ (fun ω => Z ω r) =ᵐ[noiseLaw T] f) ∧
  (∀ᵐ ω ∂noiseLaw T, (∀ x, Z ω 0 x = Real.exp (h.1 x)) ∧ ∀ r x, 0 < Z ω r x) ∧
  (∀ (r x : unitInterval), 0 < (r : ℝ) →
    ∃ I : ℕ → NoiseSpace → ℝ,
      (∀ k, MeanSquareLimit (noiseLaw T) (walshModeSum L u v T Z r x k) (I k)) ∧
      MeanSquareLimit (noiseLaw T) (fun m ω => ∑ k ∈ Finset.range m, I k ω)
        (fun ω => Z ω r x - robinInitial L u v T h r x))

/-- `eq:intro-Robin`, L395–405. Every Borel modification agreeing almost surely as a
continuous field preserves fixed-time adaptation and both Walsh limits. -/
theorem IsRobinMild.congr {L u v T : ℝ} {h : AnchoredProfile} {Z Y : SHEField}
    (hZ : IsRobinMild L u v T h Z) (hY : Measurable Y) (heq : Z =ᵐ[noiseLaw T] Y) :
    IsRobinMild L u v T h Y := by
  obtain ⟨_, adapted, positive, mild⟩ := hZ
  refine ⟨hY, ?_, ?_, ?_⟩
  · intro r
    obtain ⟨f, hf, hZf⟩ := adapted r
    refine ⟨f, hf, EventuallyEq.trans ?_ hZf⟩
    filter_upwards [heq] with ω hω
    rw [hω]
  · filter_upwards [positive, heq] with ω hpos hω
    rw [← hω]
    exact hpos
  · intro r x hr
    obtain ⟨I, time, modes⟩ := mild r x hr
    refine ⟨I, fun k => (time k).congr ?_ EventuallyEq.rfl,
      modes.congr (fun _ => EventuallyEq.rfl) ?_⟩
    · intro n
      filter_upwards [heq] with ω hω
      unfold walshModeSum
      rw [hω]
    · filter_upwards [heq] with ω hω
      rw [hω]

/-- `eq:intro-Robin`, L395–406. Continuous logarithm on strictly positive profiles.
The second branch only extends this map off the a.s. support required in `IsRobinMild`. -/
def anchoredLog (f : Profile) : AnchoredProfile := by
  classical
  exact if h : ∀ t, 0 < f t then
    anchor ⟨fun t => Real.log (f t), f.continuous.log fun t => (h t).ne'⟩
  else anchor 0

/-- `thm:known-stationarity`, L2292–2301. Markov flow on anchored profiles. Every initial
profile has a mild solution, unique up to indistinguishability on the canonical noise.
Every such version realizes the same anchored transition law. -/
def IsRobinFlow (L u v : ℝ) (K : ℝ≥0 → Kernel AnchoredProfile AnchoredProfile) : Prop :=
  (∀ t, IsMarkovKernel (K t)) ∧ K 0 = Kernel.id ∧
  (∀ s t, K (s+t) = (K t).comp (K s)) ∧
  RobinHeatRegular L u v ∧
  ∀ (T : ℝ≥0), 0 < T → ∀ h : AnchoredProfile,
    (∃ Z : SHEField, IsRobinMild L u v T h Z) ∧
    ∀ Z : SHEField, IsRobinMild L u v T h Z →
      (∀ Y : SHEField, IsRobinMild L u v T h Y → Z =ᵐ[noiseLaw T] Y) ∧
      AEMeasurable (fun ω => anchoredLog (Z ω 1)) (noiseLaw T) ∧
      K T h = (noiseLaw T).map fun ω => anchoredLog (Z ω 1)

/-- `thm:known-stationarity`, L2292–2301. A common mild realization at each positive
time and the identity at zero determine the whole transition flow. -/
theorem IsRobinFlow.unique {L u v : ℝ}
    {K K' : ℝ≥0 → Kernel AnchoredProfile AnchoredProfile}
    (hK : IsRobinFlow L u v K) (hK' : IsRobinFlow L u v K') : K = K' := by
  funext T
  rcases eq_or_lt_of_le (show 0 ≤ T from bot_le) with hT | hT
  · rw [← hT, hK.2.1, hK'.2.1]
  · apply Kernel.ext
    intro h
    obtain ⟨⟨Z, hZ⟩, hreal⟩ := hK.2.2.2.2 T hT h
    have hreal' := (hK'.2.2.2.2 T hT h).2
    exact (hreal Z hZ).2.2.trans (hreal' Z hZ).2.2.symm

/-- `thm:known-stationarity`, L2292–2301. The stipulated unique flow, selected from its
analytic graph. Assembly asserts unique existence, realization, and invariance. -/
def robinK (L u v : ℝ) : ℝ≥0 → Kernel AnchoredProfile AnchoredProfile :=
  Classical.epsilon (IsRobinFlow L u v)

/-- `thm:assembly` clause 1, L5853–5860. All-real anchored KPZ invariance over the
specific probability measure from the two-layer tilt. Existence is a conclusion. -/
def StationarityClaim : Prop :=
  ∀ L : ℝ, 0 < L → ∀ u v : ℝ,
    (∃! K, IsRobinFlow L u v K) ∧ IsRobinFlow L u v (robinK L u v) ∧
    IsProbabilityMeasure (anchoredLaw L u v) ∧
    ∀ t, (anchoredLaw L u v).bind (robinK L u v t) = anchoredLaw L u v

end KPZJT
