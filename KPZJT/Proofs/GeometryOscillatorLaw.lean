import KPZJT.Proofs.GeometryHartmanWatson
import KPZJT.Proofs.GeometryInterval
import Mathlib.MeasureTheory.Function.Floor

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace KPZJT.Geometry

private theorem map_withDensity_select_countable
    {X Y C : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace C]
    [Countable C] [MeasurableSingletonClass C]
    {μ : Measure X} {ν : Measure Y} {p : X → Y} (hp : Measurable p)
    (c : Y → C) (hc : Measurable c) (w : C → X → ℝ≥0∞) (k : C → Y → ℝ≥0∞)
    (h : ∀ j, (μ.withDensity (w j)).map p = ν.withDensity (k j)) :
    (μ.withDensity (fun x => w (c (p x)) x)).map p =
      ν.withDensity (fun y => k (c y) y) := by
  ext S hS
  let T (j : C) := S ∩ c ⁻¹' {j}
  have hT (j : C) : MeasurableSet (T j) := hS.inter (hc (measurableSet_singleton j))
  have hTU : (⋃ j, T j) = S := by
    ext y
    constructor
    · intro hy
      obtain ⟨j, hj⟩ := mem_iUnion.mp hy
      exact hj.1
    · intro hy
      exact mem_iUnion.mpr ⟨c y, hy, rfl⟩
  have hTD : Pairwise (fun i j => Disjoint (T i) (T j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro y hyi hyj
    exact hij (hyi.2.symm.trans hyj.2)
  have hPTD : Pairwise (fun i j => Disjoint (p ⁻¹' T i) (p ⁻¹' T j)) := by
    intro i j hij
    exact (hTD hij).preimage p
  have hEq (j : C) : (∫⁻ x in p ⁻¹' T j, w (c (p x)) x ∂μ) =
      ∫⁻ y in T j, k (c y) y ∂ν := by
    rw [setLIntegral_congr_fun (hp (hT j)) (fun x hx => by rw [show c (p x) = j from hx.2]),
      setLIntegral_congr_fun (hT j) (fun y hy => by rw [show c y = j from hy.2])]
    have hApply := congrArg (fun m : Measure Y => m (T j)) (h j)
    simpa only [Measure.map_apply hp (hT j), withDensity_apply _ (hp (hT j)),
      withDensity_apply _ (hT j)] using hApply
  rw [Measure.map_apply hp hS, withDensity_apply _ (hp hS), withDensity_apply _ hS, ← hTU,
    preimage_iUnion, lintegral_iUnion (fun j => hp (hT j)) hPTD, lintegral_iUnion hT hTD]
  exact tsum_congr hEq

/-- The Brownian joint density at a fixed positive oscillator frequency in physical time. -/
def oscillatorAreaEndpointDensity (L variance frequency : ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 < p.1 then
    frequency / (2 * Real.sinh (frequency * p.1)) *
      Real.exp (-2 * frequency * (Real.cosh (frequency * p.1) /
        Real.sinh (frequency * p.1)) / variance * (1 + Real.exp p.2)) *
      hartmanWatson (4 * frequency * Real.exp (p.2 / 2) /
        (variance * Real.sinh (frequency * p.1))) (lengthTau L variance)
  else 0

/-- The oscillator weight with frequency held fixed at a deterministic value. -/
def oscillatorPathWeight (L variance frequency : ℝ) (η : Profile) : ℝ :=
  Real.exp (-2 * frequency ^ 2 / variance * quadraticArea L η)

/-- The fixed-frequency oscillator-weighted law of the Brownian area and endpoint. -/
def OscillatorAreaEndpointLaw (L variance : ℝ) : Prop :=
  ∀ frequency > 0,
    ((wienerLaw L variance).withDensity
      (fun η => ENNReal.ofReal (oscillatorPathWeight L variance frequency η))).map
      (fun η => (pathArea L η, pathEnd η)) =
    (volume.prod volume).withDensity
      (fun p => ENNReal.ofReal (oscillatorAreaEndpointDensity L variance frequency p))

private theorem oscillatorDensity_continuousOn {L variance : ℝ} (hL : 0 < L) (hv : 0 < variance) :
    ContinuousOn (fun q : ℝ × (ℝ × ℝ) => oscillatorAreaEndpointDensity L variance q.1 q.2)
      (Ioi (0 : ℝ) ×ˢ (Ioi (0 : ℝ) ×ˢ univ)) := by
  let D := Ioi (0 : ℝ) ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))
  have hT : 0 < lengthTau L variance := by
    unfold lengthTau
    positivity
  have hSinh : ∀ q : ℝ × (ℝ × ℝ), q ∈ D → 0 < Real.sinh (q.1 * q.2.1) := by
    intro q hq
    exact Real.sinh_pos_iff.mpr (mul_pos hq.1 hq.2.1)
  have hcX : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => q.1) D := continuous_fst.continuousOn
  have hcB : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => q.2.1) D :=
    (continuous_fst.comp continuous_snd).continuousOn
  have hcE : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => q.2.2) D :=
    (continuous_snd.comp continuous_snd).continuousOn
  have hcS := Real.continuous_sinh.comp_continuousOn (hcX.mul hcB)
  have hcC := Real.continuous_cosh.comp_continuousOn (hcX.mul hcB)
  have hcH : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => hartmanWatson
      (4 * q.1 * Real.exp (q.2.2 / 2) / (variance * Real.sinh (q.1 * q.2.1)))
      (lengthTau L variance)) D := by
    apply (continuousOn_hartmanWatson hT).comp
    · exact ((hcX.const_mul 4).mul
        (Real.continuous_exp.comp_continuousOn (hcE.div_const 2))).div (hcS.const_mul variance)
          (fun q hq => (mul_pos hv (hSinh q hq)).ne')
    · intro q hq
      exact (div_pos (mul_pos (mul_pos (by norm_num) hq.1) (Real.exp_pos _))
        (mul_pos hv (hSinh q hq))).le
  refine (((hcX.div (hcS.const_mul 2) (fun q hq => (mul_pos two_pos (hSinh q hq)).ne')).mul
    (Real.continuous_exp.comp_continuousOn
      ((((hcX.const_mul (-2)).mul (hcC.div hcS (fun q hq => (hSinh q hq).ne'))).div_const
         variance).mul ((Real.continuous_exp.comp_continuousOn hcE).const_add 1)))).mul hcH).congr ?_
  intro q hq
  have hp : 0 < q.2.1 := hq.2.1
  simp only [oscillatorAreaEndpointDensity, if_pos hp, Pi.div_apply, Function.comp_apply,
    Pi.mul_apply]

private theorem measurable_oscillatorDensity (L variance : ℝ) :
    Measurable (fun q : ℝ × (ℝ × ℝ) => oscillatorAreaEndpointDensity L variance q.1 q.2) := by
  have hHW : Measurable (fun q : ℝ × (ℝ × ℝ) => hartmanWatson
      (4 * q.1 * Real.exp (q.2.2 / 2) / (variance * Real.sinh (q.1 * q.2.1)))
      (lengthTau L variance)) := (measurable_hartmanWatson _).comp (by fun_prop)
  unfold oscillatorAreaEndpointDensity
  exact (Measurable.mul (by fun_prop) hHW).ite (measurableSet_lt measurable_const
    (measurable_fst.comp measurable_snd)) measurable_const

/-- The frequency with prescribed product with the area, extended at nonpositive areas. -/
def selectedFrequency (angle : ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 < p.1 then angle / p.1 else 1

private theorem selectedFrequency_pos {angle : ℝ} (hAngle : 0 < angle) (p : ℝ × ℝ) :
    0 < selectedFrequency angle p := by
  unfold selectedFrequency
  split_ifs with h
  · exact div_pos hAngle h
  · exact one_pos

private theorem measurable_selectedFrequency (angle : ℝ) : Measurable (selectedFrequency angle) := by
  unfold selectedFrequency
  exact (measurable_const.div measurable_fst).ite (measurableSet_lt measurable_const
    measurable_fst) measurable_const

private def frequencyNumerator (angle : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℕ :=
  ⌈selectedFrequency angle p * ((n : ℝ) + 1)⌉₊

private def frequencyApprox (angle : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  (frequencyNumerator angle n p : ℝ) / ((n : ℝ) + 1)

private theorem frequencyApprox_ge (angle : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    selectedFrequency angle p ≤ frequencyApprox angle n p := by
  rw [frequencyApprox, le_div_iff₀ (by positivity)]
  exact Nat.le_ceil _

private theorem frequencyApprox_le {angle : ℝ} (hAngle : 0 < angle) (n : ℕ) (p : ℝ × ℝ) :
    frequencyApprox angle n p ≤ selectedFrequency angle p + 1 := by
  rw [frequencyApprox, div_le_iff₀ (by positivity)]
  have h := (Nat.ceil_lt_add_one (show 0 ≤ selectedFrequency angle p * ((n : ℝ) + 1) from
    mul_nonneg (selectedFrequency_pos hAngle p).le (by positivity))).le
  calc
    _ ≤ selectedFrequency angle p * ((n : ℝ) + 1) + 1 := h
    _ ≤ _ := by nlinarith [show 0 ≤ (n : ℝ) by positivity]

private theorem frequencyApprox_tendsto {angle : ℝ} (hAngle : 0 < angle) (p : ℝ × ℝ) :
    Tendsto (fun n => frequencyApprox angle n p) atTop (𝓝 (selectedFrequency angle p)) := by
  have hN : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact (tendsto_nat_ceil_mul_div_atTop (selectedFrequency_pos hAngle p).le).comp hN

private theorem oscillatorWeight_selected_eq {L variance : ℝ} (hL : 0 < L) (η : Profile) :
    oscillatorPathWeight L variance (selectedFrequency Real.pi (pathArea L η, pathEnd η)) η =
      suppressiveFactor L variance η := by
  have ha : 0 < pathArea L η := by
    rw [pathArea_eq_physical_unitArea]
    exact mul_pos hL (exponentialUnitArea_pos η)
  simp only [oscillatorPathWeight, selectedFrequency, if_pos ha, suppressiveFactor, thermalCoefficient,
    div_pow]
  congr 1
  ring

private theorem oscillatorDensity_selected_eq (L variance : ℝ) (p : ℝ × ℝ) :
    oscillatorAreaEndpointDensity L variance (selectedFrequency Real.pi p) p =
      areaEndpointDensity L variance p.1 p.2 := by
  by_cases h : 0 < p.1
  · simp only [oscillatorAreaEndpointDensity, areaEndpointDensity, selectedFrequency, if_pos h,
      div_mul_cancel₀ _ h.ne', lengthVariationalConstant, lengthBStar]
    have hscale : Real.pi / p.1 / (2 * Real.sinh Real.pi) =
        Real.pi / (2 * p.1 * Real.sinh Real.pi) := by ring
    have hexp : -2 * (Real.pi / p.1) * (Real.cosh Real.pi / Real.sinh Real.pi) / variance =
        -(2 * Real.pi * (Real.cosh Real.pi / Real.sinh Real.pi)) / (variance * p.1) := by ring
    have harg : 4 * (Real.pi / p.1) * Real.exp (p.2 / 2) / (variance * Real.sinh Real.pi) =
        4 * Real.pi / (variance * Real.sinh Real.pi) * Real.exp (p.2 / 2) / p.1 := by ring
    rw [hscale, hexp, harg]
  · simp [oscillatorAreaEndpointDensity, areaEndpointDensity, h]

theorem continuousOn_areaEndpointDensity {L variance : ℝ} (hL : 0 < L) (hv : 0 < variance) :
    ContinuousOn (fun p : ℝ × ℝ => areaEndpointDensity L variance p.1 p.2)
      (Ioi (0 : ℝ) ×ˢ univ) := by
  let D := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)
  have hpos (p : ℝ × ℝ) (hp : p ∈ D) : 0 < p.1 := hp.1
  have hs : ContinuousOn (selectedFrequency Real.pi) D := by
    exact (continuous_const.continuousOn.div continuous_fst.continuousOn
      (fun p hp => (hpos p hp).ne')).congr (fun p hp => ite_eq_left (hpos p hp))
  exact ((oscillatorDensity_continuousOn hL hv).comp (hs.prodMk continuous_id.continuousOn)
    (fun p hp => ⟨selectedFrequency_pos Real.pi_pos p, hp⟩)).congr
    (fun p _ => (oscillatorDensity_selected_eq L variance p).symm)

def areaEndpointBox (n : ℕ) : Set (ℝ × ℝ) :=
  Icc (((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1) ×ˢ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)

theorem areaEndpointBox_compact (n : ℕ) : IsCompact (areaEndpointBox n) :=
  isCompact_Icc.prod isCompact_Icc

theorem areaEndpointBox_subset (n : ℕ) : areaEndpointBox n ⊆ Ioi (0 : ℝ) ×ˢ univ :=
  fun _ h => ⟨lt_of_lt_of_le (by positivity) h.1.1, mem_univ _⟩

theorem areaEndpointBox_monotone : Monotone areaEndpointBox := by
  intro n m hnm p hp
  have h : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hnm
  exact ⟨⟨(inv_anti₀ (by positivity) h).trans hp.1.1, hp.1.2.trans h⟩,
    ⟨(neg_le_neg h).trans hp.2.1, hp.2.2.trans h⟩⟩

theorem iUnion_areaEndpointBox : ⋃ n, areaEndpointBox n = Ioi (0 : ℝ) ×ˢ univ := by
  apply subset_antisymm (iUnion_subset areaEndpointBox_subset)
  intro p hp
  have hp' : 0 < p.1 := hp.1
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max p.1 p.1⁻¹) |p.2|)
  have h₁ : p.1 ≤ (n : ℝ) + 1 := by
    have := (le_max_left p.1 (p.1⁻¹)).trans (le_max_left (max p.1 (p.1⁻¹)) |p.2|)
    linarith
  have h₂ : (p.1)⁻¹ ≤ (n : ℝ) + 1 := by
    have := (le_max_right p.1 (p.1⁻¹)).trans (le_max_left (max p.1 (p.1⁻¹)) |p.2|)
    linarith
  have h₃ : |p.2| ≤ (n : ℝ) + 1 := by
    have := le_max_right (max p.1 (p.1⁻¹)) |p.2|
    linarith
  exact mem_iUnion.mpr ⟨n, ⟨(inv_le_comm₀ (by positivity) hp').mpr h₂, h₁⟩,
    abs_le.mp h₃⟩

set_option maxHeartbeats 1200000 in
/-- The area-dependent thermal weight follows from the fixed-frequency laws by using
countably valued approximations to the frequency and applying dominated convergence
on compact rectangles. -/
theorem selectedAreaEndpointLaw_of_oscillator {L variance angle : ℝ} (hL : 0 < L) (hv : 0 < variance)
    (hAngle : 0 < angle) (hLaw : OscillatorAreaEndpointLaw L variance) :
    ((wienerLaw L variance).withDensity (fun η => ENNReal.ofReal
      (oscillatorPathWeight L variance (selectedFrequency angle (pathArea L η,pathEnd η)) η))).map
      (fun η => (pathArea L η,pathEnd η)) =
      (volume.prod volume).withDensity (fun p => ENNReal.ofReal
        (oscillatorAreaEndpointDensity L variance (selectedFrequency angle p) p)) := by
  let μ := wienerLaw L variance
  let ν : Measure (ℝ × ℝ) := volume.prod volume
  let P : Profile → ℝ × ℝ := fun η => (pathArea L η, pathEnd η)
  let W : ℝ → Profile → ℝ≥0∞ := fun f η => ENNReal.ofReal (oscillatorPathWeight L variance f η)
  let K : ℝ → (ℝ × ℝ) → ℝ≥0∞ :=
    fun f p => ENNReal.ofReal (oscillatorAreaEndpointDensity L variance f p)
  let A : Measure (ℝ × ℝ) :=
    (μ.withDensity (fun η => W (selectedFrequency angle (P η)) η)).map P
  let B : Measure (ℝ × ℝ) := ν.withDensity (fun p => K (selectedFrequency angle p) p)
  have hP : Measurable P := (continuous_pathArea L).measurable.prodMk
    (continuous_eval_const 1).measurable
  have hmeasW : Measurable (fun q : ℝ × Profile => W q.1 q.2) := by
    have hQ := continuous_quadraticArea L
    dsimp only [W, oscillatorPathWeight]
    fun_prop
  have hmeasK : Measurable (fun q : ℝ × (ℝ × ℝ) => K q.1 q.2) :=
    (measurable_oscillatorDensity L variance).ennreal_ofReal
  have hsuppA (p : Profile) : P p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := by
    refine ⟨?_, mem_univ _⟩
    change 0 < pathArea L p
    rw [pathArea_eq_physical_unitArea]
    exact mul_pos hL (exponentialUnitArea_pos p)
  have hA : A = B := by
    ext S hS
    let H : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ univ
    have hH : MeasurableSet H := measurableSet_Ioi.prod MeasurableSet.univ
    have hARestrict : A S = A (S ∩ H) := by
      simp only [A, Measure.map_apply hP hS, Measure.map_apply hP (hS.inter hH), preimage_inter]
      rw [show P ⁻¹' H = univ from eq_univ_of_forall hsuppA, inter_univ]
    have hBRestrict : B S = B (S ∩ H) := by
      simp only [B, withDensity_apply _ hS, withDensity_apply _ (hS.inter hH)]
      rw [inter_comm S H, ← Measure.restrict_restrict hH]
      symm
      apply setLIntegral_eq_of_support_subset
      intro p hp
      by_contra hn
      have hp' : ¬ 0 < p.1 := fun h => hn ⟨h, mem_univ _⟩
      exact hp (by simp [K, oscillatorAreaEndpointDensity, hp'])
    rw [hARestrict, hBRestrict, show H = ⋃ n, areaEndpointBox n from iUnion_areaEndpointBox.symm,
      inter_iUnion]
    have hMono : Monotone (fun n => S ∩ areaEndpointBox n) :=
      fun _ _ h => inter_subset_inter_right S (areaEndpointBox_monotone h)
    rw [hMono.measure_iUnion, hMono.measure_iUnion]
    congr 1
    funext m
    let T := S ∩ areaEndpointBox m
    have hT : MeasurableSet T := hS.inter (areaEndpointBox_compact m).measurableSet
    have hTvol : ν T < ∞ :=
      (measure_mono inter_subset_right).trans_lt ((areaEndpointBox_compact m).measure_lt_top)
    let Wn (n : ℕ) (η : Profile) := W (frequencyApprox angle n (P η)) η
    let Kn (n : ℕ) (p : ℝ × ℝ) := K (frequencyApprox angle n p) p
    have hnum (n : ℕ) : Measurable (frequencyNumerator angle n) :=
      Nat.measurable_ceil.comp ((measurable_selectedFrequency angle).mul_const _)
    have hfreq (n : ℕ) : Measurable (frequencyApprox angle n) :=
      (measurable_of_countable (f := fun j : ℕ => (j : ℝ) / ((n : ℝ) + 1))).comp (hnum n)
    have hApproxLaw (n : ℕ) : (μ.withDensity (Wn n)).map P = ν.withDensity (Kn n) := by
      let c := frequencyNumerator angle n
      let f (j : ℕ) : ℝ := if j = 0 then 1 else (j : ℝ) / ((n : ℝ) + 1)
      have hf (j : ℕ) : 0 < f j := by
        unfold f
        split_ifs with hj
        · exact one_pos
        · exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)) (by positivity)
      have hc (p : ℝ × ℝ) : f (c p) = frequencyApprox angle n p := by
        have hPos := (selectedFrequency_pos hAngle p).trans_le (frequencyApprox_ge angle n p)
        have hNz : c p ≠ 0 := by
          intro h
          simpa [frequencyApprox, show frequencyNumerator angle n p = 0 from h] using hPos
        exact if_neg hNz
      have hh := map_withDensity_select_countable hP c (hnum n)
        (fun j => W (f j)) (fun j => K (f j)) (fun j => hLaw (f j) (hf j))
      simpa only [Wn, Kn, hc] using hh
    have hEq (n : ℕ) : (∫⁻ η in P ⁻¹' T, Wn n η ∂μ) = ∫⁻ p in T, Kn n p ∂ν := by
      have hh := congrArg (fun m : Measure (ℝ × ℝ) => m T) (hApproxLaw n)
      simpa only [Measure.map_apply hP hT, withDensity_apply _ (hP hT),
        withDensity_apply _ hT] using hh
    have hLeft : Tendsto (fun n => ∫⁻ η in P ⁻¹' T, Wn n η ∂μ) atTop
        (𝓝 (∫⁻ η in P ⁻¹' T, W (selectedFrequency angle (P η)) η ∂μ)) := by
      have : IsProbabilityMeasure μ := inferInstanceAs
        (IsProbabilityMeasure (↑(ProbabilityTheory.wienerMeasure (variance * L).toNNReal) : Measure Profile))
      refine tendsto_lintegral_of_dominated_convergence (μ := μ.restrict (P ⁻¹' T))
        (F := Wn) (f := fun η => W (selectedFrequency angle (P η)) η) (fun _ => 1) ?_ ?_ ?_ ?_
      · intro n
        change Measurable ((fun q : ℝ × Profile => W q.1 q.2) ∘
          (fun η : Profile => (frequencyApprox angle n (P η), η)))
        exact hmeasW.comp (((hfreq n).comp hP).prodMk measurable_id)
      · intro n
        exact ae_of_all _ fun η => by
          apply ENNReal.ofReal_le_one.mpr
          apply Real.exp_le_one_iff.mpr
          have hB : 0 ≤ quadraticArea L η := by
            unfold quadraticArea quadraticAreaAt
            exact mul_nonneg hL.le (intervalIntegral.integral_nonneg zero_le_one
              fun _ _ => (Real.exp_pos _).le)
          exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) hv.le) hB
      · rw [lintegral_const, one_mul, Measure.restrict_apply_univ]
        exact measure_ne_top _ _
      · exact ae_of_all _ fun η => by
          have hw : Continuous (fun f => W f η) := by
            dsimp only [W, oscillatorPathWeight]
            exact ENNReal.continuous_ofReal.comp (by fun_prop)
          exact (hw.tendsto _).comp (frequencyApprox_tendsto hAngle (P η))
    have hRight : Tendsto (fun n => ∫⁻ p in T, Kn n p ∂ν) atTop
        (𝓝 (∫⁻ p in T, K (selectedFrequency angle p) p ∂ν)) := by
      let r : ℝ := (m : ℝ) + 1
      let F := Icc (angle / r) (angle * r + 1)
      let D := Ioi (0 : ℝ) ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))
      have hPos : 0 < r := by dsimp [r]; positivity
      have hFD : F ×ˢ areaEndpointBox m ⊆ D := fun q hq =>
        ⟨(div_pos hAngle hPos).trans_le hq.1.1, areaEndpointBox_subset m hq.2⟩
      have hcont := (oscillatorDensity_continuousOn hL hv).mono hFD
      obtain ⟨M,hM⟩ := (isCompact_Icc.prod (areaEndpointBox_compact m)).bddAbove_image hcont
      have hF (p : ℝ × ℝ) (hp : p ∈ areaEndpointBox m) (n : ℕ) : frequencyApprox angle n p ∈ F := by
        have hp' : 0 < p.1 := (areaEndpointBox_subset m hp).1
        have heq : selectedFrequency angle p = angle / p.1 := if_pos hp'
        refine ⟨?_,?_⟩
        · exact (div_le_div_of_nonneg_left hAngle.le hp' hp.1.2).trans
            (heq ▸ frequencyApprox_ge angle n p)
        · calc
            _ ≤ selectedFrequency angle p + 1 := frequencyApprox_le hAngle n p
            _ = angle / p.1 + 1 := by rw [heq]
            _ ≤ angle * r + 1 := by
              have hR : angle / p.1 ≤ angle * r := by
                rw [div_eq_mul_inv]
                exact mul_le_mul_of_nonneg_left ((inv_le_comm₀ hp' hPos).mpr hp.1.1) hAngle.le
              linarith
      refine tendsto_lintegral_of_dominated_convergence (μ := ν.restrict T)
        (F := Kn) (f := fun p => K (selectedFrequency angle p) p) (fun _ => ENNReal.ofReal M) ?_ ?_ ?_ ?_
      · intro n
        change Measurable ((fun q : ℝ × (ℝ × ℝ) => K q.1 q.2) ∘
          (fun p : ℝ × ℝ => (frequencyApprox angle n p, p)))
        exact hmeasK.comp ((hfreq n).prodMk measurable_id)
      · intro n
        apply ae_restrict_of_forall_mem hT
        intro p hp
        exact ENNReal.ofReal_le_ofReal (hM ⟨(frequencyApprox angle n p, p), ⟨hF p hp.2 n, hp.2⟩, rfl⟩)
      · rw [lintegral_const, Measure.restrict_apply_univ]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hTvol.ne
      · apply ae_restrict_of_forall_mem hT
        intro p hp
        have hDest : (selectedFrequency angle p,p) ∈ D := ⟨selectedFrequency_pos hAngle p,
          areaEndpointBox_subset m hp.2⟩
        have hC := ENNReal.continuous_ofReal.continuousAt.comp
          ((oscillatorDensity_continuousOn hL hv).continuousAt
            (((isOpen_Ioi).prod (isOpen_Ioi.prod isOpen_univ)).mem_nhds hDest))
        exact hC.tendsto.comp ((frequencyApprox_tendsto hAngle p).prodMk_nhds tendsto_const_nhds)
    have hLim := tendsto_nhds_unique (hLeft.congr' (Eventually.of_forall hEq)) hRight
    change A T = B T
    simpa only [A, B, Measure.map_apply hP hT, withDensity_apply _ (hP hT),
      withDensity_apply _ hT] using hLim
  exact hA

theorem weightedAreaEndpointLaw_of_oscillator {L variance : ℝ} (hL : 0 < L) (hv : 0 < variance)
    (hLaw : OscillatorAreaEndpointLaw L variance) : WeightedAreaEndpointLaw L variance := by
  unfold WeightedAreaEndpointLaw
  simpa only [oscillatorWeight_selected_eq hL, oscillatorDensity_selected_eq] using
    selectedAreaEndpointLaw_of_oscillator hL hv Real.pi_pos hLaw

end KPZJT.Geometry
