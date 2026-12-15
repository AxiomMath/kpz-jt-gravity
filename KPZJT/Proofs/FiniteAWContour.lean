import KPZJT.Proofs.FiniteAWIntegrability
import TauCeti.Analysis.Contour.Residue.Cycle
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter Set MeasureTheory
open scoped Topology Interval BigOperators

namespace KPZJT

private lemma aw_knot_interval {r : ℕ} (C : AWFamily r) (i : Fin r) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hxk : x ∉ Set.range (C.knots i)) :
    ∃ j : Fin (C.pieces i), x ∈ Ioo (C.knots i j.castSucc) (C.knots i j.succ) := by
  classical
  have hneq (j : Fin (C.pieces i + 1)) : C.knots i j ≠ x := fun he => hxk ⟨j, he⟩
  have hx' : x < C.knots i (Fin.last (C.pieces i)) := by
    rw [C.knot_last]
    exact hx.2.lt_of_ne (by simpa only [C.knot_last] using (hneq (Fin.last _)).symm)
  have hex : ∃ k : Fin (C.pieces i+1), x < C.knots i k := ⟨_, hx'⟩
  let k := Fin.find (fun k => x < C.knots i k) hex
  have hk : x < C.knots i k := Fin.find_spec hex
  have hk₀ : k ≠ 0 := by
    intro he
    rw [he, C.knot_first] at hk
    exact hk.not_ge hx.1
  let j := k.pred hk₀
  have hsucc : j.succ = k := Fin.succ_pred _ _
  have hjlt : j.castSucc < k := hsucc ▸ Fin.castSucc_lt_succ
  have hj : ¬ x < C.knots i j.castSucc := Fin.find_min hex hjlt
  exact ⟨j, (not_lt.mp hj).lt_of_ne (hneq _), hsucc.symm ▸ hk⟩

theorem AWAdmissible.isPiecewiseC1On {d : ℕ} {q : ℝ} {R : BoundaryRoots}
    {t : Fin (d+1) → ℂ} {C : AWFamily (d+1)} (h : AWAdmissible q R t C)
    (i : Fin (d+1)) (p : Fin i.val → ℝ) (hp : inUnitCube p) :
    TauCeti.IsPiecewiseC1On (C.γ i p) 0 1 := by
  let k (n : ℕ) := C.knots i ⟨min n (C.pieces i), Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hfirst : k 0 = 0 := C.knot_first i
  have hlast : k (C.pieces i) = 1 := by simpa [k, Fin.last] using C.knot_last i
  rw [← hfirst, ← hlast]
  apply TauCeti.IsPiecewiseC1On.trans_iterate (t := k)
  intro n hn
  have he : k n = C.knots i (⟨n, hn⟩ : Fin (C.pieces i)).castSucc := by
    simp [k, min_eq_left hn.le]
  have he' : k (n + 1) = C.knots i (⟨n, hn⟩ : Fin (C.pieces i)).succ := by
    simp [k, min_eq_left (Nat.succ_le_of_lt hn)]
  rw [he, he']
  apply TauCeti.IsPiecewiseC1On.of_contDiffOn
  rw [uIcc_of_le (C.knot_order i Fin.castSucc_lt_succ).le]
  exact (h.2.2.2.2.1 i p hp).2.2.2.1 _

private theorem awDerivative_eq_deriv_ae {r : ℕ} (C : AWFamily r)
    (i : Fin r) (p : Fin i.val → ℝ) :
    awDerivative C i p =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] deriv (C.γ i p) := by
  classical
  have hk : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Set.range (C.knots i) := by
    exact compl_mem_ae_iff.2 ((Set.finite_range (C.knots i)).countable.measure_zero volume)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc,
    ae_restrict_of_ae hk] with x hx hxk
  obtain ⟨j, hj⟩ := aw_knot_interval C i hx hxk
  unfold awDerivative
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left hj]
    have hi : Icc (C.knots i j.castSucc) (C.knots i j.succ) ∈ 𝓝 x :=
      Filter.mem_of_superset (Ioo_mem_nhds hj.1 hj.2) Ioo_subset_Icc_self
    exact derivWithin_of_mem_nhds hi
  · intro k _ hkj
    rw [ite_eq_right]
    intro hk
    rcases lt_or_gt_of_ne hkj with hlt | hgt
    · have hle : k.succ ≤ j.castSucc := by simpa using hlt
      exact (hj.1.trans_le' ((C.knot_order i).monotone hle)).not_ge hk.2.le
    · have hle : j.succ ≤ k.castSucc := by simpa using hgt
      exact (hk.1.trans_le' ((C.knot_order i).monotone hle)).not_ge hj.2.le
  · simp

theorem aw_sliceIntegral_eq_intervalIntegral {r : ℕ} (C : AWFamily r)
    (i : Fin r) (p : Fin i.val → ℝ) (f : ℂ → ℂ) :
    (∫ θ in Icc (0 : ℝ) 1, awDerivative C i p θ * f (C.γ i p θ)) =
      ∫ θ in (0 : ℝ)..1, deriv (C.γ i p) θ • f (C.γ i p θ) := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [awDerivative_eq_deriv_ae C i p] with θ hθ
  rw [hθ, smul_eq_mul]

theorem awWinding_eq_tauCeti_of_piecewise {r : ℕ} (C : AWFamily r)
    (i : Fin r) (p : Fin i.val → ℝ) (hpiece : TauCeti.IsPiecewiseC1On (C.γ i p) 0 1) {w : ℂ}
    (hw : w ∉ awTrace C i p) :
    awWinding C i p w = TauCeti.Contour.windingNumber (C.γ i p) 0 1 w := by
  have hne : ∀ θ ∈ uIcc (0 : ℝ) 1, C.γ i p θ ≠ w := by
    intro θ hθ he
    apply hw
    rw [uIcc_of_le zero_le_one] at hθ
    exact ⟨θ, hθ, he⟩
  rw [TauCeti.Contour.windingNumber_eq_integral_of_avoidance hpiece.continuousOn hne
    (TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hpiece.continuousOn hne
      hpiece.intervalIntegrable_deriv), awWinding, div_eq_inv_mul]
  congr 1
  have he := aw_sliceIntegral_eq_intervalIntegral C i p (fun z => (z - w)⁻¹)
  simpa only [div_eq_mul_inv, smul_eq_mul, mul_comm] using he

theorem AWAdmissible.winding_eq_tauCeti {d : ℕ} {q : ℝ} {R : BoundaryRoots}
    {t : Fin (d+1) → ℂ} {C : AWFamily (d+1)} (h : AWAdmissible q R t C)
    (i : Fin (d+1)) (p : Fin i.val → ℝ) (hp : inUnitCube p) {w : ℂ}
    (hw : w ∉ awTrace C i p) :
    awWinding C i p w = TauCeti.Contour.windingNumber (C.γ i p) 0 1 w :=
  awWinding_eq_tauCeti_of_piecewise C i p (h.isPiecewiseC1On i p hp) hw

set_option maxHeartbeats 450000 in
theorem sliceIntegrals_eq_of_finite_poles {d₁ d₂ : ℕ} {q₁ q₂ : ℝ} {R₁ R₂ : BoundaryRoots}
    {t₁ : Fin (d₁+1) → ℂ} {t₂ : Fin (d₂+1) → ℂ}
    {C₁ : AWFamily (d₁+1)} {C₂ : AWFamily (d₂+1)}
    (h₁ : AWAdmissible q₁ R₁ t₁ C₁) (h₂ : AWAdmissible q₂ R₂ t₂ C₂)
    (i₁ : Fin (d₁+1)) (p₁ : Fin i₁.val → ℝ) (hp₁ : inUnitCube p₁)
    (i₂ : Fin (d₂+1)) (p₂ : Fin i₂.val → ℝ) (hp₂ : inUnitCube p₂)
    {S : Finset ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f ((S : Set ℂ)ᶜ))
    (hmer : ∀ z ∈ S, MeromorphicAt f z)
    (hmiss₁ : Disjoint (awTrace C₁ i₁ p₁) (S : Set ℂ))
    (hmiss₂ : Disjoint (awTrace C₂ i₂ p₂) (S : Set ℂ))
    (hwind : ∀ z ∈ S, awWinding C₁ i₁ p₁ z = awWinding C₂ i₂ p₂ z) :
    (∫ θ in Icc (0 : ℝ) 1, awDerivative C₁ i₁ p₁ θ * f (C₁.γ i₁ p₁ θ)) =
      ∫ θ in Icc (0 : ℝ) 1, awDerivative C₂ i₂ p₂ θ * f (C₂.γ i₂ p₂ θ) := by
  rw [aw_sliceIntegral_eq_intervalIntegral C₁ i₁ p₁, aw_sliceIntegral_eq_intervalIntegral C₂ i₂ p₂]
  have hres {d : ℕ} {q : ℝ} {R : BoundaryRoots} {t : Fin (d+1) → ℂ}
      {C : AWFamily (d+1)} (h : AWAdmissible q R t C)
      (i : Fin (d+1)) (p : Fin i.val → ℝ) (hp : inUnitCube p)
      (hmiss : Disjoint (awTrace C i p) (S : Set ℂ)) :
      (∫ θ in (0 : ℝ)..1, deriv (C.γ i p) θ • f (C.γ i p θ)) =
        2 * (Real.pi : ℂ) * Complex.I *
          ∑ z ∈ S, awWinding C i p z * TauCeti.Contour.residue f z := by
    have he (z : ℂ) (hz : z ∈ S) : z ∉ awTrace C i p :=
      fun htrace => Set.disjoint_left.mp hmiss htrace hz
    have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous
      (U := Set.univ) (f := f) (S := S) isOpen_univ
      (by simpa only [← compl_eq_univ_sdiff] using hf) (fun z hz _ => hmer z hz)
      (h.isPiecewiseC1On i p hp) (fun _ _ => mem_univ _) ((h.2.2.2.2.1 i p hp).2.1)
      (fun θ hθ hz => he _ hz ⟨θ, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hθ, rfl⟩)
      (TauCeti.Contour.isNullHomologous_univ _ _ _)
    rw [hres]
    apply congrArg (fun v : ℂ => 2 * (Real.pi : ℂ) * Complex.I * v)
    exact Finset.sum_congr rfl fun z hz => by rw [h.winding_eq_tauCeti i p hp (he z hz)]
  rw [hres h₁ i₁ p₁ hp₁ hmiss₁, hres h₂ i₂ p₂ hp₂ hmiss₂]
  apply congrArg (fun v : ℂ => 2 * (Real.pi : ℂ) * Complex.I * v)
  exact Finset.sum_congr rfl fun z hz => by rw [hwind z hz]

theorem aw_curveIntegral_tendsto_of_uniformlyOn {γ : ℝ → ℂ}
    (hpc : TauCeti.IsPiecewiseC1On γ 0 1) {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ n, ContinuousOn (F n) (γ '' Icc 0 1))
    (hf : ContinuousOn f (γ '' Icc 0 1))
    (hu : TendstoUniformlyOn F f atTop (γ '' Icc 0 1)) :
    Tendsto (fun n => ∫ θ in (0 : ℝ)..1, deriv γ θ • F n (γ θ))
      atTop (𝓝 (∫ θ in (0 : ℝ)..1, deriv γ θ • f (γ θ))) := by
  let H (n : ℕ) (x : ℝ) := deriv γ x • (F n (γ x) - f (γ x))
  obtain ⟨M, hM⟩ := hpc.isBounded_image_deriv.exists_norm_le
  have hmaps : MapsTo γ (uIcc (0 : ℝ) 1) (γ '' Icc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact mapsTo_image _ _
  have hH : TendstoUniformlyOn H 0 atTop (uIcc (0 : ℝ) 1) := by
    rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := exists_pos_mul_lt hε (max M 0)
    filter_upwards [hu δ hδ] with n hn x hx
    have hx' := hn (γ x) (hmaps hx)
    rw [Pi.zero_apply, dist_zero_left]
    dsimp [H]
    rw [norm_mul]
    rw [dist_comm, dist_eq_norm] at hx'
    exact (mul_le_mul (le_max_of_le_left (hM _ ⟨x,hx,rfl⟩)) hx'.le (norm_nonneg _)
      (le_max_right _ _)).trans_lt hδ'
  have hzero := hH.tendsto_intervalIntegral_nhds_zero (μ := (volume : Measure ℝ))
  have hcont (g : ℂ → ℂ) (hg : ContinuousOn g (γ '' Icc 0 1)) :
      IntervalIntegrable (fun x => deriv γ x • g (γ x)) volume 0 1 :=
    hpc.intervalIntegrable_deriv.smul_continuousOn (hg.comp hpc.continuousOn hmaps)
  apply tendsto_iff_dist_tendsto_zero.mpr
  convert hzero.norm using 1
  · funext n
    rw [dist_eq_norm, ← intervalIntegral.integral_sub (hcont _ (hF n)) (hcont _ hf)]
    simp only [H, smul_sub]
  · simp

theorem AWAdmissible.sliceIntegral_tendsto_of_uniformlyOn {d : ℕ} {q : ℝ} {R : BoundaryRoots}
    {t : Fin (d+1) → ℂ} {C : AWFamily (d+1)} (h : AWAdmissible q R t C)
    (i : Fin (d+1)) (p : Fin i.val → ℝ) (hp : inUnitCube p)
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ n, ContinuousOn (F n) (awTrace C i p))
    (hf : ContinuousOn f (awTrace C i p))
    (hu : TendstoUniformlyOn F f atTop (awTrace C i p)) :
    Tendsto (fun n => ∫ θ in Icc (0 : ℝ) 1, awDerivative C i p θ * F n (C.γ i p θ))
      atTop (𝓝 (∫ θ in Icc (0 : ℝ) 1, awDerivative C i p θ * f (C.γ i p θ))) := by
  simp only [aw_sliceIntegral_eq_intervalIntegral C i p]
  exact aw_curveIntegral_tendsto_of_uniformlyOn (h.isPiecewiseC1On i p hp) hF hf hu

end KPZJT
