import KPZJT.Proofs.StationThermal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem cint {A : Type*} [TopologicalSpace A] [FirstCountableTopology A] [LocallyCompactSpace A]
    {f : A → U → E} (h : Continuous (Function.uncurry f)) :
    Continuous (fun x => ∫ y, f x y) := by
  simpa only [setIntegral_univ] using
    continuous_parametric_integral_of_continuous h isCompact_univ (μ := volume)

theorem uswap {f : U → U → E} (h : Continuous (Function.uncurry f)) :
    (∫ x, ∫ y, f x y) = ∫ y, ∫ x, f x y :=
  integral_integral_swap (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem inner_int {F : U → E} (h : Continuous F) (x : E) :
    inner ℝ (∫ y, F y) x = ∫ y, inner ℝ (F y) x := by
  rw [real_inner_comm,← integral_inner (intU h)]
  exact integral_congr_ae (ae_of_all _ fun y => real_inner_comm ..)

theorem covariance_cont {X : U → E} {Y : U → U → E} (hY : Continuous (Function.uncurry Y))
    (h : ∀ x y, inner ℝ (X x) (X y) = T * ∫ s, inner ℝ (Y x s) (Y y s)) :
    Continuous X := by
  rw [continuous_iff_continuousAt]
  intro x
  have h1 : Continuous (fun y => ‖X y-X x‖^2) := by
    simp_rw [norm_sub_sq_real,← real_inner_self_eq_norm_sq,h]
    refine ((continuous_const.mul (cint ?_)).sub
      (continuous_const.mul (continuous_const.mul (cint ?_)))).add continuous_const
    · exact hY.inner hY
    exact hY.inner (hY.comp (continuous_const.prodMk continuous_snd))
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _),sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),Real.sqrt_zero]
    using (h1.tendsto x).sqrt

theorem covariance_int {X : U → E} {Y : U → U → E} (hY : Continuous (Function.uncurry Y))
    (h : ∀ x y, inner ℝ (X x) (X y) = T * ∫ s, inner ℝ (Y x s) (Y y s)) :
    ‖∫ x, X x‖^2 = T * ∫ s, ‖∫ x, Y x s‖^2 := by
  have hX := covariance_cont hY h
  have hZ : Continuous (fun s => ∫ x, Y x s) := cint (hY.comp continuous_swap)
  have hy (s : U) : Continuous (fun x => Y x s) := hY.comp (continuous_id.prodMk continuous_const)
  have he (x : U) : inner ℝ (X x) (∫ y, X y) =
      T * ∫ s, inner ℝ (Y x s) (∫ y, Y y s) := by
    rw [← integral_inner (intU hX)]
    simp_rw [h,integral_const_mul,← integral_inner (intU (hy _))]
    exact congrArg (T * ·) (uswap ((hY.comp (continuous_const.prodMk continuous_snd)).inner hY))
  simp_rw [← real_inner_self_eq_norm_sq,inner_int hX,he,integral_const_mul,inner_int (hy _)]
  exact congrArg (T * ·) (uswap (hY.inner (hZ.comp continuous_snd)))

theorem part_le {X : ℕ → E} {u : E} (hx : HasSum X u)
    (ho : ∀ i j, i ≠ j → inner ℝ (X i) (X j) = 0) (I : Finset ℕ) :
    ‖∑ i ∈ I, X i‖ ≤ ‖u‖ := by
  have he (J : Finset ℕ) : ‖∑ i ∈ J, X i‖^2 = ∑ i ∈ J, ‖X i‖^2 := by
    rw [← real_inner_self_eq_norm_sq,sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum,Finset.sum_eq_single_of_mem i hi (fun j _ hji => ho i j hji.symm),
      real_inner_self_eq_norm_sq]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  refine ge_of_tendsto (hx.norm.pow 2) ?_
  filter_upwards [eventually_ge_atTop I] with J hj
  rw [he,he]
  exact Finset.sum_le_sum_of_subset_of_nonneg hj fun _ _ _ => sq_nonneg _



theorem integrated_series {X : ℕ → U → E} {Y : ℕ → U → U → E} {W : U → E} {e : U → ℝ}
    (hY : ∀ k, Continuous (Function.uncurry (Y k))) (hW : Continuous W)
    (hx : ∀ x, HasSum (fun k => X k x) (W x))
    (h : ∀ k l x y, inner ℝ (X k x) (X l y) =
      (if k = l then T else 0) * ∫ s, inner ℝ (Y k x s) (Y l y s))
    (he : Integrable e)
    (hs : ∀ s, HasSum (fun k => ‖∫ x, Y k x s‖^2) (e s)) :
    ‖∫ x, W x‖^2 = T * ∫ s, e s := by
  have hh (k x y) : inner ℝ (X k x) (X k y) = T * ∫ s, inner ℝ (Y k x s) (Y k y s) := by
    rw [h,ite_eq_left rfl]
  have ho (k l) (hne : k ≠ l) (x y : U) : inner ℝ (X k x) (X l y) = 0 := by
    rw [h,ite_eq_right hne,zero_mul]
  have hc (k) := covariance_cont (hY k) (hh k)
  let A k := ∫ x, X k x
  have ha (k l) (hne : k ≠ l) : inner ℝ (A k) (A l) = 0 := by
    simp_rw [A,inner_int (hc k),← integral_inner (intU (hc l)),ho _ _ hne,integral_zero]
  have ht : Tendsto (fun n => ∑ k ∈ Finset.range n, A k) atTop (𝓝 (∫ x, W x)) := by
    have ct (n : ℕ) : Continuous (fun x => ∑ k ∈ Finset.range n, X k x) :=
      continuous_finsetSum _ (fun k _ => hc k)
    have hv := tendsto_integral_of_dominated_convergence (μ := volume) (f := W)
      (fun x => ‖W x‖) (fun n => (ct n).aestronglyMeasurable) (intU hW.norm)
      (fun n => ae_of_all _ fun x => part_le (hx x) (fun k l hne => ho k l hne x x) _)
      (ae_of_all _ fun x => (hx x).tendsto_sum_nat)
    simp_rw [integral_finsetSum _ (fun k _ => intU (hc k))] at hv
    exact hv
  have hj (k) : Continuous (fun s => ‖∫ x, Y k x s‖^2) :=
    (cint (f := fun s x => Y k x s) ((hY k).comp continuous_swap)).norm.pow 2
  have hi := hasSum_integral_of_dominated_convergence (fun k s => ‖∫ x, Y k x s‖^2)
    (fun k => (hj k).aestronglyMeasurable)
    (fun k => ae_of_all _ fun s => (Real.norm_of_nonneg (sq_nonneg _)).le)
    (ae_of_all _ fun s => (hs s).summable)
    (he.congr (ae_of_all _ fun s => (hs s).tsum_eq.symm)) (ae_of_all _ hs)
  refine tendsto_nhds_unique (ht.norm.pow 2) ?_
  have hp (J : Finset ℕ) : ‖∑ k ∈ J, A k‖^2 = ∑ k ∈ J, T * ∫ s, ‖∫ x, Y k x s‖^2 := by
    rw [← real_inner_self_eq_norm_sq,sum_inner]
    refine Finset.sum_congr rfl fun i hI => ?_
    rw [inner_sum,Finset.sum_eq_single_of_mem i hI (fun j _ hji => ha i j hji.symm),
      real_inner_self_eq_norm_sq]
    exact covariance_int (hY i) (hh i)
  simp_rw [hp]
  exact (hi.mul_left T).tendsto_sum_nat

end Station
end KPZJT.Robin
