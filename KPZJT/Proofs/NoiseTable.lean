import KPZJT.Proofs.NoiseGrid
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

variable {T : ℝ} {r s t : U} {f g : U → H T}

abbrev Table (T : ℝ) := Lp (H T) 2 (volume : Measure ℝ)

def block (r : U) (n j : ℕ) (X : H T) : Table T :=
  indicatorConstLp 2 (s := cell r n j) measurableSet_Ioc (by rw [cell,Real.volume_Ioc];simp) X

theorem block_ae (r : U) (n j : ℕ) (X : H T) :
    block r n j X =ᵐ[volume] (cell r n j).indicator (fun _ => X) := indicatorConstLp_coeFn

def table (r : U) (f : U → H T) (n : ℕ) : Table T :=
  ∑ j ∈ Finset.range n, block r n j (f (grid r n j))

theorem table_ae (r : U) (f : U → H T) (n : ℕ) : table r f n =ᵐ[volume] sample r f n := by
  apply (Lp.coeFn_finsetSum (Finset.range n) (fun j => block r n j (f (grid r n j)))).trans
  filter_upwards [ae_all_iff.mpr (fun j => block_ae r n j (f (grid r n j)))] with x hx
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hx i

def Timed (r : U) (f : U → H T) := ∀ s, s ≤ r → Adapt s (f s)

def approx (k : ℕ) (r : U) (f : U → H T) (n : ℕ) : H T :=
  ∑ j ∈ Finset.range n, tick k (grid r n j) (grid r n (j+1)) (f (grid r n j))

theorem tick_block (hT : 0 ≤ T) {X Y : H T} (k l : ℕ) (n m i j : ℕ)
    (hx : Adapt (grid r n i) X) (hy : Adapt (grid s m j) Y) :
    inner ℝ (tick k (grid r n i) (grid r n (i+1)) X) (tick l (grid s m j) (grid s m (j+1)) Y) =
      (if k = l then T else 0) * inner ℝ (block r n i X) (block s m j Y) := by
  erw [tick_inner hT k l hx hy (grid_next ..) (grid_next ..),block,block,
    L2.inner_indicatorConstLp_indicatorConstLp (𝕜 := ℝ) (μ := (volume : Measure ℝ))
      (s := cell r n i) (t := cell s m j) measurableSet_Ioc measurableSet_Ioc
      (by rw [cell,Real.volume_Ioc];simp) (by rw [cell,Real.volume_Ioc];simp) X Y,cell,cell,Ioc_inter_Ioc,Real.volume_real_Ioc,
    overlap,smul_eq_mul]
  split <;> ring

theorem approx_inner (hT : 0 ≤ T) (k l : ℕ) (hf : Timed r f) (hg : Timed s g) (n m : ℕ) :
    inner ℝ (approx k r f n) (approx l s g m) =
      (if k = l then T else 0) * inner ℝ (table r f n) (table s g m) := by
  rw [approx,approx,table,table,inner_sum,inner_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [sum_inner,sum_inner,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => tick_block hT k l _ _ _ _
    (hf _ (grid_le r (Finset.mem_range.mp hi).le)) (hg _ (grid_le s (Finset.mem_range.mp hj).le))

theorem table_inner (f g : U → H T) (r s : U) (n m : ℕ) :
    inner ℝ (table r f n) (table s g m) =
      ∫ x, inner ℝ (sample r f n x) (sample s g m x) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [table_ae r f n,table_ae s g m] with x hx hy
  rw [hx,hy]

theorem table_limit {ι : Type*} {p : Filter ι} [p.IsCountablyGenerated]
    {a b : ι → ℕ} (ha : Tendsto a p atTop) (hb : Tendsto b p atTop)
    (r s : U) (hf : Continuous f) (hg : Continuous g) :
    Tendsto (fun i => inner ℝ (table r f (a i)) (table s g (b i))) p
      (𝓝 (∫ x in (0:ℝ)..min (r:ℝ) s, inner ℝ (f (clamp x)) (g (clamp x)))) := by
  let F : C(U,H T) := ⟨f,hf⟩
  let G : C(U,H T) := ⟨g,hg⟩
  let A := cut r ∩ cut s
  have hA : A = Ioc 0 (min (r:ℝ) s) := by simp [A,cut,Ioc_inter_Ioc]
  have hmeas : MeasurableSet A := hA ▸ measurableSet_Ioc
  have hi : Integrable (A.indicator (fun _ => ‖F‖*‖G‖)) volume := by
    rw [integrable_indicator_iff hmeas,hA]
    exact integrableOn_const (by rw [Real.volume_Ioc];simp)
  rw [intervalIntegral.integral_of_le (le_min r.property.1 s.property.1),← hA,
    ← integral_indicator hmeas]
  simp_rw [table_inner]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · exact Eventually.of_forall fun i =>
      ((Lp.stronglyMeasurable (table r f (a i))).aestronglyMeasurable.congr (table_ae r f (a i))).inner
        ((Lp.stronglyMeasurable (table s g (b i))).aestronglyMeasurable.congr (table_ae s g (b i)))
  · refine Eventually.of_forall fun i => ae_of_all _ fun x => ?_
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      exact (norm_inner_le_norm ..).trans (mul_le_mul (sample_bound r F _ _) (sample_bound s G _ _)
        (norm_nonneg _) (norm_nonneg _))
    rw [indicator_of_notMem hx]
    by_cases hr : x ∈ cut r
    · simp [sample_off g _ (show x ∉ cut s from fun hs => hx ⟨hr,hs⟩)]
    simp [sample_off f _ hr]
  refine ae_of_all _ fun x => ?_
  have h := ((sample_limit r hf x).comp ha).inner (𝕜 := ℝ) ((sample_limit s hg x).comp hb)
  by_cases hr : x ∈ cut r <;> by_cases hs : x ∈ cut s <;>
    simpa [A,hr,hs,Function.comp_def] using h

end KPZJT.Robin
