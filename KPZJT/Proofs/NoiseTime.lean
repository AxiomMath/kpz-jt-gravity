import KPZJT.Proofs.NoiseTable
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

variable {T : ℝ} {r s : U} {f g : U → H T}

def integralW (k : ℕ) (r : U) (f : U → H T) : H T := limUnder atTop (approx k r f)

theorem approx_cross {ι : Type*} {p : Filter ι} [p.IsCountablyGenerated]
    {a b : ι → ℕ} (ha : Tendsto a p atTop) (hb : Tendsto b p atTop)
    (hT : 0 ≤ T) (k l : ℕ) (hf : Continuous f) (hg : Continuous g)
    (hf' : Timed r f) (hg' : Timed s g) :
    Tendsto (fun i => inner ℝ (approx k r f (a i)) (approx l s g (b i))) p
      (𝓝 ((if k = l then T else 0) *
        ∫ x in (0:ℝ)..min (r:ℝ) s, inner ℝ (f (clamp x)) (g (clamp x)))) := by
  simp_rw [approx_inner hT k l hf' hg']
  exact (table_limit ha hb r s hf hg).const_mul _

theorem approx_cauchy (hT : 0 ≤ T) (k : ℕ) (hf : Continuous f) (hf' : Timed r f) :
    CauchySeq (approx k r f) := by
  let u := approx k r f
  let A := (if k = k then T else 0) *
    ∫ x in (0:ℝ)..min (r:ℝ) r, inner ℝ (f (clamp x)) (f (clamp x))
  have h1 : Tendsto (@Prod.fst ℕ ℕ) atTop atTop := by rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have h2 : Tendsto (@Prod.snd ℕ ℕ) atTop atTop := by rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  have h3 := approx_cross h1 h1 hT k k hf hf hf' hf'
  have h4 := approx_cross h1 h2 hT k k hf hf hf' hf'
  have h5 := approx_cross h2 h2 hT k k hf hf hf' hf'
  have h : Tendsto (fun i : ℕ × ℕ => ‖u i.1 - u i.2‖^2) atTop (𝓝 (A-2*A+A)) := by
    simp_rw [norm_sub_sq_real,← real_inner_self_eq_norm_sq]
    exact (h3.sub (h4.const_mul 2)).add h5
  rw [show A-2*A+A=0 by ring] at h
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,dist_eq_norm_sub,u] using h.sqrt

theorem approx_limit (hT : 0 ≤ T) (k : ℕ) (hf : Continuous f) (hf' : Timed r f) :
    Tendsto (approx k r f) atTop (𝓝 (integralW k r f)) := by
  obtain ⟨X,h⟩ := cauchySeq_tendsto_of_complete (approx_cauchy hT k hf hf')
  rw [integralW,h.limUnder_eq]
  exact h

theorem integralW_inner (hT : 0 ≤ T) (k l : ℕ) (hf : Continuous f) (hg : Continuous g)
    (hf' : Timed r f) (hg' : Timed s g) :
    inner ℝ (integralW k r f) (integralW l s g) =
      (if k = l then T else 0) *
        ∫ x in (0:ℝ)..min (r:ℝ) s, inner ℝ (f (clamp x)) (g (clamp x)) :=
  tendsto_nhds_unique ((approx_limit hT k hf hf').inner (approx_limit hT l hg hg'))
    (approx_cross tendsto_id tendsto_id hT k l hf hg hf' hg')

theorem integralW_norm (hT : 0 ≤ T) (k : ℕ) (hf : Continuous f) (hf' : Timed r f) :
    ‖integralW k r f‖^2 = T * ∫ x in (0:ℝ)..(r:ℝ), ‖f (clamp x)‖^2 := by
  simpa only [ite_true,min_self,real_inner_self_eq_norm_sq] using integralW_inner hT k k hf hf hf' hf'

def pairW (k : ℕ) (r : U) (f : U → D T) : D T :=
  (boost • integralW k r (fun s => (f s).1),integralW k r (fun s => (f s).2))

def PairTimed (r : U) (f : U → D T) := ∀ s, s ≤ r → f s ∈ chaos T s

theorem PairTimed.fst {f : U → D T} (h : PairTimed r f) : Timed r (fun s => (f s).1) :=
  fun s hs => (chaos_adapt (h s hs)).1

theorem PairTimed.snd {f : U → D T} (h : PairTimed r f) : Timed r (fun s => (f s).2) :=
  fun s hs => (chaos_adapt (h s hs)).2

theorem pairW_mem (hT : 0 ≤ T) (k : ℕ) {f : U → D T} (hf : Continuous f)
    (hf' : PairTimed r f) : pairW k r f ∈ chaos T r := by
  have h1 := approx_limit hT k hf.fst hf'.fst
  have h2 := approx_limit hT k hf.snd hf'.snd
  apply (chaos_closed T r).mem_of_tendsto ((h1.const_smul boost).prodMk_nhds h2)
  filter_upwards with n
  have hs : ∑ j ∈ Finset.range n, kick k (grid r n j) (grid r n (j+1)) (f (grid r n j)) ∈
      chaos T r := by
    apply Submodule.sum_mem
    intro j hj
    have h := Finset.mem_range.mp hj
    exact chaos_mono T (grid_le r h) (chaos_kick (hf' _ (grid_le r h.le)) k (grid_next ..))
  change (boost • _,_) ∈ chaos T r
  convert hs using 1
  apply Prod.ext <;> simp [kick,Prod.fst_sum,Prod.snd_sum,approx,Finset.smul_sum]

end KPZJT.Robin
