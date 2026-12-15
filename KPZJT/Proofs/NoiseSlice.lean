import KPZJT.Proofs.NoiseTranspose
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


variable {T R S s t u : ℝ} {X Y : RV}

theorem Cyl.induct {P : RV → Prop} (hx : Cyl X) (zero : P 0)
    (coord : ∀ p, P (W p)) (add : ∀ X Y, Cyl X → Cyl Y → P X → P Y → P (X+Y))
    (scale : ∀ c : ℝ, ∀ X, Cyl X → P X → P (c • X)) : P X := by
  classical
  obtain ⟨I,A,he⟩ := hx.linear
  let c (i : I) := A (Pi.single i 1)
  have he' : X = ∑ i : I, c i • W i.val := by
    funext ω
    rw [he,Finset.sum_apply]
    have h' (i : I) : c i * W i.val ω = A (Pi.single i (W i.val ω)) := by
      rw [mul_comm,← smul_eq_mul,show c i = A (Pi.single i 1) from rfl,← map_smul]
      congr 1
      ext j
      by_cases h : j = i <;> simp [h]
    simp only [Pi.smul_apply,smul_eq_mul,h',← map_sum,Finset.univ_sum_single]
    rfl
  rw [he']
  suffices h : ∀ s : Finset I, P (∑ i ∈ s, c i • W i.val) from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add _ _ ((Cyl.coord _).smul _) (Cyl.sum _ _ fun j _ => (Cyl.coord _).smul _)
      (scale _ _ (Cyl.coord _) (coord _)) ih

theorem Cyl.split (hx : Cyl X) (ω η : Ω) : X (ω+η) = X ω + X η := by
  obtain ⟨S,A,h⟩ := hx.linear
  rw [h,h,h,← map_add]
  rfl

theorem cov_lift {g : Ω → Ω} {Z : RV}
    (hg : ∀ p, Cyl (W p ∘ g)) (hy : MemLp Y 2 (noiseLaw T)) (hz : MemLp Z 2 (noiseLaw R))
    (he : ∀ p, cov[W p,Y;noiseLaw T] = cov[W p ∘ g,Z;noiseLaw R])
    (hx : Cyl X) : cov[X,Y;noiseLaw T] = cov[X ∘ g,Z;noiseLaw R] := by
  apply hx.induct
  · change cov[0,Y;noiseLaw T] = cov[0,Z;noiseLaw R]
    simp
  · exact he
  · intro A B ha hb ea eb
    change cov[A+B,Y;noiseLaw T] = cov[A ∘ g + B ∘ g,Z;noiseLaw R]
    rw [covariance_add_left (ha.linear.mem _) (hb.linear.mem _) hy,
      covariance_add_left ((ha.comp hg).linear.mem _) ((hb.comp hg).linear.mem _) hz,ea,eb]
  intro c A _ ea
  change cov[c • A,Y;noiseLaw T] = cov[c • (A ∘ g),Z;noiseLaw R]
  rw [covariance_smul_left,covariance_smul_left,ea]

def insertBlock (T s R : ℝ) (ω : Ω) : Ω := fun k =>
  ⟨fun x => ω k (posTime R (T*x-s)),(ω k).continuous.comp
    (continuous_projIcc.comp (by fun_prop))⟩

def reverseBlock (T t R : ℝ) (ω : Ω) : Ω := fun k =>
  ⟨fun x => ω k 1 - ω k (posTime R (t-T*x)), continuous_const.sub ((ω k).continuous.comp
    (continuous_projIcc.comp (by fun_prop)))⟩

theorem insert_cyl (T s R : ℝ) (p : Coord) : Cyl (W p ∘ insertBlock T s R) :=
  Cyl.coord (p.1,posTime R (T*p.2-s))

theorem reverse_cyl (T t R : ℝ) (p : Coord) : Cyl (W p ∘ reverseBlock T t R) :=
  (Cyl.coord (p.1,1)).sub (Cyl.coord (p.1,posTime R (t-T*p.2)))

theorem block_meas {g : Ω → Ω} (hg : ∀ p, Cyl (W p ∘ g)) : Measurable g :=
  Measurable.of_eval fun k => ContinuousMap.measurable_iff_eval.mpr fun s => (hg (k,s)).linear.meas

theorem physical_clip (hT : 0 < T) (s : ℝ) :
    T*(posTime T s:ℝ) = max 0 (min T s) := by
  change T * max 0 (min 1 (s/T)) = _
  rw [mul_max_of_nonneg _ _ hT.le,mul_min_of_nonneg _ _ hT.le,mul_zero,mul_one,
    mul_div_cancel₀ _ hT.ne']

theorem cov_point (hT : 0 < T) (p : Coord) (k : ℕ) (hu : u ∈ Icc 0 T) :
    cov[W p,W (k,posTime T u);noiseLaw T] =
      if p.1 = k then min (T*p.2) u else 0 := by
  simp only [cov_W,Real.coe_toNNReal _ hT.le,posTime_val hT hu,mul_min_of_nonneg _ _ hT.le,
    mul_div_cancel₀ _ hT.ne']

theorem cov_step (hT : 0 < T) (p : Coord) (k : ℕ) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    cov[W p,inc k (posTime T s) (posTime T t);noiseLaw T] =
      if p.1 = k then min (T*p.2) t - min (T*p.2) s else 0 := by
  change cov[W p,W (k,posTime T t)-W (k,posTime T s);noiseLaw T] = _
  rw [covariance_sub_right (W_mem ..) (W_mem ..) (W_mem ..),cov_point hT _ _ ht,cov_point hT _ _ hs]
  split <;> simp

end KPZJT.Robin
