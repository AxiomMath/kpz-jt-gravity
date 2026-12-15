import KPZJT.Proofs.TestCalculus

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KPZJT.FK

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def V (ℓ : E →L[ℝ] ℝ) (x : E) := Real.exp (-ℓ x)

def W (ℓ : E →L[ℝ] ℝ) (x : E) := Real.exp (-ℓ x / 2)

@[fun_prop] theorem smoothV (ℓ : E →L[ℝ] ℝ) : ContDiff ℝ ∞ (V ℓ) := by
  unfold V; fun_prop

@[fun_prop] theorem smoothW (ℓ : E →L[ℝ] ℝ) : ContDiff ℝ ∞ (W ℓ) := by
  unfold W; fun_prop

theorem W_sq (ℓ : E →L[ℝ] ℝ) (x : E) : W ℓ x * W ℓ x = V ℓ x := by
  rw [W, ← Real.exp_add, add_halves]; rfl

theorem V_add (ℓ : E →L[ℝ] ℝ) (x z : E) : V ℓ (x+z) = V ℓ x * V ℓ z := by
  simp [V, map_add, Real.exp_add, mul_comm]

def survival (ℓ : E →L[ℝ] ℝ) (a : ℝ) (x : E) := Real.exp (-a * V ℓ x)

theorem smooth_survival (ℓ : E →L[ℝ] ℝ) (a : ℝ) : ContDiff ℝ ∞ (survival ℓ a) := by
  unfold survival V; fun_prop

theorem survival_bound (ℓ : E →L[ℝ] ℝ) {a : ℝ} (ha : 0 ≤ a) (x : E) :
    ‖survival ℓ a x‖ ≤ 1 := by
  rw [survival, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (Real.exp_pos _).le

def Test.move (f : Test E) (ℓ : E →L[ℝ] ℝ) (a : ℝ) (z : E) : Test E :=
  (f.shift z).times (survival ℓ a) (smooth_survival ℓ a)

theorem Test.move_apply (f : Test E) (ℓ : E →L[ℝ] ℝ) (a : ℝ) (z x : E) :
    f.move ℓ a z x = (survival ℓ a x : ℂ) * f (x+z) := rfl

theorem Test.support_family {A : Type*} [TopologicalSpace A] (f : Test E)
    {z : A → E} (hz : Continuous z) {K : Set A} (hK : IsCompact K) :
    ∃ S : Set E, IsCompact S ∧ ∀ a ∈ K, ∀ x ∉ S, f (x+z a) = 0 := by
  let D := (tsupport f.fn) ×ˢ K
  let B := fun p : E × A => p.1 - z p.2
  refine ⟨B '' D, (IsCompact.prod f.support hK).image (show Continuous B by unfold B; fun_prop), ?_⟩
  intro a ha x hx
  by_contra hn
  exact hx ⟨(x+z a,a), ⟨subset_tsupport _ hn, ha⟩, add_sub_cancel_right ..⟩

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

def translate (z : E) : SpectralL2 E →ₗᵢ[ℂ] SpectralL2 E :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_add_right volume z)

omit [NormedSpace ℝ E] in
theorem translate_ae (z : E) (f : SpectralL2 E) :
    translate z f =ᵐ[volume] fun x => f (x+z) :=
  Lp.coeFn_compMeasurePreserving _ (measurePreserving_add_right _ _)

theorem kill_memLp (ℓ : E →L[ℝ] ℝ) (a : ℝ) (f : SpectralL2 E) :
    MemLp (fun x => (survival ℓ (max a 0) x : ℂ) * f x) 2 volume := by
  apply (Lp.memLp f).norm.mono' ((Complex.continuous_ofReal.comp
    (smooth_survival ℓ _).continuous).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  filter_upwards with x
  rw [Pi.mul_apply, Function.comp_apply, norm_mul, Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) (survival_bound ℓ (le_max_right _ _) x)

def kill (ℓ : E →L[ℝ] ℝ) (a : ℝ) : SpectralL2 E →L[ℂ] SpectralL2 E := by
  let k (f : SpectralL2 E) (x : E) := (survival ℓ (max a 0) x : ℂ) * f x
  have hb (f : SpectralL2 E) (x : E) : ‖k f x‖ ≤ ‖f x‖ := by
    unfold k
    rw [norm_mul, Complex.norm_real]
    exact mul_le_of_le_one_left (norm_nonneg _) (survival_bound ℓ (le_max_right _ _) x)
  have hi (f : SpectralL2 E) : MemLp (k f) 2 volume :=
    (Lp.memLp f).norm.mono' ((Complex.continuous_ofReal.comp
      (smooth_survival ℓ _).continuous).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable f)) (ae_of_all _ (hb f))
  let A : SpectralL2 E →ₗ[ℂ] SpectralL2 E :=
    { toFun f := (hi f).toLp _
      map_add' f g := by
        apply Lp.ext
        filter_upwards [(hi (f+g)).coeFn_toLp, Lp.coeFn_add ((hi f).toLp _) ((hi g).toLp _),
          (hi f).coeFn_toLp, (hi g).coeFn_toLp, Lp.coeFn_add f g] with x h₁ h₂ h₃ h₄ h₅
        simp only [h₁,h₂,Pi.add_apply,h₃,h₄,k,h₅,mul_add]
      map_smul' c f := by
        apply Lp.ext
        filter_upwards [(hi (c • f)).coeFn_toLp, Lp.coeFn_smul c ((hi f).toLp _),
          (hi f).coeFn_toLp, Lp.coeFn_smul c f] with x h₁ h₂ h₃ h₄
        simp only [RingHom.id_apply,h₁,h₂,Pi.smul_apply,h₃,k,h₄,smul_eq_mul,mul_left_comm] }
  refine A.mkContinuous 1 fun f => ?_
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(hi f).coeFn_toLp] with x hx
  exact (congrArg norm hx).le.trans (hb f x)

theorem kill_ae (ℓ : E →L[ℝ] ℝ) {a : ℝ} (ha : 0 ≤ a) (f : SpectralL2 E) :
    kill ℓ a f =ᵐ[volume] fun x => (survival ℓ a x : ℂ) * f x := by
  have h : kill ℓ a f =ᵐ[volume] fun x => (survival ℓ (max a 0) x : ℂ) * f x := by
    exact (kill_memLp ℓ a f).coeFn_toLp
  rwa [max_eq_left ha] at h

def move (ℓ : E →L[ℝ] ℝ) (a : ℝ) (z : E) : SpectralL2 E →L[ℂ] SpectralL2 E :=
  (kill ℓ a).comp (translate z).toContinuousLinearMap

theorem move_norm (ℓ : E →L[ℝ] ℝ) (a : ℝ) (z : E) (f : SpectralL2 E) :
    ‖move ℓ a z f‖ ≤ ‖f‖ := by
  have h (g : SpectralL2 E) : ‖kill ℓ a g‖ ≤ ‖g‖ := by
    have he : kill ℓ a g =ᵐ[volume] fun x => (survival ℓ (max a 0) x : ℂ) * g x := by
      exact (kill_memLp ℓ a g).coeFn_toLp
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [he] with x hx
    rw [hx, norm_mul, Complex.norm_real]
    exact mul_le_of_le_one_left (norm_nonneg _) (survival_bound ℓ (le_max_right _ _) x)
  exact (h (translate z f)).trans_eq ((translate z).norm_map _)

theorem move_ae (ℓ : E →L[ℝ] ℝ) {a : ℝ} (ha : 0 ≤ a) (z : E) (f : SpectralL2 E) :
    move ℓ a z f =ᵐ[volume] fun x => (survival ℓ a x : ℂ) * f (x+z) :=
  (kill_ae ℓ ha (translate z f)).trans
    (EventuallyEq.rfl.mul (translate_ae z f))

theorem move_test (ℓ : E →L[ℝ] ℝ) {a : ℝ} (ha : 0 ≤ a) (z : E) (f : Test E) :
    move ℓ a z f.vec = (f.move ℓ a z).vec := by
  apply Lp.ext
  filter_upwards [move_ae ℓ ha z f.vec, (f.move ℓ a z).vec_ae,
    (measurePreserving_add_right volume z).quasiMeasurePreserving.ae
      (show ∀ᵐ y, f.vec y = f y from f.vec_ae)] with x hx hy hz
  rw [hx, hy, hz]; rfl

theorem move_comp (ℓ : E →L[ℝ] ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (z y : E) (f : SpectralL2 E) :
    move ℓ a z (move ℓ b y f) = move ℓ (a + V ℓ z*b) (z+y) f := by
  apply Lp.ext
  have hab := add_nonneg ha (mul_nonneg (show 0 ≤ V ℓ z from (Real.exp_pos _).le) hb)
  filter_upwards [move_ae ℓ ha z (move ℓ b y f), move_ae ℓ hab (z+y) f,
    (measurePreserving_add_right volume z).quasiMeasurePreserving.ae (move_ae ℓ hb y f)]
    with x hx hy hz
  change move ℓ b y f (x+z) = _ at hz
  rw [hx, hy, hz, ← mul_assoc, ← Complex.ofReal_mul, survival, survival,
    ← Real.exp_add, survival, V_add, add_assoc]
  congr 3
  ring

end KPZJT.FK
