import KPZJT.Proofs.AmplitudeBridge

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff ENNReal ComplexConjugate InnerProductSpace LinearPMap NNReal Topology
namespace KPZJT.FK

structure Test (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  fn : E → ℂ
  smooth : ContDiff ℝ ∞ fn
  support : HasCompactSupport fn

namespace Test

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

instance : CoeFun (Test E) fun _ => E → ℂ := ⟨Test.fn⟩

theorem continuous (f : Test E) : Continuous f.fn := f.smooth.continuous

theorem differentiable (f : Test E) : Differentiable ℝ f.fn := f.smooth.differentiable (by simp)

def D (f : Test E) (e : E) : Test E where
  fn x := fderiv ℝ f.fn x e
  smooth := (f.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  support := (f.support.fderiv ℝ).comp_left (g := fun A : E →L[ℝ] ℂ => A e) rfl

def times (f : Test E) (g : E → ℝ) (hg : ContDiff ℝ ∞ g) : Test E where
  fn x := (g x : ℂ) * f x
  smooth := (Complex.ofRealCLM.contDiff.comp hg).mul f.smooth
  support := f.support.mul_left

def shift (f : Test E) (z : E) : Test E where
  fn x := f (x+z)
  smooth := f.smooth.comp (contDiff_id.add contDiff_const)
  support := f.support.comp_homeomorph (Homeomorph.addRight z)

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

def vec (f : Test E) : SpectralL2 E := compactL2 f.fn f.continuous f.support

theorem vec_ae (f : Test E) : f.vec =ᵐ[volume] f.fn :=
  (f.continuous.memLp_of_hasCompactSupport f.support).coeFn_toLp

theorem inner_vec (f g : Test E) :
    ⟪f.vec, g.vec⟫_ℂ = ∫ x, conj (f x) * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.vec_ae, g.vec_ae] with x hx hy
  rw [hx, hy, RCLike.inner_apply']

theorem inner_times (f g : Test E) (w : E → ℝ) (hw : ContDiff ℝ ∞ w) :
    ⟪f.vec, (g.times w hw).vec⟫_ℂ = ⟪(f.times w hw).vec, g.vec⟫_ℂ := by
  rw [inner_vec, inner_vec]
  simp only [times, map_mul, Complex.conj_ofReal, mul_assoc, mul_left_comm]

variable [FiniteDimensional ℝ E]

theorem vec_dense : DenseRange (vec (E := E)) := by
  apply (Lp.dense_hasCompactSupport_contDiff (μ := (volume : Measure E)) (F := ℂ)
    (by simp : (2 : ℝ≥0∞) ≠ ⊤)).mono
  rintro x ⟨f, hxf, hs, hc⟩
  exact ⟨⟨f,hc,hs⟩, Lp.ext ((vec_ae ⟨f,hc,hs⟩).trans hxf.symm)⟩

theorem inner_D (f g : Test E) (e : E) :
    ⟪f.vec, (g.D e).vec⟫_ℂ = -⟪(f.D e).vec, g.vec⟫_ℂ := by
  rw [inner_vec, inner_vec]
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ).bilinearComp
    (Complex.conjCLE : ℂ →L[ℝ] ℂ) (ContinuousLinearMap.id ℝ ℂ)
  apply integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := B) (f := f.fn) (g := g.fn) (v := e)
  · exact ((Complex.conjCLE.continuous.comp (f.D e).continuous).mul
      g.continuous).integrable_of_hasCompactSupport g.support.mul_left
  · exact ((Complex.conjCLE.continuous.comp f.continuous).mul
      (g.D e).continuous).integrable_of_hasCompactSupport (g.D e).support.mul_left
  · exact ((Complex.conjCLE.continuous.comp f.continuous).mul
      g.continuous).integrable_of_hasCompactSupport g.support.mul_left
  · exact fun x _ => f.differentiable x
  · exact fun x _ => g.differentiable x

variable (dirs : Fin n → E) (w : E → ℝ) (hw : ContDiff ℝ ∞ w)

def slots (f : Test E) : Fin (n+1) → SpectralL2 E :=
  Fin.lastCases (f.times w hw).vec (fun i => (f.D (dirs i)).vec)

def domainLift (f : Test E) : schrodingerFormDomain dirs w hw.continuous := by
  refine ⟨WithLp.toLp 2 (f.vec, WithLp.toLp 2 (slots dirs w hw f)), ?_⟩
  rw [schrodingerFormDomain.eq_def]
  intro φ hφ hs
  let g : Test E := ⟨φ,hφ,hs⟩
  constructor
  · intro i
    change ⟪g.vec, slots dirs w hw f i.castSucc⟫_ℂ = -⟪(g.D (dirs i)).vec, f.vec⟫_ℂ
    rw [slots, Fin.lastCases_castSucc, inner_D]
  · change ⟪g.vec, slots dirs w hw f (Fin.last n)⟫_ℂ = ⟪(g.times w hw).vec, f.vec⟫_ℂ
    rw [slots, Fin.lastCases_last, inner_times]

def ham (f : Test E) : SpectralL2 E :=
  ((f.times w hw).times w hw).vec - ∑ i, ((f.D (dirs i)).D (dirs i)).vec

omit [FiniteDimensional ℝ E] in
theorem domainPair (v : schrodingerFormDomain dirs w hw.continuous) (f : Test E) :
    (∀ i, ⟪f.vec, v.val.snd i.castSucc⟫_ℂ = -⟪(f.D (dirs i)).vec, v.val.fst⟫_ℂ) ∧
    ⟪f.vec, v.val.snd (Fin.last n)⟫_ℂ = ⟪(f.times w hw).vec, v.val.fst⟫_ℂ := by
  have hh (z : FormGraphSpace E n) (h : z ∈ schrodingerFormDomain dirs w hw.continuous) :
      (∀ i, ⟪f.vec, z.snd i.castSucc⟫_ℂ = -⟪(f.D (dirs i)).vec, z.fst⟫_ℂ) ∧
      ⟪f.vec, z.snd (Fin.last n)⟫_ℂ = ⟪(f.times w hw).vec, z.fst⟫_ℂ := by
    rw [schrodingerFormDomain.eq_def] at h
    exact h f.fn f.smooth f.support
  exact hh _ v.property

theorem domainLift_pair (f : Test E) (v : schrodingerFormDomain dirs w hw.continuous) :
    schrodingerForm dirs w hw.continuous v (domainLift dirs w hw f) =
      ⟪schrodingerEmbedding dirs w hw.continuous v, ham dirs w hw f⟫_ℂ := by
  apply (starRingEnd ℂ).injective
  rw [schrodingerForm_herm, inner_conj_symm]
  change ⟪(WithLp.toLp 2 (slots dirs w hw f) : PiLp 2 (fun _ : Fin (n+1) => SpectralL2 E)),
    v.val.snd⟫_ℂ = ⟪ham dirs w hw f, v.val.fst⟫_ℂ
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc, ham, inner_sub_left, sum_inner]
  simp only [slots, Fin.lastCases_castSucc, Fin.lastCases_last]
  simp_rw [(domainPair dirs w hw v _).1, (domainPair dirs w hw v _).2, Finset.sum_neg_distrib]
  ring

theorem in_domain (f : Test E) :
    f.vec ∈ (schrodingerOperator dirs w hw.continuous).domain :=
  ⟨domainLift dirs w hw f, rfl, _, domainLift_pair dirs w hw f⟩

set_option maxHeartbeats 1000000 in
theorem operator (f : Test E) :
    schrodingerOperator dirs w hw.continuous ⟨f.vec, in_domain dirs w hw f⟩ = ham dirs w hw f := by
  unfold schrodingerOperator schrodingerAssociatedOperator graphFormOperator
  apply MagneticSchrodinger.formOperator_apply_eq _ _ _ (x := domainLift dirs w hw f)
  · rfl
  exact domainLift_pair dirs w hw f

end Test
end KPZJT.FK
