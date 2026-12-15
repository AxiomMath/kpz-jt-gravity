import KPZJT.Proofs.RobinBeta
import KPZJT.Proofs.RobinApprox
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KPZJT.Robin

abbrev Heat := ℝ → U → U → ℝ

structure Good (K : Heat) : Prop where
  reg : Regular K
  bound : ∀ T : ℝ, 0 < T → ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ, 0 < t → t ≤ T →
    ∀ x y, ‖K t x y‖ ≤ A / Real.sqrt t

variable {L t T : ℝ} {K F G : Heat}

theorem good_N (hL : 0 < L) : Good (N L) where
  reg := regular_N hL
  bound T hT := by
    have hp := comparison_pos hL hT
    refine ⟨comparison L T * coeffG L, mul_pos hp (coeffG_pos hL), fun t ht htT x y => ?_⟩
    rw [Real.norm_of_nonneg (N_pos hL ht x y).le, mul_div_assoc]
    exact (N_compare hL ht htT _ _).2.trans
      (mul_le_mul_of_nonneg_left (gauss_bound hL ht _) hp.le)

theorem integral_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ht : 0 < t) (f : ℝ → E) :
    (∫ s in (0:ℝ)..t, f s) = ∫ r, t • f (t*r) ∂dR := by
  rw [integral_smul,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left f ht.ne',mul_zero,mul_one,smul_inv_smul₀ ht.ne']

theorem ii_unit (ht : 0 < t) (f : ℝ → ℝ) :
    IntervalIntegrable f volume 0 t ↔ Integrable (fun r => t * f (t*r)) dR := by
  rw [← IntervalIntegrable.comp_mul_left_iff ht.ne',zero_div,div_self ht.ne',
    intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  constructor
  · exact fun h => Integrable.const_mul h _
  intro h
  simpa only [inv_mul_cancel_left₀ ht.ne',IntegrableOn,dR] using h.const_mul t⁻¹

def node (i : U) (F G : Heat) (t : ℝ) (x y : U) (s : ℝ) := F (t-s) x i * G s i y

def join (i : U) (F G : Heat) (t : ℝ) (x y : U) := ∫ s in (0:ℝ)..t, node i F G t x y s

theorem join_eq (ht : 0 < t) (i : U) (F G : Heat) (x y : U) :
    join i F G t x y = ∫ r, t * node i F G t x y (t*r) ∂dR :=
  integral_unit ht _

theorem sub_frac {r : ℝ} (ht : 0 < t) (hr : r ∈ Ioo (0:ℝ) 1) :
    0 < t - t*r := sub_pos.mpr (mul_lt_of_lt_one_right ht hr.2)

theorem frac_prod {r : ℝ} (ht : 0 < t) (hr : r ∈ Ioo (0:ℝ) 1) (A B : ℝ) :
    t * (A / Real.sqrt (t-t*r) * (B / Real.sqrt (t*r))) = A*B * beta r := by
  rw [show t-t*r = t*(1-r) by ring, Real.sqrt_mul ht.le,Real.sqrt_mul ht.le,beta]
  have hr₁ := hr.1
  have hr₂ := sub_pos.mpr hr.2
  field_simp
  rw [Real.sq_sqrt ht.le]
  ring

theorem node_bound (hf : Good F) (hg : Good G) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i x y : U) (t : ℝ), 0 < t → t ≤ T → ∀ r ∈ Ioo (0:ℝ) 1,
      ‖t * node i F G t x y (t*r)‖ ≤ C * beta r := by
  obtain ⟨A,hA,ha⟩ := hf.bound T hT
  obtain ⟨B,hB,hb⟩ := hg.bound T hT
  refine ⟨A*B,mul_pos hA hB,fun i x y t ht htT r hr => ?_⟩
  rw [node,norm_mul,norm_mul,Real.norm_of_nonneg ht.le,← frac_prod ht hr]
  have h1 := mul_pos ht hr.1
  have h2 := sub_frac ht hr
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (ha _ h2 (by linarith) _ _) (hb _ h1 (by linarith) _ _) (norm_nonneg _) (by positivity)) ht.le

theorem node_meas (hf : Regular F) (hg : Regular G) (ht : 0 < t) (i x y : U) :
    AEStronglyMeasurable (fun r => t * node i F G t x y (t*r)) dR := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
  intro r hr
  apply ContinuousAt.continuousWithinAt
  exact continuousAt_const.mul ((hf.comp (by fun_prop : ContinuousAt (fun r => t-t*r) r)
    continuousAt_const continuousAt_const (sub_frac ht hr)).mul
    (hg.comp (by fun_prop : ContinuousAt (fun r => t*r) r)
      continuousAt_const continuousAt_const (mul_pos ht hr.1)))

theorem node_int (hf : Good F) (hg : Good G) (ht : 0 < t) (i x y : U) :
    IntervalIntegrable (node i F G t x y) volume 0 t := by
  rw [ii_unit ht]
  obtain ⟨C,_,h⟩ := node_bound hf hg ht
  apply (beta_int.const_mul C).mono' (node_meas hf.reg hg.reg ht i x y)
  exact aeR.mono (h i x y t ht le_rfl)

theorem good_join (i : U) (hf : Good F) (hg : Good G) : Good (join i F G) where
  reg := by
    intro t ht x y
    obtain ⟨C,_,h⟩ := node_bound hf hg (show 0 < t+1 by linarith)
    let D (p : ℝ × U × U) (r : ℝ) := p.1 * node i F G p.1 p.2.1 p.2.2 (p.1*r)
    have hp : ∀ᶠ p : ℝ × U × U in 𝓝 (t,x,y), 0 < p.1 ∧ p.1 ≤ t+1 :=
      (continuous_fst.tendsto _).eventually (Ioc_mem_nhds ht (by dsimp;linarith))
    refine ContinuousAt.congr (f := fun p => ∫ r, D p r ∂dR)
      (continuousAt_of_dominated (F := D) ?_ ?_ (beta_int.const_mul C) ?_) ?_
    · exact hp.mono fun p h' => node_meas hf.reg hg.reg h'.1 _ _ _
    · exact hp.mono fun p h' => aeR.mono (h _ _ _ _ h'.1 h'.2)
    · filter_upwards [aeR] with r hr
      unfold D node
      exact continuousAt_fst.mul ((Regular.comp hf.reg
        (by fun_prop : ContinuousAt (fun p : ℝ × U × U => p.1-p.1*r) (t,x,y))
        (continuous_snd.fst.continuousAt) continuousAt_const (sub_frac ht hr)).mul
        (Regular.comp hg.reg
          (by fun_prop : ContinuousAt (fun p : ℝ × U × U => p.1*r) (t,x,y)) continuousAt_const
          (continuous_snd.snd.continuousAt) (mul_pos ht hr.1)))
    exact hp.mono fun p h' => (join_eq h'.1 _ _ _ _ _).symm
  bound T hT := by
    obtain ⟨C,_,h⟩ := node_bound hf hg hT
    let D := ∫ r, C * beta r ∂dR
    refine ⟨(|D|+1)*Real.sqrt T, by positivity, fun t ht htT x y => ?_⟩
    rw [join_eq ht]
    have h1 : ‖∫ r, t * node i F G t x y (t*r) ∂dR‖ ≤ D :=
      norm_integral_le_of_norm_le (beta_int.const_mul C) (aeR.mono (h _ _ _ _ ht htT))
    refine h1.trans ((le_abs_self _).trans ?_)
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_mul (by linarith) (Real.sqrt_le_sqrt htT) (by positivity) (by positivity)

end KPZJT.Robin
