import KPZJT.Proofs.MoveDerivative
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff NNReal Topology

namespace KPZJT.FK

def ExpBound {X : Type*} [NormedAddCommGroup X] (g : Sample → X) : Prop :=
  Continuous g ∧ ∃ a C : ℝ, 0 ≤ C ∧ ∀ b, ‖g b‖ ≤ Real.exp (a*bothSize b)*C

namespace ExpBound
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {g h : Sample → X}

theorem integrable (hg : ExpBound g) (t : ℝ) : Integrable g (law t) := by
  obtain ⟨hc,a,C,_,h⟩ := hg
  exact ((size_exp t a).mul_const C).mono' hc.aestronglyMeasurable (ae_of_all _ h)

theorem bounded (hc : Continuous g) {C : ℝ} (hn : 0 ≤ C) (h : ∀ b, ‖g b‖ ≤ C) : ExpBound g :=
  ⟨hc,0,C,hn,fun b => by simpa using h b⟩

theorem const (c : ℝ) : ExpBound (fun _ => c) :=
  bounded continuous_const (norm_nonneg _) fun _ => le_rfl

theorem smul {r : Sample → ℝ} (hr : ExpBound r) (hg : ExpBound g) :
    ExpBound (fun b => r b • g b) := by
  obtain ⟨hc,a,A,hA,h⟩ := hr
  obtain ⟨hd,b,B,hB,k⟩ := hg
  refine ⟨hc.smul hd, a+b, A*B, mul_nonneg hA hB, fun x => ?_⟩
  rw [norm_smul, add_mul, Real.exp_add, mul_mul_mul_comm]
  exact mul_le_mul (h x) (k x) (norm_nonneg _) (by positivity)

theorem mul {r s : Sample → ℝ} (hr : ExpBound r) (hs : ExpBound s) :
    ExpBound (fun b => r b * s b) := hr.smul hs

theorem add (hg : ExpBound g) (hh : ExpBound h) : ExpBound (fun b => g b + h b) := by
  obtain ⟨hc,a,A,hA,h⟩ := hg
  obtain ⟨hd,b,B,hB,k⟩ := hh
  refine ⟨hc.add hd, max a b, A+B, add_nonneg hA hB, fun x => ?_⟩
  rw [mul_add]
  refine (norm_add_le _ _).trans (add_le_add ((h x).trans ?_) ((k x).trans ?_))
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (bothSize_nonneg _))) hA
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (bothSize_nonneg _))) hB

theorem sub (hg : ExpBound g) (hh : ExpBound h) : ExpBound (fun b => g b - h b) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hg.add ((const (-1)).smul hh)

end ExpBound

theorem exp_slope_bound (k : ℝ) : ExpBound (fun b => Real.exp (slope k b)) := by
  refine ⟨by unfold slope pathEnd; fun_prop, |k|, 1, zero_le_one, fun b => ?_⟩
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, mul_one, Real.exp_le_exp]
  exact (le_abs_self _).trans (slope_bound k b)

theorem area_bound {t : ℝ} (ht : 0 ≤ t) :
    ExpBound (fun b : Sample => pathArea t (-b.1)) := by
  refine ⟨(Geometry.continuous_pathArea _).comp continuous_fst.neg, 1, t, ht, fun b => ?_⟩
  have he : pathArea t (-b.1) = scaledArea 1 b * t := by
    simp [scaledArea,pathArea,mul_comm]
  rw [Real.norm_of_nonneg (Frame.area_nonneg ht _), he, one_mul]
  exact mul_le_mul_of_nonneg_right (scaledArea_bound (by norm_num) _) ht

namespace Frame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [FiniteDimensional ℝ E]
    (F : Frame E)

def transported (f : Test E) (t : ℝ) (b : Sample) :=
  f.move F.ℓ (pathArea t (-b.1)) (F.shift b)

theorem translated_bound (f : Test E) {t : ℝ} (ht : 0 ≤ t) :
    ExpBound (fun b => (F.transported f t b).vec) := by
  unfold transported
  simp_rw [← move_test F.ℓ (area_nonneg ht _)]
  exact ExpBound.bounded (continuous_move_of_nonneg _ _ (area_bound ht).1 F.continuous_shift
    fun _ => area_nonneg ht _) (norm_nonneg f.vec) (fun _ => move_norm ..)

theorem factor_bound : ExpBound (fun b => Real.exp (F.ℓ (F.shift b))) := by
  refine ⟨by fun_prop,1,1,zero_le_one,fun b => ?_⟩
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, mul_one, one_mul, Real.exp_le_exp, shift_proj]
  exact (le_abs_self _).trans (size_end b).1

theorem derivative_bound (f : Test E) {t : ℝ} (ht : 0 ≤ t) (v : E) :
    ExpBound (fun b => ((F.transported f t b).D v).vec) := by
  unfold transported
  simp_rw [fun b => Test.vec_add_smul _ _ _ _ (f.D_move F.ℓ (pathArea t (-b.1)) (F.shift b) v)]
  exact (F.translated_bound (f.D v) ht).add
    ((((area_bound ht).mul (ExpBound.const (F.ℓ v))).mul F.factor_bound).smul
      (F.translated_bound (f.pot F.ℓ) ht))

theorem second_bound (f : Test E) {t : ℝ} (ht : 0 ≤ t) (v : E) :
    ExpBound (fun b => (((F.transported f t b).D v).D v).vec) := by
  unfold transported
  simp_rw [fun b => Test.vec_add_smul _ _ _ _ (f.DD_move F.ℓ (pathArea t (-b.1)) (F.shift b) v)]
  exact (F.derivative_bound (f.D v) ht v).add
    ((((area_bound ht).mul (ExpBound.const (F.ℓ v))).mul F.factor_bound).smul
      (F.derivative_bound (f.pot F.ℓ) ht v))

theorem potential_bound (f : Test E) {t : ℝ} (ht : 0 ≤ t) :
    ExpBound (fun b => F.potential (F.transported f t b)) := by
  change ExpBound (fun b => ((F.transported f t b).pot F.ℓ).vec)
  unfold transported
  simp_rw [Test.vec_pot_move]
  exact F.factor_bound.smul (F.translated_bound (f.pot F.ℓ) ht)

theorem action_graph_integrable (k : ℝ) (f : Test E) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun b => Real.exp (slope k b) • F.infinitesimal k (F.transported f t b)) (law t) := by
  refine ExpBound.integrable ((exp_slope_bound k).smul ?_) _
  exact (((ExpBound.const _).smul (F.translated_bound f ht)).add
    ((ExpBound.const _).smul ((F.derivative_bound f ht F.e).add (F.derivative_bound f ht F.d)))).add
      (((F.second_bound f ht F.e).add (F.second_bound f ht F.d)).sub (F.potential_bound f ht))

end Frame
end KPZJT.FK
