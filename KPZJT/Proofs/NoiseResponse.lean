import KPZJT.Proofs.NoiseTest
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

open Complex (I)

abbrev Wave := C(U × U,ℂ)
abbrev State := C(U,ℂ)

variable {T L a b : ℝ} {X : RV} {f : Profile} {Z : SHEField} {r s : U}

def Stable.wave (h : Stable L a b T f Z) (hx : LinearNoise X) : Wave :=
  ⟨response T X Z,h.response_cont hx⟩

def tone (L : ℝ) (k : ℕ) (y : U) := mode k y / Real.sqrt L

theorem tone_cont (L : ℝ) (k : ℕ) : Continuous (tone L k) := (mode_cont k).div_const _

def harmonic (L : ℝ) (k : ℕ) (F : Wave) (s : U) : State :=
  ⟨fun y => tone L k y • F (s,y),(tone_cont L k).smul
    (F.continuous.comp (continuous_const.prodMk continuous_id))⟩

theorem harmonic_cont (L : ℝ) (k : ℕ) (F : Wave) : Continuous (harmonic L k F) :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (((tone_cont L k).comp continuous_snd).smul F.continuous)

def hit (L a b T : ℝ) (k : ℕ) (F : Wave) (r x s : U) :=
  act (K L a b) (T*((r:ℝ)-s)) (harmonic L k F s) x

theorem hit_cont (hL : 0 < L) (a b T : ℝ) (k : ℕ) (F : Wave) (r x : U) :
    Continuous (hit L a b T k F r x) :=
  act_cont_vary hL a b (t := fun s : U => T*((r:ℝ)-s)) (by fun_prop)
    (harmonic_cont L k F) (continuous_const (y := x))

theorem component_eq (L a b T : ℝ) (Z : SHEField) (r x : U) (k : ℕ) (s : U) :
    component L a b T Z r x k s = fun ω =>
      ∫ y, (K L a b (T*((r:ℝ)-s)) x y * tone L k y) * Z ω s y := by
  funext ω
  exact integral_congr_ae (ae_of_all _ fun y => mul_right_comm ..)

theorem Stable.component_int (h : Stable L a b T f Z) (hL : 0 < L) (hT : 0 < T)
    (x : U) (k : ℕ) (hs : (s:ℝ) < r) :
    Integrable (component L a b T Z r x k s) (noiseLaw T) := by
  rw [component_eq]
  exact (h.int_weight s ((Regular.spatial (good_K hL a b).reg
    (mul_pos hT (sub_pos.mpr hs)) x).mul (tone_cont L k))).integral_prod_left

theorem Stable.test_component (h : Stable L a b T f Z) (hL : 0 < L) (hT : 0 < T)
    (hx : LinearNoise X) (x : U) (k : ℕ) (hs : (s:ℝ) < r) :
    test T X (component L a b T Z r x k s) = hit L a b T k (h.wave hx) r x s := by
  have ht := mul_pos hT (sub_pos.mpr hs)
  have hc : Continuous (fun y => K L a b (T*((r:ℝ)-s)) x y * tone L k y) :=
    (Regular.spatial (good_K hL a b).reg ht x).mul (tone_cont L k)
  rw [component_eq,h.test_weight hx s hc,hit,act_pos ht]
  exact integral_congr_ae (ae_of_all _ fun y => mul_smul _ _ _)

theorem Past.int_inc {Y : RV} (h : Past T s Y) (hi : Integrable Y (noiseLaw T))
    (k : ℕ) (hst : s ≤ r) : Integrable (Y * inc k s r) (noiseLaw T) := by
  have hh : AEStronglyMeasurable[noisePast s] Y (noiseLaw T) := h
  have hind := (past_indep T hh.stronglyMeasurable_mk.measurable k le_rfl hst).congr
    hh.ae_eq_mk.symm (EventuallyEq.rfl (f := inc k s r))
  exact hind.integrable_mul hi ((inc_mem ..).integrable (by norm_num))

theorem grid_strict (hr : 0 < (r:ℝ)) {n j : ℕ} (hj : j ∈ Finset.range n) :
    grid r n j < grid r n (j+1) := by
  have h := Finset.mem_range.mp hj
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt h
  rw [← Subtype.coe_lt_coe,grid_val r h.le,grid_val r h,Nat.cast_succ]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hr) hn

theorem Stable.test_modeSum (h : Stable L a b T f Z) (hL : 0 < L) (hT : 0 < T)
    {d : ℕ} {v : Control} (hx : Drive d X v) (x : U) (k n : ℕ) (hr : 0 < (r:ℝ)) :
    test T X (modeSum L a b T Z r x k n) = (I * T) *
      ∑ j ∈ Finset.range n, (∫ z in cell r n j, v k z) •
        hit L a b T k (h.wave hx.linear) r x (grid r n j) := by
  let A j := component L a b T Z r x k (grid r n j)
  let B j := inc k (grid r n j) (grid r n (j+1))
  have ha (j) (hj : j ∈ Finset.range n) : Past T (grid r n j) (A j) :=
    h.1.component_past hL hT x k (grid_lt hr hj)
  have hi (j) (hj : j ∈ Finset.range n) : Integrable (A j * B j) (noiseLaw T) :=
    (ha j hj).int_inc (h.component_int hL hT _ _ (grid_lt hr hj)) k (grid_next ..)
  refine (test_sum hx.linear (fun j => A j * B j) n hi).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  unfold B A
  rw [test_inc hT hx.linear (ha j hj) k (grid_strict hr hj),hx.covar _ hT k _ _ (grid_next ..),
    h.test_component hL hT hx.linear _ _ (grid_lt hr hj),cell,Complex.ofReal_mul,Complex.real_smul]
  ring

end KPZJT.Robin
