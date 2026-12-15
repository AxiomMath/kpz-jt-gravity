import KPZJT.Proofs.RobinEstimate
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KPZJT.Robin

def K (L a b t : ℝ) (x y : U) := ∑' n, term L a b n t x y

variable {L t T : ℝ}

theorem K_eq (L u v t : ℝ) (x y : U) :
    K L (robinSlopes u v).1 (-(robinSlopes u v).2) t x y =
      L * robinHeat L u v t (L*x) (L*y) := by
  simp only [K,term,robinHeat,tsum_mul_left]

theorem geom : Summable (fun n : ℕ => (1/2:ℝ)^n) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem term_sum (hL : 0 < L) (a b : ℝ) (ht : 0 < t) (x y : U) :
    Summable (fun n => term L a b n t x y) := by
  obtain ⟨C,_,h⟩ := term_decay hL ht a b
  exact ((geom.mul_left C).mul_right (gauss L t (x-y))).of_norm_bounded fun n => h n t ht le_rfl x y

theorem K_dom (hL : 0 < L) (hT : 0 < T) (a b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ Dominated L T (fun _ => C) (K L a b) := by
  obtain ⟨C,hC,h⟩ := term_decay hL hT a b
  refine ⟨2*C,by positivity,fun t ht htT x y => ?_⟩
  have hs := (term_sum hL a b ht x y).norm
  apply (norm_tsum_le_tsum_norm hs).trans
  apply (hs.tsum_le_tsum (fun n => h n t ht htT x y)
    ((geom.mul_left C).mul_right (gauss L t (x-y)))).trans_eq
  rw [tsum_mul_right,tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)]
  ring

theorem good_K (hL : 0 < L) (a b : ℝ) : Good (K L a b) where
  reg := by
    intro t ht x y
    obtain ⟨C,hC,h⟩ := term_decay hL (show 0 < t+1 by linarith) a b
    let S := {p : ℝ × U × U | p.1 ∈ Icc (t/2) (t+1)}
    have hs : S ∈ 𝓝 (t,x,y) := continuous_fst.continuousAt
      (Icc_mem_nhds (by dsimp;linarith : t/2 < (t,x,y).1) (by dsimp;linarith : (t,x,y).1 < t+1))
    have hc (n : ℕ) : ContinuousOn
        (fun p : ℝ × U × U => term L a b n p.1 p.2.1 p.2.2) S := by
      intro p hp
      exact ((good_term hL a b n).reg ((half_pos ht).trans_le hp.1) _ _).continuousWithinAt
    refine (continuousOn_tsum hc ((geom.mul_left C).mul_right (coeffG L / Real.sqrt (t/2))) ?_).continuousAt hs
    intro n p hp
    have hp' := (half_pos ht).trans_le hp.1
    exact (h n _ hp' hp.2 _ _).trans (mul_le_mul_of_nonneg_left
      ((gauss_bound hL hp' _).trans (div_le_div_of_nonneg_left (coeffG_pos hL).le
        (by positivity) (Real.sqrt_le_sqrt hp.1))) (by positivity))
  bound T hT := by
    obtain ⟨C,hC,h⟩ := K_dom hL hT a b
    refine ⟨C * coeffG L,mul_pos hC (coeffG_pos hL),fun t ht htT x y => ?_⟩
    rw [mul_div_assoc]
    exact (h _ ht htT x y).trans (mul_le_mul_of_nonneg_left (gauss_bound hL ht _) hC.le)

def unitX (L : ℝ) (hL : 0 < L) (x : ℝ) (hx : x ∈ Icc 0 L) : U :=
  ⟨x/L,div_nonneg hx.1 hL.le,(div_le_one hL).mpr hx.2⟩

theorem unitX_mul (hL : 0 < L) (x : ℝ) (hx : x ∈ Icc 0 L) :
    L * (unitX L hL x hx : ℝ) = x := mul_div_cancel₀ _ hL.ne'

theorem heat_regular (hL : 0 < L) (u v : ℝ) : RobinHeatRegular L u v := by
  let a := (robinSlopes u v).1
  let b := -(robinSlopes u v).2
  intro t ht x hx
  let X := unitX L hL x hx
  have he : L*(X:ℝ) = x := unitX_mul hL x hx
  rw [← he]
  constructor
  · rw [continuousOn_iff_continuous_domRestrict]
    have hy : Continuous (fun y : Icc (0:ℝ) L => unitX L hL y y.property) :=
      Continuous.subtype_mk (continuous_subtype_val.div_const L) _
    refine (((Regular.spatial (good_K hL a b).reg ht X).comp hy).div_const L).congr fun y => ?_
    change K L (robinSlopes u v).1 (-(robinSlopes u v).2) t X (unitX L hL y y.property) / L = _
    rw [K_eq,unitX_mul hL y y.property,mul_div_cancel_left₀ _ hL.ne']
    rfl
  intro y hy
  let Y := unitX L hL y hy
  have he' : L*(Y:ℝ) = y := unitX_mul hL y hy
  rw [← he']
  refine ⟨neumann_summable hL ht X Y,fun n => raw_int hL a b n ht X Y,?_⟩
  refine ((term_sum hL a b ht X Y).mul_left L⁻¹).congr fun n => ?_
  rw [term,inv_mul_cancel_left₀ hL.ne']

end KPZJT.Robin
