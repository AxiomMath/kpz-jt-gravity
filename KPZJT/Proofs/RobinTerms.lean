import KPZJT.Proofs.RobinProduct
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KPZJT.Robin

def wall (a b : ℝ) (F G : Heat) (t : ℝ) (x y : U) :=
  a * join 0 F G t x y + b * join 1 F G t x y

def slope (L a : ℝ) := -a / (2*L)

def term (L a b : ℝ) (n : ℕ) (t : ℝ) (x y : U) :=
  L * robinTerm L a b n t (L*x) (L*y)

variable {L t T : ℝ} {F G : Heat}

theorem good_of_eq (hg : Good G) (h : ∀ t : ℝ, 0 < t → ∀ x y, F t x y = G t x y) :
    Good F where
  reg := by
    intro t ht x y
    apply ContinuousAt.congr (hg.reg ht x y)
    filter_upwards [(continuous_fst.tendsto (t,x,y)).eventually (lt_mem_nhds ht)] with p hp
    exact (h _ hp _ _).symm
  bound T hT := by
    obtain ⟨C,hC,hb⟩ := hg.bound T hT
    refine ⟨C,hC,fun t ht htT x y => ?_⟩
    rw [h _ ht]
    exact hb _ ht htT _ _

theorem good_add_mul (hf : Good F) (hg : Good G) (a b : ℝ) :
    Good (fun t x y => a * F t x y + b * G t x y) where
  reg := fun ht x y => (continuousAt_const.mul (hf.reg ht x y)).add
    (continuousAt_const.mul (hg.reg ht x y))
  bound T hT := by
    obtain ⟨A,hA,hf⟩ := hf.bound T hT
    obtain ⟨B,hB,hg⟩ := hg.bound T hT
    refine ⟨‖a‖*A+‖b‖*B+1,by positivity,fun t ht htT x y => ?_⟩
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_mul,add_div,add_div,mul_div_assoc,mul_div_assoc]
    exact le_add_of_le_of_nonneg (add_le_add
      (mul_le_mul_of_nonneg_left (hf t ht htT x y) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (hg t ht htT x y) (norm_nonneg _))) (by positivity)

theorem good_wall (hf : Good F) (hg : Good G) (a b : ℝ) : Good (wall a b F G) :=
  good_add_mul (good_join 0 hf hg) (good_join 1 hf hg) a b

theorem term_zero (L a b : ℝ) : term L a b 0 = N L := rfl

def raw (L a b : ℝ) (n : ℕ) (t : ℝ) (x y : U) (s : ℝ) :=
  a * neumannKernel L (t-s) (L*x) 0 * robinTerm L a b n s 0 (L*y) +
  b * neumannKernel L (t-s) (L*x) L * robinTerm L a b n s L (L*y)

theorem raw_eq (hL : 0 < L) (a b : ℝ) (n : ℕ) (t : ℝ) (x y : U) :
    raw L a b n t x y = fun s =>
      a/L^2 * node 0 (N L) (term L a b n) t x y s +
      b/L^2 * node 1 (N L) (term L a b n) t x y s := by
  funext s
  simp only [raw,node,N,term,show ((0:U):ℝ) = 0 from rfl,show ((1:U):ℝ) = 1 from rfl,mul_zero,mul_one]
  field_simp

theorem term_step (hL : 0 < L) (a b : ℝ) (n : ℕ) (hn : Good (term L a b n))
    (ht : 0 < t) (x y : U) :
    term L a b (n+1) t x y = wall (slope L a) (slope L b) (N L) (term L a b n) t x y := by
  change L * (-(1/2:ℝ) * ∫ s in (0:ℝ)..t, raw L a b n t x y s) = _
  rw [raw_eq hL,intervalIntegral.integral_add
    ((node_int (good_N hL) hn ht 0 x y).const_mul _)
    ((node_int (good_N hL) hn ht 1 x y).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  unfold wall slope join
  field_simp
  ring

theorem good_term (hL : 0 < L) (a b : ℝ) (n : ℕ) : Good (term L a b n) := by
  induction n with
  | zero => exact good_N hL
  | succ n ih =>
    exact good_of_eq (good_wall (good_N hL) ih _ _) fun _ ht => term_step hL a b n ih ht

theorem raw_int (hL : 0 < L) (a b : ℝ) (n : ℕ) (ht : 0 < t) (x y : U) :
    IntervalIntegrable (raw L a b n t x y) volume 0 t := by
  rw [raw_eq hL]
  have h (i : U) := node_int (good_N hL) (good_term hL a b n) ht i x y
  exact ((h 0).const_mul _).add ((h 1).const_mul _)

end KPZJT.Robin
