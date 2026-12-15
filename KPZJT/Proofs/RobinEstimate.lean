import KPZJT.Proofs.RobinTerms
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KPZJT.Robin

variable {L t T : ℝ} {F G : Heat}

def Dominated (L T : ℝ) (w : ℝ → ℝ) (G : Heat) :=
  ∀ t : ℝ, 0 < t → t ≤ T → ∀ x y, ‖G t x y‖ ≤ w t * gauss L t (x-y)

theorem Dominated.weak {w v : ℝ → ℝ} (hL : 0 < L) (h : Dominated L T w G)
    (hle : ∀ t, 0 < t → t ≤ T → w t ≤ v t) : Dominated L T v G :=
  fun t ht htT x y => (h t ht htT x y).trans (mul_le_mul_of_nonneg_right
    (hle _ ht htT) (gauss_pos hL ht _).le)

theorem join_bound (hL : 0 < L) (ht : 0 < t) (htT : t ≤ T)
    {w B : ℝ → ℝ} (hg : Dominated L T w G) (hi : Integrable B dR)
    (hb : ∀ r ∈ Ioo (0:ℝ) 1, Real.sqrt t * beta r * w (t*r) ≤ B r)
    (x i y : U) :
    ‖join i (N L) G t x y‖ ≤
      comparison L T * coeffG L * (∫ r, B r ∂dR) * gauss L t (x-y) := by
  let C := comparison L T * coeffG L * gauss L t (x-y)
  have h1 := comparison_pos hL (ht.trans_le htT)
  have h2 := coeffG_pos hL
  have h3 := gauss_pos hL ht ((x:ℝ)-y)
  have hC : 0 < C := by unfold C; positivity
  rw [join_eq ht, mul_right_comm _ (∫ r, B r ∂dR),← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul C) ?_
  filter_upwards [aeR] with r hr
  have hs := sub_frac ht hr
  have hu := mul_pos ht hr.1
  have hN := (N_compare hL hs (by linarith : t-t*r ≤ T) x i).2
  have hG := hg _ hu (by linarith) i y
  have hw : 0 ≤ w (t*r) := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans hG) (gauss_pos hL hu _)
  rw [node,norm_mul,Real.norm_of_nonneg ht.le,norm_mul,Real.norm_of_nonneg (N_pos hL hs x i).le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hN hG (norm_nonneg _)
    ((N_pos hL hs _ _).le.trans hN)) ht.le).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (hb r hr) hC.le)
  unfold C
  convert mul_le_mul_of_nonneg_right (product_bound hL ht hr x i y)
    (show 0 ≤ comparison L T * w (t*r) by positivity) using 1 <;> ring

def cost (L T a b : ℝ) := (‖a‖+‖b‖) * comparison L T * coeffG L

theorem cost_nonneg (hL : 0 < L) (hT : 0 < T) (a b : ℝ) : 0 ≤ cost L T a b := by
  unfold cost
  have := comparison_pos hL hT
  have := coeffG_pos hL
  positivity

theorem wall_bound (hL : 0 < L) (ht : 0 < t) (htT : t ≤ T)
    {w B : ℝ → ℝ} (hg : Dominated L T w G) (hi : Integrable B dR)
    (hb : ∀ r ∈ Ioo (0:ℝ) 1, Real.sqrt t * beta r * w (t*r) ≤ B r)
    (a b : ℝ) (x y : U) :
    ‖wall a b (N L) G t x y‖ ≤
      cost L T a b * (∫ r, B r ∂dR) * gauss L t (x-y) := by
  unfold cost wall
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul]
  have h (i : U) := join_bound hL ht htT hg hi hb x i y
  exact (add_le_add (mul_le_mul_of_nonneg_left (h 0) (norm_nonneg a))
    (mul_le_mul_of_nonneg_left (h 1) (norm_nonneg b))).trans_eq (by ring)

def grow (k t : ℝ) := Real.exp (k^4*t)

theorem grow_pos (k t : ℝ) : 0 < grow k t := Real.exp_pos _

theorem grow_mono (k : ℝ) : Monotone (grow k) := fun _ _ h =>
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (by positivity))

def rate (L T a b : ℝ) :=
  cost L T a b * root4 T * (∫ r, major r ∂dR)

theorem contract (hL : 0 < L) (a b : ℝ) {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    (h : rate L T a b ≤ k/2) (hg : Dominated L T (fun s => C * grow k s) G) :
    Dominated L T (fun s => C * (1/2) * grow k s) (wall a b (N L) G) := by
  intro t ht htT x y
  let D := C * (root4 T / k * grow k t)
  have hb (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
      Real.sqrt t * beta r * (C * grow k (t*r)) ≤ D * major r := by
    unfold D grow
    convert mul_le_mul_of_nonneg_left (weighted_beta hr ht htT hk) hC using 1 <;> ring
  refine (wall_bound hL ht htT hg (major_int.const_mul D) hb a b x y).trans ?_
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_right _ (gauss_pos hL ht _).le
  have h1 := grow_pos k t
  unfold D
  unfold rate at h
  convert mul_le_mul_of_nonneg_right h (show 0 ≤ C * grow k t / k by positivity)
    using 1 <;> field_simp

theorem term_decay (hL : 0 < L) (hT : 0 < T) (a b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, Dominated L T (fun _ => C * (1/2)^n) (term L a b n) := by
  let A := comparison L T
  let d := rate L T (slope L a) (slope L b)
  let k := 2 * |d| + 1
  have hk : 0 < k := by unfold k; positivity
  have hA := comparison_pos hL hT
  have hB : 0 < A := hA
  refine ⟨A * grow k T, mul_pos hA (grow_pos ..), fun n => ?_⟩
  have H (n : ℕ) : Dominated L T (fun t => A * (1/2)^n * grow k t) (term L a b n) := by
    induction n with
    | zero =>
      intro t ht htT x y
      rw [term_zero,Real.norm_of_nonneg (N_pos hL ht _ _).le,pow_zero,mul_one]
      refine (N_compare hL ht htT x y).2.trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hA.le ?_) (gauss_pos hL ht _).le)
      exact Real.one_le_exp_iff.mpr (by positivity)
    | succ n ih =>
      intro t ht htT x y
      rw [term_step hL a b n (good_term hL a b n) ht,pow_succ,← mul_assoc A]
      exact contract hL _ _ hk (by positivity) (show d ≤ k/2 by unfold k; linarith [le_abs_self d])
        ih t ht htT x y
  refine Dominated.weak hL (H n) fun t _ htT => ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (grow_mono k htT) hA.le) (by positivity)

end KPZJT.Robin
