import KPZJT.Proofs.RobinTriangle
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KPZJT.Robin

variable {F G H E : Heat} {L t : ℝ}

theorem join_congr (ht : 0 < t) (i x y : U)
    (hf : ∀ s : ℝ, 0 < s → ∀ x y, F s x y = E s x y)
    (hg : ∀ s : ℝ, 0 < s → ∀ x y, G s x y = H s x y) :
    join i F G t x y = join i E H t x y := by
  rw [join_dt ht,join_dt ht]
  exact integral_congr_ae ((aet t).mono fun s hs => by dsimp only; rw [hf _ (sub_pos.mpr hs.2),hg _ hs.1])

theorem wall_congr (ht : 0 < t) (a b : ℝ) (x y : U)
    (hf : ∀ s : ℝ, 0 < s → ∀ x y, F s x y = E s x y)
    (hg : ∀ s : ℝ, 0 < s → ∀ x y, G s x y = H s x y) :
    wall a b F G t x y = wall a b E H t x y := by
  rw [wall,wall,join_congr ht 0 x y hf hg,join_congr ht 1 x y hf hg]

theorem join_wall_right (hf : Good F) (hg : Good G) (hh : Good H) (ht : 0 < t)
    (i : U) (a b : ℝ) (x y : U) :
    join i F (wall a b G H) t x y =
      a * join i F (join 0 G H) t x y + b * join i F (join 1 G H) t x y := by
  have h (j : U) := int_node hf (good_join j hg hh) ht i x y
  simp only [join_dt ht,wall,mul_add,mul_left_comm (F _ _ _) a,mul_left_comm (F _ _ _) b]
  rw [integral_add ((h 0).const_mul _) ((h 1).const_mul _), integral_const_mul,integral_const_mul]

theorem join_wall_left (hf : Good F) (hg : Good G) (hh : Good H) (ht : 0 < t)
    (i : U) (a b : ℝ) (x y : U) :
    join i (wall a b F G) H t x y =
      a * join i (join 0 F G) H t x y + b * join i (join 1 F G) H t x y := by
  have h (j : U) := int_node (good_join j hf hg) hh ht i x y
  simp only [join_dt ht,wall,add_mul,mul_assoc]
  rw [integral_add ((h 0).const_mul _) ((h 1).const_mul _), integral_const_mul,integral_const_mul]

theorem wall_assoc (hf : Good F) (hg : Good G) (hh : Good H) (ht : 0 < t)
    (a b : ℝ) (x y : U) :
    wall a b F (wall a b G H) t x y = wall a b (wall a b F G) H t x y := by
  change _ * join 0 F (wall a b G H) t x y + _ * join 1 F (wall a b G H) t x y =
    a * join 0 (wall a b F G) H t x y + b * join 1 (wall a b F G) H t x y
  simp only [join_wall_left hf hg hh ht,join_wall_right hf hg hh ht,join_assoc hf hg hh ht]
  ring

theorem term_right (hL : 0 < L) (a b : ℝ) (n : ℕ) (ht : 0 < t) (x y : U) :
    term L a b (n+1) t x y = wall (slope L a) (slope L b) (term L a b n) (N L) t x y := by
  induction n generalizing t x y with
  | zero => exact term_step hL a b 0 (good_N hL) ht x y
  | succ n ih =>
    rw [term_step hL a b _ (good_term hL a b _) ht]
    refine (wall_congr ht _ _ x y (fun _ _ _ _ => rfl) (fun _ hs => ih hs)).trans ?_
    rw [wall_assoc (good_N hL) (good_term hL a b n) (good_N hL) ht]
    exact (wall_congr ht _ _ x y (fun _ hs => term_step hL a b n (good_term hL a b n) hs)
      (fun _ _ _ _ => rfl)).symm

theorem term_symm (hL : 0 < L) (a b : ℝ) (n : ℕ) (ht : 0 < t) (x y : U) :
    term L a b n t x y = term L a b n t y x := by
  induction n generalizing t x y with
  | zero => exact N_symm hL ht x y
  | succ n ih =>
    rw [term_step hL a b _ (good_term hL a b _) ht,term_right hL a b n ht]
    have h (i : U) : join i (N L) (term L a b n) t x y = join i (term L a b n) (N L) t y x := by
      rw [← join_rev ht i (term L a b n) (N L)]
      exact join_congr ht i x y (fun _ hs => N_symm hL hs) (fun _ hs => ih hs)
    rw [wall,wall,h,h]

theorem K_symm (hL : 0 < L) (a b : ℝ) (ht : 0 < t) (x y : U) :
    K L a b t x y = K L a b t y x :=
  tsum_congr fun n => term_symm hL a b n ht x y

end KPZJT.Robin
