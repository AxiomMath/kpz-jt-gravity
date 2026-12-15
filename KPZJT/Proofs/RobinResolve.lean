import KPZJT.Proofs.RobinSymmetry
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KPZJT.Robin

variable {F G H E : Heat} {L t s : ℝ}

theorem wall_add_right (hf : Good F) (hg : Good G) (hh : Good H) (ht : 0 < t)
    (he : ∀ r, 0 < r → ∀ x y, E r x y = G r x y + H r x y)
    (a b : ℝ) (x y : U) :
    wall a b F E t x y = wall a b F G t x y + wall a b F H t x y := by
  have h (i : U) : join i F E t x y = join i F G t x y + join i F H t x y := by
    rw [join_dt ht,join_dt ht,join_dt ht,← integral_add (int_node hf hg ht _ _ _) (int_node hf hh ht _ _ _)]
    apply integral_congr_ae
    filter_upwards [aet t] with r hr
    rw [he _ hr.1,mul_add]
  unfold wall
  rw [h,h]
  ring

theorem wall_add_left (hf : Good F) (hg : Good G) (hh : Good H) (ht : 0 < t)
    (he : ∀ r, 0 < r → ∀ x y, E r x y = F r x y + G r x y)
    (a b : ℝ) (x y : U) :
    wall a b E H t x y = wall a b F H t x y + wall a b G H t x y := by
  have h (i : U) : join i E H t x y = join i F H t x y + join i G H t x y := by
    rw [join_dt ht,join_dt ht,join_dt ht,← integral_add (int_node hf hh ht _ _ _) (int_node hg hh ht _ _ _)]
    apply integral_congr_ae
    filter_upwards [aet t] with r hr
    rw [he _ (sub_pos.mpr hr.2),add_mul]
  unfold wall
  rw [h,h]
  ring

theorem duhamel_right (hL : 0 < L) (a b : ℝ) (ht : 0 < t) (x y : U) :
    K L a b t x y = N L t x y + wall (slope L a) (slope L b) (K L a b) (N L) t x y := by
  rw [K_symm hL a b ht,duhamel hL a b ht,N_symm hL ht]
  congr 1
  have h (i : U) : join i (N L) (K L a b) t y x = join i (K L a b) (N L) t x y := by
    rw [← join_rev ht i (K L a b) (N L)]
    exact join_congr ht _ _ _ (fun _ hs => N_symm hL hs) (fun _ hs => K_symm hL a b hs)
  rw [wall,wall,h,h]

theorem resolve (hL : 0 < L) (a b : ℝ) (hf : Good F) (hg : Good G) (ht : 0 < t)
    (he : ∀ r, 0 < r → ∀ x y,
      F r x y = G r x y + wall (slope L a) (slope L b) (N L) F r x y)
    (x y : U) :
    F t x y = G t x y + wall (slope L a) (slope L b) (K L a b) G t x y := by
  have hN := good_N hL
  have hK := good_K hL a b
  have h1 := wall_add_right hK hg (good_wall hN hf _ _) ht he (slope L a) (slope L b) x y
  have h2 := wall_add_left hN (good_wall hK hN _ _) hf ht
    (fun _ hr => duhamel_right hL a b hr) (slope L a) (slope L b) x y
  rw [wall_assoc hK hN hf ht] at h1
  rw [he _ ht]
  linarith

def shift (F : Heat) (s : ℝ) : Heat := fun r => F (r+s)

theorem good_shift (hf : Good F) (hs : 0 < s) : Good (shift F s) where
  reg := by
    intro t ht x y
    exact Regular.comp hf.reg (p := (t,x,y)) (continuousAt_fst.add continuousAt_const)
      continuous_snd.fst.continuousAt continuous_snd.snd.continuousAt (add_pos ht hs)
  bound T hT := by
    obtain ⟨A,hA,h⟩ := hf.bound _ (add_pos hT hs)
    exact ⟨A,hA,fun t ht htT x y => (h _ (add_pos ht hs) (by linarith) x y).trans
      (div_le_div_of_nonneg_left hA.le (by positivity) (Real.sqrt_le_sqrt (by linarith)))⟩

theorem join_split (hf : Good F) (hg : Good G) (ht : 0 < t) (hs : 0 < s) (i x y : U) :
    join i F G (t+s) x y = join i (shift F t) G s x y + join i F (shift G s) t x y := by
  have h := node_int hf hg (add_pos ht hs) i x y
  have h1 := h.mono_set (show uIcc 0 s ⊆ uIcc 0 (t+s) by
    rw [uIcc_of_le hs.le,uIcc_of_le (add_pos ht hs).le]; exact Icc_subset_Icc_right (by linarith))
  have h2 := h.mono_set (show uIcc s (t+s) ⊆ uIcc 0 (t+s) by
    rw [uIcc_of_le (by linarith : s ≤ t+s),uIcc_of_le (add_pos ht hs).le]; exact Icc_subset_Icc_left hs.le)
  rw [join,← intervalIntegral.integral_add_adjacent_intervals h1 h2,join,join]
  congr 1
  · simp only [node,shift,show ∀ r : ℝ, t+s-r = s-r+t by intro; ring]
  have he := intervalIntegral.integral_comp_add_right (node i F G (t+s) x y) s (a := 0) (b := t)
  rw [zero_add] at he
  rw [← he]
  simp only [node,shift,add_sub_add_right_eq_sub]

theorem wall_split (hf : Good F) (hg : Good G) (ht : 0 < t) (hs : 0 < s) (a b : ℝ) (x y : U) :
    wall a b F G (t+s) x y = wall a b (shift F t) G s x y + wall a b F (shift G s) t x y := by
  simp only [wall, join_split hf hg ht hs]
  ring

end KPZJT.Robin
