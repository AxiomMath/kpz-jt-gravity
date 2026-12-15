import KPZJT.Proofs.RobinMix
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KPZJT.Robin

variable {F G H E : Heat} {L t s : ℝ}

theorem mix_K (hL : 0 < L) (a b : ℝ) (ht : 0 < t) (hs : 0 < s) (hg : Good G) (x y : U) :
    mix (K L a b) G s t x y = mix (N L) G s t x y +
      wall (slope L a) (slope L b) (K L a b) (mix (N L) G s) t x y := by
  have hN := good_N hL
  have hK := good_K hL a b
  rw [mix_add hN (good_wall hK hN _ _) hg ht hs (duhamel_right hL a b ht),
    mix_wall hK hN hg ht hs]

theorem mix_N_K (hL : 0 < L) (a b : ℝ) (ht : 0 < t) (hs : 0 < s) (x y : U) :
    mix (N L) (K L a b) s t x y = N L (t+s) x y +
      wall (slope L a) (slope L b) (shift (N L) t) (K L a b) s x y := by
  have he : mix (N L) (K L a b) s t x y = mix (K L a b) (N L) t s y x := by
    apply integral_congr_ae
    filter_upwards with z
    rw [N_symm hL ht,K_symm hL a b hs,mul_comm]
  have hj (i : U) : join i (K L a b) (mix (N L) (N L) t) s y x =
      join i (shift (N L) t) (K L a b) s x y := by
    rw [← join_rev hs i (shift (N L) t) (K L a b)]
    refine join_congr hs i y x (fun _ hr => K_symm hL a b hr) ?_
    intro r hr z w
    exact (N_comp hL hr ht z w).trans (N_symm hL (add_pos hr ht) z w)
  rw [he,mix_K hL a b hs ht (good_N hL),show mix (N L) (N L) t s y x = N L (t+s) x y by
    rw [mix,N_comp hL hs ht,N_symm hL (add_pos hs ht),add_comm s t],wall,wall,hj,hj]

theorem shift_eq (hL : 0 < L) (a b : ℝ) (ht : 0 < t) (hs : 0 < s) (x y : U) :
    shift (K L a b) s t x y = mix (N L) (K L a b) s t x y +
      wall (slope L a) (slope L b) (N L) (shift (K L a b) s) t x y := by
  change K L a b (t+s) x y = _
  rw [duhamel hL a b (add_pos ht hs),wall_split (good_N hL) (good_K hL a b) ht hs,
    mix_N_K hL a b ht hs,add_assoc]

theorem K_comp (hL : 0 < L) (a b : ℝ) (ht : 0 < t) (hs : 0 < s) (x y : U) :
    ∫ z, K L a b t x z * K L a b s z y = K L a b (t+s) x y := by
  have hK := good_K hL a b
  have hp := good_shift hK hs
  have hg : Good (mix (N L) (K L a b) s) := by
    refine good_of_eq (good_add_mul hp (good_wall (good_N hL) hp (slope L a) (slope L b))
      1 (-1)) ?_
    intro r hr z w
    linarith [shift_eq hL a b hr hs z w]
  exact (mix_K hL a b ht hs hK x y).trans
    (resolve hL a b hp hg ht (fun _ hr => shift_eq hL a b hr hs) x y).symm

theorem K_pos (hL : 0 < L) (a b : ℝ) (ht : 0 < t) (x y : U) : 0 < K L a b t x y := by
  obtain ⟨δ,hδ,h⟩ := K_small_pos hL a b
  obtain ⟨n,hn⟩ := exists_nat_gt (t / δ)
  have h1 : t ≤ (n:ℝ)*δ := ((div_lt_iff₀ hδ).mp hn).le
  clear hn
  induction n generalizing t x y with
  | zero => simp at h1; linarith
  | succ n ih =>
    by_cases hn : n = 0
    · simp [hn] at h1
      exact h t ht h1 x y
    have h2 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    push_cast at h1
    have h3 : t/2 ≤ (n:ℝ)*δ := by nlinarith
    have h4 := half_pos ht
    have h5 := K_comp hL a b h4 h4 x y
    rw [add_halves] at h5
    rw [← h5]
    exact Geometry.integral_pos_of_pos_weight
      (int_mix (good_K hL a b) (good_K hL a b) h4 h4 x y)
      fun z => mul_pos (ih h4 x z h3) (ih h4 z y h3)

end KPZJT.Robin
