import KPZJT.Proofs.StationCalculus
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}

variable {f g : Profile} {t : ℝ}

def packetN (L : ℝ) (x : U) (c : ℕ → ℝ) (n : ℕ) (t : ℝ) :=
  decay L t n * mode n x * c n

theorem packetN_bd (hL : 0 < L) (ht : 0 < t) (x : U) (c : ℕ → ℝ)
    (hb : ∀ n, ‖c n‖ ≤ C) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ s ∈ Ioi (t/2), ‖packetN L x c n s‖ ≤ u n := by
  refine ⟨_,((decay_sum hL (half_pos ht)).mul_right 2).mul_right C,fun n s hs => ?_⟩
  have hh := decay_pos L s n
  rw [packetN,norm_mul,norm_mul,Real.norm_of_nonneg hh.le]
  exact mul_le_mul (mul_le_mul (decay_anti hL (le_of_lt hs) n) (mode_bound n x)
    (norm_nonneg _) (decay_pos ..).le) (hb n) (norm_nonneg _) (by have := decay_pos L (t/2) n; positivity)

theorem packetN_sum (hL : 0 < L) (ht : 0 < t) (x : U) (c : ℕ → ℝ)
    (hb : ∀ n, ‖c n‖ ≤ C) :
    Summable (fun n => packetN L x c n t) := by
  obtain ⟨u,hu,h⟩ := packetN_bd hL ht x c hb
  exact hu.of_norm_bounded (fun n => h n t (half_lt_self ht))

def wallMode (L a : ℝ) (f : Profile) (i : U) (n : ℕ) := slope L a * mode n i * f i

theorem wallMode_bd (L a : ℝ) (f : Profile) (i : U) (n : ℕ) :
    ‖wallMode L a f i n‖ ≤ ‖slope L a‖ * 2 * ‖f‖ := by
  rw [wallMode,norm_mul,norm_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (mode_bound ..) (norm_nonneg _))
    (f.norm_coe_le_norm _) (norm_nonneg _) (by positivity)

theorem wallMode_sum (hL : 0 < L) (ht : 0 < t) (x : U) (a : ℝ) (f : Profile) (i : U) :
    (∑' n, packetN L x (wallMode L a f i) n t) = slope L a * (N L t x i * f i) := by
  rw [N_fourier hL ht,← tsum_mul_right,← tsum_mul_left]
  exact tsum_congr fun n => by unfold packetN wallMode;ring

def freeHeat (L : ℝ) (f : Profile) : Heat := fun t x _ => act (N L) t f x

theorem freeHeat_sum (hL : 0 < L) (ht : 0 < t) (x y : U) (f : Profile) :
    freeHeat L f t x y = ∑' n, packetN L x (coeff f) n t := by
  rw [freeHeat,act_pos ht]
  exact N_transform hL ht x f.continuous

def corrected (L a b : ℝ) (f g : Profile) (n : ℕ) :=
  coeff g n - wallMode L a f 0 n - wallMode L b f 1 n

def speed (L a b : ℝ) (f g : Profile) (x : U) (t : ℝ) :=
  freeHeat L g t x 0 - slope L a * (N L t x 0 * f 0) - slope L b * (N L t x 1 * f 1)

theorem speed_sum (hL : 0 < L) (ht : 0 < t) (x : U) (a b : ℝ) (f g : Profile) :
    speed L a b f g x t = ∑' n, packetN L x (corrected L a b f g) n t := by
  have hg := packetN_sum hL ht x (coeff g) (C := 2*‖g‖) (fun n => coeff_bound g n)
  have hu := packetN_sum hL ht x _ (wallMode_bd L a f 0)
  have hv := packetN_sum hL ht x _ (wallMode_bd L b f 1)
  rw [speed,freeHeat_sum hL ht,← wallMode_sum hL ht x a f 0,← wallMode_sum hL ht x b f 1,
    ← hg.tsum_sub hu,← (hg.sub hu).tsum_sub hv]
  exact tsum_congr fun _ => by simp [packetN,corrected,mul_sub]

theorem freeHeat_deriv (hL : 0 < L) (hg : Gen L a b f g) (x y : U) (ht : 0 < t) :
    HasDerivAt (fun s => freeHeat L f s x y) (speed L a b f g x t) t := by
  have hb (n : ℕ) : ‖corrected L a b f g n‖ ≤
      2*‖g‖+‖slope L a‖*2*‖f‖+‖slope L b‖*2*‖f‖ :=
    (norm_sub_le ..).trans (add_le_add ((norm_sub_le ..).trans
      (add_le_add (coeff_bound g n) (wallMode_bd L a f 0 n))) (wallMode_bd L b f 1 n))
  obtain ⟨u,hu,h⟩ := packetN_bd hL ht x _ hb
  have hd (n : ℕ) (s : ℝ) : HasDerivAt (packetN L x (coeff f) n)
      (packetN L x (corrected L a b f g) n s) s := by
    have hh := (((((hasDerivAt_id' s).const_mul (freq L)).mul_const ((n:ℝ)^2)).neg.exp).mul_const
      (mode n x)).mul_const (coeff f n)
    unfold packetN decay corrected wallMode
    rw [hg.coefficient hL n]
    convert hh using 1
    simp only [Pi.neg_apply]
    ring
  rw [speed_sum hL ht]
  refine (hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi
    (fun n s _ => hd n s) h (half_lt_self ht)
    (packetN_sum hL ht x (coeff f) (C := 2*‖f‖) (fun n => coeff_bound f n))
    (half_lt_self ht)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact freeHeat_sum hL hs _ _ _

end Station
end KPZJT.Robin
