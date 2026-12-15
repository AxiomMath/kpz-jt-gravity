import KPZJT.Proofs.RobinModes
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace KPZJT.Robin

theorem intU {E : Type*} [NormedAddCommGroup E] {f : U → E} (hf : Continuous f) :
    Integrable f := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem norm_intU {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : U → E}
    {c : ℝ} (h : ∀ x, ‖f x‖ ≤ c) : ‖∫ x, f x‖ ≤ c := by
  simpa using norm_integral_le_of_norm_le_const (μ := volume) (f := f) (C := c) (ae_of_all _ h)

theorem integral_series {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℕ → U → E} {a : ℕ → ℝ} (hc : ∀ n, Continuous (F n))
    (ha : Summable a) (hb : ∀ n x, ‖F n x‖ ≤ a n) :
    ∫ x, ∑' n, F n x = ∑' n, ∫ x, F n x := by
  refine (integral_tsum_of_summable_integral_norm (fun n => intU (hc n)) ?_).symm
  exact ha.of_norm_bounded fun n => norm_intU fun x => by simpa using hb n x

variable {L t s : ℝ}

theorem N_symm (hL : 0 < L) (ht : 0 < t) (x y : U) : N L t x y = N L t y x := by
  rw [N_fourier hL ht,N_fourier hL ht]
  exact tsum_congr fun n => by ring

theorem N_pos (hL : 0 < L) (ht : 0 < t) (x y : U) : 0 < N L t x y :=
  (gauss_pos hL ht _).trans_le (N_compare hL ht le_rfl x y).1

def coeff (f : U → ℝ) (n : ℕ) := ∫ x, mode n x * f x

theorem N_transform (hL : 0 < L) (ht : 0 < t) (x : U) {f : U → ℝ} (hf : Continuous f) :
    ∫ y, N L t x y * f y = ∑' n, decay L t n * mode n x * coeff f n := by
  let g : Profile := ⟨f,hf⟩
  simp_rw [N_fourier hL ht,← tsum_mul_right]
  rw [integral_series (a := fun n => decay L t n * (2*2) * ‖g‖)]
  · refine tsum_congr fun n => ?_
    simp_rw [coeff, ← integral_const_mul, mul_assoc]
  · intro n
    exact ((continuous_const.mul (mode_cont n)).mul hf)
  · exact ((decay_sum hL ht).mul_right _).mul_right _
  intro n y
  rw [norm_mul]
  exact mul_le_mul (mode_prod_bound ..) (g.norm_coe_le_norm y) (norm_nonneg _)
    (by have := decay_pos L t n; positivity)

theorem N_mode (hL : 0 < L) (ht : 0 < t) (x : U) (n : ℕ) :
    ∫ y, N L t x y * mode n y = decay L t n * mode n x := by
  rw [N_transform hL ht _ (mode_cont n)]
  simp [coeff,mode_ortho]

theorem N_mass (hL : 0 < L) (ht : 0 < t) (x : U) : ∫ y, N L t x y = 1 := by
  simpa [mode,decay] using N_mode hL ht x 0

theorem N_comp (hL : 0 < L) (ht : 0 < t) (hs : 0 < s) (x y : U) :
    ∫ z, N L t x z * N L s z y = N L (t+s) x y := by
  simp_rw [N_symm hL hs _ y]
  rw [N_transform hL ht _ (Regular.spatial (regular_N hL) hs y), N_fourier hL (add_pos ht hs)]
  refine tsum_congr fun n => ?_
  simp_rw [coeff,mul_comm (mode n _) (N L s y _),N_mode hL hs,decay_add]
  ring

end KPZJT.Robin
