import KPZJT.Proofs.NoiseHeat
import KPZJT.Proofs.NoiseBudget
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


variable {L T t M : ℝ} {r s : U} {Z Y : Field T}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem fourier_sub {f g : U → E} (hf : Continuous f) (hg : Continuous g) (k : ℕ) :
    fourier f k - fourier g k = fourier (fun y => f y - g y) k := by
  simp only [fourier,smul_sub,integral_sub (fourier_int hf k) (fourier_int hg k)]

theorem fourier_bound {f : U → ℝ} {g : U → E} (hf : Continuous f) (hg : Continuous g)
    (hm : ∀ y, ‖g y‖ ≤ M) (c : ℝ) :
    SquareBound (fourier (fun y => (c*f y) • g y)) ((c*M)^2 * ∫ y, (f y)^2) := by
  let w : C(U,E) := ⟨fun y => (c*f y) • g y,(continuous_const.mul hf).smul hg⟩
  refine ⟨_,mode_parseval w,?_⟩
  rw [← integral_const_mul]
  apply integral_mono (intU (w.continuous.norm.pow 2)) ((intU (hf.pow 2)).const_mul _)
  intro y
  change ‖(c*f y) • g y‖^2 ≤ (c*M)^2 * f y^2
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_pow,mul_pow,mul_right_comm (c^2) (M^2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hm y) 2)
    (by positivity)

theorem fourier_step {f g : U → ℝ} {z : U → E} (hf : Continuous f) (hg : Continuous g)
    (hz : Continuous z) (hm : ∀ y, ‖z y‖ ≤ M) (c : ℝ) :
    SquareBound (fun k => fourier (fun y => (c*f y) • z y) k -
      fourier (fun y => (c*g y) • z y) k) ((c*M)^2 * ∫ y, (f y-g y)^2) := by
  have h1 : Continuous (fun y => (c*f y) • z y) := (hf.const_mul c).smul hz
  have h2 : Continuous (fun y => (c*g y) • z y) := (hg.const_mul c).smul hz
  simp_rw [fourier_sub h1 h2,← sub_smul,← mul_sub]
  exact fourier_bound (hf.sub hg) hz hm c

theorem fourier_change {f : U → ℝ} {z w : U → E} (hf : Continuous f) (hz : Continuous z)
    (hw : Continuous w) (hm : ∀ y, ‖z y - w y‖ ≤ M) (c : ℝ) :
    SquareBound (fun k => fourier (fun y => (c*f y) • z y) k -
      fourier (fun y => (c*f y) • w y) k) ((c*M)^2 * ∫ y, (f y)^2) := by
  have h1 : Continuous (fun y => (c*f y) • z y) := (hf.const_mul c).smul hz
  have h2 : Continuous (fun y => (c*f y) • w y) := (hf.const_mul c).smul hw
  simp_rw [fourier_sub h1 h2,← smul_sub]
  exact fourier_bound hf (hz.sub hw) hm c

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem zero_bound : SquareBound (fun _ : ℕ => (0:E)) 0 :=
  ⟨0,by simp,le_rfl⟩

theorem profile_bound (Z : Field T) (s y : U) : ‖profileAt Z s y‖ ≤ ‖Z‖ :=
  (norm_fst_le _).trans (Z.norm_coe_le_norm (s,y))

theorem packet_square (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (hZ : Predict Z)
    (r x : U) (ht : t ∈ Ioo (0:ℝ) r) :
    SquareBound (fun k => (packet hL a b hZ r x).hi.data k t)
      (((Real.sqrt L)⁻¹*‖Z‖)^2 * pair L a b 0 x x (T*((r:ℝ)-t))) := by
  have hp := mul_pos hT (sub_pos.mpr ht.2)
  simp_rw [packet_data hL a b hT hZ r x ht,pair,add_zero,← K_square hL a b hp]
  exact fourier_bound (Regular.spatial (good_K hL a b).reg hp x) (profileAt_cont Z _)
    (profile_bound Z _) _

theorem packet_step (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (hZ : Predict Z)
    (hrs : r ≤ s) (x y : U) (ht : t ∈ Ioo (0:ℝ) r) :
    SquareBound (fun k => (packet hL a b hZ r x).hi.data k t -
      (packet hL a b hZ s y).hi.data k t)
      (((Real.sqrt L)⁻¹*‖Z‖)^2 * energy L a b (T*((s:ℝ)-r)) x y (T*((r:ℝ)-t))) := by
  have hu : t ∈ Ioo (0:ℝ) s := ⟨ht.1,ht.2.trans_le hrs⟩
  have hx := Regular.spatial (good_K hL a b).reg (mul_pos hT (sub_pos.mpr ht.2)) x
  have hy := Regular.spatial (good_K hL a b).reg (mul_pos hT (sub_pos.mpr hu.2)) y
  simp only [packet_data hL a b hT hZ r x ht,packet_data hL a b hT hZ s y hu,
    energy,show T*((r:ℝ)-t)+T*((s:ℝ)-r)=T*((s:ℝ)-t) by ring]
  exact fourier_step hx hy (profileAt_cont Z (clamp t)) (profile_bound Z _) _

theorem packet_change (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (hZ : Predict Z)
    (hY : Predict Y) (r x : U) (ht : t ∈ Ioo (0:ℝ) r)
    (hm : ∀ y, ‖Z (clamp t,y)-Y (clamp t,y)‖ ≤ M) :
    SquareBound (fun k => (packet hL a b hZ r x).hi.data k t -
      (packet hL a b hY r x).hi.data k t)
      (((Real.sqrt L)⁻¹*M)^2 * pair L a b 0 x x (T*((r:ℝ)-t))) := by
  have hp := mul_pos hT (sub_pos.mpr ht.2)
  have hx := Regular.spatial (good_K hL a b).reg hp x
  simp only [packet_data hL a b hT hZ r x ht,packet_data hL a b hT hY r x ht,
    pair,add_zero,← K_square hL a b hp]
  exact fourier_change hx (profileAt_cont Z _) (profileAt_cont Y _)
    (fun y => (norm_fst_le (Z (clamp t,y)-Y (clamp t,y))).trans (hm y)) _

end KPZJT.Robin
