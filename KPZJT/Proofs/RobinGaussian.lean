import KPZJT.Proofs.Brownian
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KPZJT.Robin

abbrev U := unitInterval

def N (L t : ℝ) (x y : U) : ℝ := L * neumannKernel L t (L*x) (L*y)

def gauss (L t z : ℝ) := L * heatGaussian t (L*z)

def image (L t z : ℝ) (k : ℤ) := gauss L t (z + 2*k)

def tail (c : ℝ) (k : ℤ) := Real.exp (-(c * (k:ℝ)^2))

theorem summable_tailNat {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => Real.exp (-(c * (n : ℝ)^2))) := by
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) ?_
    (summable_geometric_of_lt_one (Real.exp_pos (-c)).le (Real.exp_lt_one_iff.mpr (by linarith)))
  intro n
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  have hh : (n : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  nlinarith

theorem summable_tail {c : ℝ} (hc : 0 < c) : Summable (tail c) := by
  simp only [summable_int_iff_summable_nat_and_neg,tail,Int.cast_natCast,Int.cast_neg,neg_sq]
  exact ⟨summable_tailNat hc,summable_tailNat hc⟩

def scale (L t : ℝ) := L^2/(2*t)

def prefactor (L t : ℝ) := L / Real.sqrt (2*Real.pi*t)

theorem gauss_eq (L t z : ℝ) :
    gauss L t z = prefactor L t * Real.exp (-(scale L t * z^2)) := by
  have he : -(L*z)^2/(2*t) = -(scale L t * z^2) := by unfold scale; ring
  unfold gauss heatGaussian prefactor
  rw [he]
  ring

variable {L t T : ℝ}

theorem prefactor_pos (hL : 0 < L) (ht : 0 < t) : 0 < prefactor L t := by
  unfold prefactor
  positivity

theorem scale_pos (hL : 0 < L) (ht : 0 < t) : 0 < scale L t := by
  unfold scale
  positivity

theorem gauss_pos (hL : 0 < L) (ht : 0 < t) (z : ℝ) : 0 < gauss L t z := by
  rw [gauss_eq]
  exact mul_pos (prefactor_pos hL ht) (Real.exp_pos _)

theorem image_bounds (x y : U) (k : ℤ) :
    let d := (x:ℝ)-y
    d^2 ≤ (d + 2*k)^2 ∧ d^2 ≤ ((x:ℝ)+y+2*k)^2 := by
  have hx := x.property
  have hy := y.property
  dsimp only
  rw [sq_le_sq,sq_le_sq]
  rcases lt_trichotomy k 0 with h|rfl|h
  · have hn : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    constructor <;> apply le_trans _ (neg_le_abs _) <;> rw [abs_le] <;> constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  · simp only [Int.cast_zero,mul_zero,add_zero,le_refl,true_and]
    apply le_trans _ (le_abs_self _)
    rw [abs_le]; constructor <;> linarith [hx.1,hy.1]
  have hn : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  constructor <;> apply le_trans _ (le_abs_self _) <;> rw [abs_le] <;> constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

def envelope (L T : ℝ) (k : ℤ) := Real.exp (5*scale L T) * tail (scale L T) k

theorem envelope_sum (hL : 0 < L) (hT : 0 < T) : Summable (envelope L T) :=
  (summable_tail (scale_pos hL hT)).mul_left _

theorem image_le (hL : 0 < L) (ht : 0 < t) (htT : t ≤ T) {d z : ℝ}
    (hd : |d| ≤ 1) (hz : |z| ≤ 2) (k : ℤ) (h : d^2 ≤ (z+2*k)^2) :
    image L t z k ≤ gauss L t d * envelope L T k := by
  rw [image,gauss_eq,gauss_eq,envelope,tail,mul_assoc,← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (prefactor_pos hL ht).le
  rw [Real.exp_le_exp]
  have h0 : scale L T ≤ scale L t :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have h1 : (k:ℝ)^2 - 5 ≤ (z+2*k)^2 - d^2 := by
    nlinarith [sq_abs z,sq_abs d,sq_nonneg (z+(k:ℝ)),sq_nonneg (k:ℝ),
      abs_nonneg z,abs_nonneg d]
  have h2 := mul_le_mul_of_nonneg_left h1 (scale_pos hL (ht.trans_le htT)).le
  have h3 := mul_le_mul_of_nonneg_right h0 (sub_nonneg.mpr h)
  linarith

theorem image_compare (hL : 0 < L) (ht : 0 < t) (htT : t ≤ T) (x y : U) (k : ℤ) :
    image L t (x-y) k ≤ gauss L t (x-y) * envelope L T k ∧
    image L t (x+y) k ≤ gauss L t (x-y) * envelope L T k := by
  have hd : |(x:ℝ)-y| ≤ 1 := by rw [abs_le]; constructor <;>
    linarith [x.property.1,x.property.2,y.property.1,y.property.2]
  have hz : |(x:ℝ)+y| ≤ 2 := by rw [abs_le]; constructor <;>
    linarith [x.property.1,x.property.2,y.property.1,y.property.2]
  exact ⟨image_le hL ht htT hd (hd.trans (by norm_num)) k (image_bounds x y k).1,
    image_le hL ht htT hd hz k (image_bounds x y k).2⟩

theorem image_sums (hL : 0 < L) (ht : 0 < t) (x y : U) :
    Summable (image L t (x-y)) ∧ Summable (image L t (x+y)) := by
  have hs := (envelope_sum hL ht).mul_left (gauss L t (x-y))
  exact ⟨hs.of_nonneg_of_le (fun _ => (gauss_pos hL ht _).le)
    (fun k => (image_compare hL ht le_rfl x y k).1),
    hs.of_nonneg_of_le (fun _ => (gauss_pos hL ht _).le)
    (fun k => (image_compare hL ht le_rfl x y k).2)⟩

theorem image_terms (L t : ℝ) (x y : U) (k : ℤ) :
    L * (heatGaussian t (L*x-L*y+2*k*L) + heatGaussian t (L*x+L*y+2*k*L)) =
      image L t (x-y) k + image L t (x+y) k := by
  unfold image gauss
  rw [mul_add]
  ring_nf

theorem neumann_summable (hL : 0 < L) (ht : 0 < t) (x y : U) :
    Summable fun k : ℤ =>
      heatGaussian t (L*x-L*y+2*k*L) + heatGaussian t (L*x+L*y+2*k*L) := by
  obtain ⟨h1,h2⟩ := image_sums hL ht x y
  refine ((h1.add h2).mul_left L⁻¹).congr fun k => ?_
  rw [← image_terms,inv_mul_cancel_left₀ hL.ne']

theorem N_eq (hL : 0 < L) (ht : 0 < t) (x y : U) :
    N L t x y = (∑' k, image L t (x-y) k) + ∑' k, image L t (x+y) k := by
  obtain ⟨h1,h2⟩ := image_sums hL ht x y
  simp only [N,neumannKernel,← tsum_mul_left,image_terms,h1.tsum_add h2]

def comparison (L T : ℝ) := 2 * ∑' k, envelope L T k

theorem N_compare (hL : 0 < L) (ht : 0 < t) (htT : t ≤ T) (x y : U) :
    gauss L t (x-y) ≤ N L t x y ∧ N L t x y ≤ comparison L T * gauss L t (x-y) := by
  obtain ⟨h1,h2⟩ := image_sums hL ht x y
  rw [N_eq hL ht]
  constructor
  · have h := h1.le_tsum 0 (fun _ _ => (gauss_pos hL ht _).le)
    simp only [image,Int.cast_zero,mul_zero,add_zero] at h
    exact h.trans (le_add_of_nonneg_right (tsum_nonneg fun _ => (gauss_pos hL ht _).le))
  have hs := (envelope_sum hL (ht.trans_le htT)).mul_left (gauss L t (x-y))
  have hm := image_compare hL ht htT x y
  apply (add_le_add (h1.tsum_le_tsum (fun k => (hm k).1) hs)
    (h2.tsum_le_tsum (fun k => (hm k).2) hs)).trans_eq
  rw [tsum_mul_left,comparison]
  ring

end KPZJT.Robin
