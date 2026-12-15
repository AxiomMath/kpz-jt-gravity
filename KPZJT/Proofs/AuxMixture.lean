import KPZJT.Proofs.AuxCurrent
import KPZJT.Proofs.AuxConditional
noncomputable section
open Filter Set
open scoped Topology BigOperators
namespace KPZJT.Aux

variable {q : ℝ} {R : BoundaryRoots} {w : List Bool → ℝ}


def tv (q : ℝ) (R S : BoundaryRoots) (N : ℕ) :=
  ∑ τ : Configuration N, |asepMass q (rootRates q R) τ - asepMass q (rootRates q S) τ|

theorem mix (R : BoundaryRoots) (w : List Bool → ℝ) (l : List Bool) :
    (R.C-R.D)*w l = R.C*shift R.D w l - R.D*shift R.C w l := by
  unfold shift
  ring

theorem mix_Z (R : BoundaryRoots) (w : List Bool → ℝ) (N : ℕ) :
    (R.C-R.D)*Z w N = R.C*Z (shift R.D w) N - R.D*Z (shift R.C w) N := by
  simp only [Z,Finset.mul_sum,← Finset.sum_sub_distrib,mix]

theorem Word.shift_identity (h : Word q R w) (N : ℕ) :
    (1-R.C*R.D)*Z (shift R.C w) N = (1+R.C)^2*Z w N - R.C*Z w (N+1) := by
  rw [Z_succ]
  simp only [Z,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,shift]
  apply Finset.sum_congr rfl
  intro τ _
  linear_combination R.C * h.left (List.ofFn τ)

theorem Word.mixture (h : Word q R w) {N : ℕ} (τ : Configuration N) :
    (R.C-R.D)*Z w N * (asepMass q (rootRates q R) τ -
      asepMass q (rootRates q {R with D := q * R.D}) τ) =
    -R.D * Z (shift R.C w) N * (asepMass q (rootRates q {R with C := q * R.C}) τ -
      asepMass q (rootRates q {R with D := q * R.D}) τ) := by
  have hm := mix R w (List.ofFn τ)
  rw [h.mass,h.shiftD.mass,h.shiftC.mass] at hm
  linear_combination hm - asepMass q (rootRates q {R with D := q * R.D}) τ * mix_Z R w N

theorem Word.tv_shift (h : Word q R w) (hC : 0 < R.C) (N : ℕ) :
    tv q R {R with D := q * R.D} N ≤
      2*((1+R.C)^2 - R.C*(Z w (N+1) / Z w N)) := by
  let S := {R with D := q * R.D}
  let T := {R with C := q * R.C}
  have hs : physicalRates q (rootRates q S) := rootRates_physical h.shiftD.fan.phys
  have ht : physicalRates q (rootRates q T) := rootRates_physical h.shiftC.fan.phys
  have hd := h.fan.phys.2.2.2.2.2.2.2
  have hz := h.pos N
  have hzc := h.shiftC.pos N
  have hcd : 0 < R.C-R.D := sub_pos.mpr (hd.trans_lt hC)
  have hp (τ : Configuration N) :
      Z w N * |asepMass q (rootRates q R) τ - asepMass q (rootRates q S) τ| ≤
      Z (shift R.C w) N * (asepMass q (rootRates q T) τ + asepMass q (rootRates q S) τ) := by
    have he := congrArg abs (h.mixture τ)
    rw [abs_mul,abs_of_pos (mul_pos hcd hz),abs_mul,
      abs_of_nonneg (mul_nonneg (neg_nonneg.mpr hd) hzc.le)] at he
    have he' := abs_sub_le_iff.mpr (show
        asepMass q (rootRates q T) τ - asepMass q (rootRates q S) τ ≤
          asepMass q (rootRates q T) τ + asepMass q (rootRates q S) τ ∧
        asepMass q (rootRates q S) τ - asepMass q (rootRates q T) τ ≤
          asepMass q (rootRates q T) τ + asepMass q (rootRates q S) τ from
      ⟨by linarith [asepMass_nonneg hs τ],by linarith [asepMass_nonneg ht τ]⟩)
    apply (mul_le_mul_iff_right₀ hcd).mp
    rw [← mul_assoc,he,← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hzc.le) he' (abs_nonneg _)
      (mul_pos hcd hzc).le
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun τ _ => hp τ)
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,sum_asepMass_eq_one ht,sum_asepMass_eq_one hs] at hb
  apply (mul_le_mul_iff_right₀ hz).mp
  refine hb.trans ?_
  have hn : 0 ≤ -R.C*R.D*Z (shift R.C w) N := mul_nonneg
    (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hC.le) hd) hzc.le
  rw [mul_left_comm,mul_sub,mul_left_comm (Z w N) R.C,mul_div_cancel₀ _ hz.ne']
  nlinarith [h.shift_identity N]

theorem Word.tv_shift_right (h : Word q R w) (hA : 0 < R.A) (N : ℕ) :
    tv q R {R with B := q * R.B} N ≤
      2*((1+R.A)^2 - R.A*(Z w (N+1) / Z w N)) := by
  have he := h.reflect.tv_shift hA N
  rw [Z_reflect,Z_reflect] at he
  refine le_trans (le_of_eq ?_) he
  symm
  have hf : Fan q {R with B := q*R.B} := h.reflect.shiftD.fan.flip
  exact Fintype.sum_equiv (revConfig N) _ _ fun τ =>
    congrArg abs (congrArg₂ (· - ·) (h.fan.mass_flip τ) (hf.mass_flip τ))

end KPZJT.Aux
