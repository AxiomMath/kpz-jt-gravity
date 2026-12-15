module

public import KPZJT.Defs.SpectralBarnes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Explicit real chamber and Barnes regularity witnesses, including a single block. -/

@[expose] public section

noncomputable section

open Set

namespace KPZJT

/-- eq:contour-domain and prop:chamber-evaluation, L4659–4667 and L4703–4706.
Tilt coordinates of the witness in every positive dimension. -/
def barnesExampleTilt (d : ℕ) (i : Fin (d + 1)) : ℝ := i.val

/-- prop:chamber-evaluation, L4703–4706. The chamber contains an explicit real point
in every positive dimension. -/
theorem realBarnesChamber_example (d : ℕ) :
    realBarnesChamber 1 ((d : ℝ) + 1) (barnesExampleTilt d) := by
  refine ⟨by norm_num [barnesExampleTilt], ?_, ?_⟩
  · intro i j hij
    change (i.val : ℝ) < (j.val : ℝ)
    exact_mod_cast (show i.val < j.val from hij)
  · simp [barnesExampleTilt]
    linarith [Nat.cast_nonneg (α := ℝ) d]

private theorem not_nonpositive_of_pos_re (z : ℂ) (hz : 0 < z.re) :
    z ∉ nonpositiveIntegers := by
  rintro ⟨n, hn⟩
  have h := congrArg Complex.re hn
  simp at h
  linarith

private theorem not_nonnegative_of_neg_re (z : ℂ) (hz : z.re < 0) :
    z ∉ nonnegativeIntegers := by
  rintro ⟨n, hn⟩
  have h := congrArg Complex.re hn
  simp at h
  linarith

/-- eq:contour-domain and S-ct:def2, L4659–4667 and L9240–9258. The explicit real chamber
point also meets each Barnes collision exclusion. -/
theorem barnesDomain_example (d : ℕ) :
    ((1 : ℂ), (d : ℂ) + 1, fun i => (barnesExampleTilt d i : ℂ)) ∈ barnesDomain d := by
  refine ⟨not_nonpositive_of_pos_re _ ?_, fun i => not_nonpositive_of_pos_re _ ?_,
    fun i => not_nonnegative_of_neg_re _ ?_, not_nonpositive_of_pos_re _ ?_⟩
  · norm_num [barnesExampleTilt, Complex.mul_re]
  · simp [barnesExampleTilt, Complex.mul_re]
    have hi : (i.val : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show i.val ≤ d by omega)
    linarith
  · simp [barnesDelta, barnesExampleTilt]
  · simp
    positivity

/-- eq:contour-domain, L4659–4667. The one-block zero-tilt denominator can be nonresonant. -/
theorem barnesDomain_oneBlock : ((1 : ℂ), (1 : ℂ), 0) ∈ barnesDomain 0 := by
  have heq : (fun i : Fin 1 => (barnesExampleTilt 0 i : ℂ)) = 0 := by
    funext i
    simp [barnesExampleTilt, Fin.fin_one_eq_zero i]
  simpa [heq] using barnesDomain_example 0

end KPZJT
