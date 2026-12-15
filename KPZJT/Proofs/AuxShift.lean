import KPZJT.Proofs.AuxWord
noncomputable section
open Filter Set
open scoped Topology BigOperators
namespace KPZJT.Aux

variable {q : ℝ} {R : BoundaryRoots} {w : List Bool → ℝ}


def shift (x : ℝ) (w : List Bool → ℝ) (l : List Bool) := (1+x)*w l - x*w (true::l)

theorem Word.shifted {x y : ℝ} (h : Word q R w) {S : BoundaryRoots} (hs : Fan q S)
    (hab : S.A = R.A) (hbb : S.B = R.B)
    (hxy : R.C * R.D = x*y) (hx : (1+R.C)*(1+R.D) = (1+x)*(1+y))
    (hqxy : S.C * S.D = q*x*y) (hqx : (1+S.C)*(1+S.D) = (1+q*x)*(1+y))
    (ha : R.A*x < 1) (hb : R.B*x < 1) : Word q S (shift x w) := by
  refine ⟨hs,?_,?_,?_,?_⟩
  · have h1 := h.left []
    have h2 := h.right []
    simp only [List.nil_append] at h2
    have he : (1-R.A*R.B*R.C*R.D)*shift x w [] = (1-R.A*x)*(1-R.B*x)*w [] := by
      rw [show R.A*R.B*R.C*R.D = R.A*R.B*(R.C*R.D) by ring,hxy]
      rw [hxy,hx] at h1
      unfold shift
      linear_combination x * R.A * R.B * h1 - x * h2
    have hp : 0 < (1-R.A*R.B*R.C*R.D)*shift x w [] :=
      he.symm ▸ mul_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)) h.base
    exact pos_of_mul_pos_right hp (sub_pos.mpr h.fan.abcd).le
  · intro l r
    unfold shift
    have he := h.bulk (true::l) r
    simp only [List.cons_append] at he
    linear_combination (1+x) * h.bulk l r - x * he
  · intro r
    have h1 := h.left r
    have h2 := h.left (true::r)
    have h3 := h.bulk [] r
    simp only [List.nil_append,List.cons_append] at h3
    rw [hxy,hx] at h1 h2
    rw [hqxy,hqx]
    unfold shift
    linear_combination (1+q*x)*h1 - q*x*h2 - x*h3
  intro l
  rw [hab,hbb]
  have he := h.right (true::l)
  simp only [List.cons_append] at he
  unfold shift
  linear_combination (1+x) * h.right l - x * he

theorem Word.shiftD (h : Word q R w) : Word q {R with D := q * R.D} (shift R.D w) := by
  obtain ⟨hq,h1,a,c,b,b',d,d'⟩ := h.fan.phys
  have hbd : R.B * R.D < 1 := by nlinarith [mul_nonneg (show 0 ≤ R.B+1 by linarith) (neg_nonneg.mpr d')]
  have hD : -1 < q * R.D := d.trans_le (by nlinarith)
  exact h.shifted (y := R.C) ⟨⟨hq,h1,a,c,b,b',hD,mul_nonpos_of_nonneg_of_nonpos hq d'⟩,h.fan.ac⟩
    rfl rfl (mul_comm ..) (mul_comm ..) (mul_comm ..) (mul_comm ..)
    ((mul_nonpos_of_nonneg_of_nonpos a d').trans_lt zero_lt_one) hbd

theorem Word.shiftC (h : Word q R w) : Word q {R with C := q * R.C} (shift R.C w) := by
  obtain ⟨hq,h1,a,c,b,b',d,d'⟩ := h.fan.phys
  have hc : R.A * (q * R.C) < 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left c h1.le) a).trans_lt h.fan.ac
  exact h.shifted (y := R.D) ⟨⟨hq,h1,a,mul_nonneg hq c,b,b',d,d'⟩,hc⟩ rfl rfl rfl rfl rfl rfl
    h.fan.ac ((mul_nonpos_of_nonpos_of_nonneg b' c).trans_lt zero_lt_one)

theorem Word.allFalse (h : Word q R w) (n : ℕ) : 0 < w (List.replicate n false) := by
  induction n generalizing R w with
  | zero => exact h.base
  | succ n ih =>
    have he (l) : w (false::l) = (1+R.D)*w l + R.C*shift R.D w l := by
      unfold shift
      linear_combination h.left l
    rw [List.replicate_succ,he]
    obtain ⟨_,_,_,c,_,_,d,_⟩ := h.fan.phys
    exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (ih h))
      (mul_nonneg c (ih h.shiftD).le)

theorem Word.pos (h : Word q R w) (n : ℕ) : 0 < Z w n := by
  let τ : Configuration n := fun _ => false
  have hpos : 0 < w (List.ofFn τ) := by
    simpa [τ,List.ofFn_const] using h.allFalse n
  rw [h.mass] at hpos
  exact pos_of_mul_pos_left hpos (asepMass_nonneg (rootRates_physical h.fan.phys) τ)

theorem Word.nonneg (h : Word q R w) (l : List Bool) : 0 ≤ w l := by
  have he := h.mass l.get
  rw [List.ofFn_get] at he
  rw [he]
  exact mul_nonneg (h.pos _).le (asepMass_nonneg (rootRates_physical h.fan.phys) _)

theorem Word.conditional (h : Word q R w) (l : List Bool) :
    R.C * w (true :: l) ≤ w (false :: l) := by
  have he : w (false :: l) - R.C * w (true :: l) = (1+R.D)*shift R.C w l := by
    unfold shift
    linear_combination h.left l
  rw [← sub_nonneg,he]
  have hd := h.fan.phys.2.2.2.2.2.2.1
  exact mul_nonneg (by linarith) (h.shiftC.nonneg _)

end KPZJT.Aux
