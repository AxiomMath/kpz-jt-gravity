import KPZJT.Proofs.AuxShift
noncomputable section
open Filter Set
open scoped Topology BigOperators
namespace KPZJT.Aux

variable {q : ℝ} {R : BoundaryRoots} {w : List Bool → ℝ}


def flip (R : BoundaryRoots) : BoundaryRoots := ⟨R.C,R.D,R.A,R.B⟩

def invert (l : List Bool) := l.reverse.map Bool.not

def reflect (w : List Bool → ℝ) (l : List Bool) := w (invert l)

theorem Fan.flip (h : Fan q R) : Fan q (Aux.flip R) := by
  obtain ⟨hq,h1,a,c,b,b',d,d'⟩ := h.phys
  exact ⟨⟨hq,h1,c,a,d,d',b,b'⟩,(mul_comm _ _).trans_lt h.ac⟩

theorem Word.reflect (h : Word q R w) : Word q (flip R) (Aux.reflect w) := by
  refine ⟨h.fan.flip,h.base,?_,?_,?_⟩
  · intro l r
    have he := h.bulk (invert r) (invert l)
    rw [add_comm (w _)] at he
    simpa [Aux.reflect,invert,List.append_assoc] using he
  · intro r
    simpa [Aux.reflect,invert,flip] using h.right (invert r)
  intro l
  simpa [Aux.reflect,invert,flip] using h.left (invert l)

def revConfig (N : ℕ) : Configuration N ≃ Configuration N where
  toFun τ i := !(τ i.rev)
  invFun τ i := !(τ i.rev)
  left_inv τ := by ext; simp
  right_inv τ := by ext; simp

theorem invert_ofFn {N : ℕ} (τ : Configuration N) :
    invert (List.ofFn τ) = List.ofFn (revConfig N τ) := by
  apply List.ext_getElem
  · simp [invert]
  intro i h1 h2
  simp [invert,List.getElem_reverse,revConfig,Fin.rev]
  congr 1
  exact Fin.ext (by simp; omega)

theorem Z_reflect (w : List Bool → ℝ) (n : ℕ) : Z (reflect w) n = Z w n := by
  exact Fintype.sum_equiv (revConfig n) _ _ fun τ => congrArg w (invert_ofFn τ)

theorem Fan.mass_flip (h : Fan q R) {N : ℕ} (τ : Configuration N) :
    asepMass q (rootRates q (Aux.flip R)) τ = asepMass q (rootRates q R) (revConfig N τ) := by
  obtain ⟨w,hw⟩ := h.word
  have he := hw.reflect.mass τ
  rw [Z_reflect,reflect,invert_ofFn,hw.mass] at he
  exact mul_left_cancel₀ (hw.pos _).ne' he.symm

theorem Fan.cond (h : Fan q R) {N : ℕ} (τ : Configuration (N+1)) :
    R.C * asepMass q (rootRates q R) (Function.update τ 0 true) ≤
      asepMass q (rootRates q R) (Function.update τ 0 false) := by
  obtain ⟨w,hw⟩ := h.word
  apply (mul_le_mul_iff_right₀ (hw.pos (N+1))).mp
  rw [mul_left_comm,← hw.mass,← hw.mass]
  simp only [List.ofFn_succ,Function.update_self,Function.update_of_ne (Fin.succ_ne_zero _)]
  exact hw.conditional _

end KPZJT.Aux

namespace KPZJT

theorem aux_left_conditional {q : ℝ} {R : BoundaryRoots} (h : physicalRoots q R)
    (ha : R.A * R.C < 1) {N : ℕ} (τ : Configuration (N+1)) :
    R.C * asepMass q (rootRates q R) (Function.update τ 0 true) ≤
      asepMass q (rootRates q R) (Function.update τ 0 false) :=
  Aux.Fan.cond ⟨h,ha⟩ τ

theorem aux_right_conditional {q : ℝ} {R : BoundaryRoots} (h : physicalRoots q R)
    (ha : R.A * R.C < 1) {N : ℕ} (τ : Configuration (N+1)) :
    R.A * asepMass q (rootRates q R) (Function.update τ (Fin.last N) false) ≤
      asepMass q (rootRates q R) (Function.update τ (Fin.last N) true) := by
  have hf : Aux.Fan q R := ⟨h,ha⟩
  have he := hf.flip.cond (Aux.revConfig _ τ)
  have hrev (b : Bool) :
      Aux.revConfig (N+1) (Function.update (Aux.revConfig (N+1) τ) 0 b) =
        Function.update τ (Fin.last N) (!b) := by
    ext i
    by_cases hi : i = Fin.last N
    · simp [hi,Aux.revConfig]
    have hj : i.rev ≠ 0 := fun h => hi (by simpa using congrArg Fin.rev h)
    simp [Aux.revConfig,Function.update_of_ne hi,Function.update_of_ne hj]
  rw [hf.mass_flip,hf.mass_flip,hrev,hrev] at he
  exact he

end KPZJT
