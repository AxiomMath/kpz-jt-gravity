import KPZJT.Proofs.BarnesReduction
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace KPZJT

variable {d : ℕ}

namespace BarnesDescent

variable {tau : Fin (d+1) → ℝ} {q : BarnesParams (d+1)}
  {C D : BarnesContourFamily (d+1)} {G : Fin (d+1) → ℂ → ℂ} {value : ℂ}

theorem stage_integral (h : BarnesDescent tau q G value) (hc : BarnesAdmissible tau q C)
    (i : Fin (d+1)) : Integrable (stage tau q C G i) ∧
      (∫ s, stage tau q C G i s) = ∫ s, barnesPullback tau q C s := by
  induction i using Fin.reverseInduction with
  | last => rw [h.stage_last]; exact ⟨hc.integrable,rfl⟩
  | cast i ih =>
    have he := collapse_integral i.succ ih.1
    rw [h.reduce hc i] at he
    exact ⟨he.1,he.2.trans ih.2⟩

theorem pullback_integral (h : BarnesDescent tau q G value) (hc : BarnesAdmissible tau q C) :
    (∫ s, barnesPullback tau q C s) =
      ∫ s : Fin (d+1) → ℝ, dummy (s 0) * (tailWeight s 0 * value) := by
  have hi := h.stage_integral hc 0
  have he := (collapse_integral 0 hi.1).2
  rw [h.finish hc] at he
  exact (he.trans hi.2).symm

theorem independent (h : BarnesDescent tau q G value) (hC : BarnesAdmissible tau q C)
    (hD : BarnesAdmissible tau q D) :
    barnesContourValue tau q C = barnesContourValue tau q D := by
  rw [barnesContourValue,barnesContourValue,h.pullback_integral hC,h.pullback_integral hD]

end BarnesDescent
end KPZJT
