import KPZJT.Proofs.BarnesStage
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace KPZJT

variable {d : ℕ}

namespace BarnesDescent

variable {tau : Fin (d+1) → ℝ} {q : BarnesParams (d+1)}
  {C D : BarnesContourFamily (d+1)} {G : Fin (d+1) → ℂ → ℂ} {value : ℂ}

theorem previous_succ (s : Fin (d+1) → ℝ) (i : Fin d) :
    C.previous s i.succ = C.point s i.castSucc := by
  rw [BarnesContourFamily.previous,dif_pos (by simp)]
  rfl

theorem avoids (hc : BarnesAdmissible tau q C) (s : Fin (d+1) → ℝ) (i : Fin (d+1)) :
    C.point s i ∉ barnesAvoidance q i := by
  obtain ⟨l,r,hγ,hl,hr,hd⟩ := hc.separation s i
  have hm : C.point s i ∈ range (C.slice s i) := ⟨s i,by
    rw [BarnesContourFamily.slice,BarnesContourFamily.point]⟩
  have hnc := Set.disjoint_left.mp hd hm
  have hn : C.point s i ∉ l ∪ r := by rw [hγ.components.1]; exact not_not.mpr hm
  have hk : C.point s i ∉ barnesEffectiveLeft q i (C.previous s i) ∪
      barnesEffectiveRight q i (C.previous s i) := fun h => hn (union_subset_union hl hr h)
  unfold barnesEffectiveLeft barnesEffectiveRight at hk
  unfold barnesAvoidance
  grind

set_option maxHeartbeats 600000 in
theorem reduce (h : BarnesDescent tau q G value) (hc : BarnesAdmissible tau q C)
    (i : Fin d) : collapse i.succ (stage tau q C G i.succ) = stage tau q C G i.castSucc := by
  funext s
  obtain ⟨l,r,hγ,hl,hr,hd⟩ := hc.separation s i.succ
  rw [previous_succ] at hl hr
  let γ := C.slice s i.succ
  let w := C.point s i.castSucc
  let a := history tau q C s i.castSucc * barnesGaussianFactor tau q i.castSucc w *
    jac C s i.castSucc * tailWeight s i.succ
  have he : (∫ t, stage tau q C G i.succ (Function.update s i.succ t)) =
      a * ∫ t : ℝ, deriv γ t • (barnesTransitionKernel q i w (γ t) * G i.succ (γ t)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [jac_update_ae hc s i.succ] with t ht
    rw [stage,history_succ,history_update i s,tail_update s,ht,jac_update s i.castSucc_lt_succ,
      C.point_update_of_lt s i.castSucc_lt_succ,C.point_update_same]
    dsimp only [a,γ,w,smul_eq_mul]
    ring
  rw [collapse,he,stage,h.step i _ (avoids hc s _) _ l r hγ hl hr hd,tail_castSucc]
  dsimp only [a,γ,w]
  ring

theorem finish (h : BarnesDescent tau q G value) (hc : BarnesAdmissible tau q C) :
    collapse 0 (stage tau q C G 0) =
      fun s => dummy (s 0) * (tailWeight s (0 : Fin (d+1)) * value) := by
  funext s
  obtain ⟨l,r,hγ,hl,hr,hd⟩ := hc.separation s 0
  have h0 : C.previous s 0 = 0 := by simp [BarnesContourFamily.previous]
  rw [h0] at hl hr
  let γ := C.slice s 0
  have he : (∫ t, stage tau q C G 0 (Function.update s 0 t)) =
      tailWeight s 0 * ∫ t : ℝ, deriv γ t • (barnesLeftBoundary q (γ t) * G 0 (γ t)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [jac_update_ae hc s 0] with t ht
    rw [stage,history,tail_update s,ht,C.point_update_same]
    simp only [Fin.val_zero,not_lt_zero',Finset.filter_false,Finset.prod_empty,mul_one,γ,smul_eq_mul]
    ring
  rw [collapse,he,h.first _ l r hγ hl hr hd]

end BarnesDescent
end KPZJT
