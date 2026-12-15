import KPZJT.Proofs.BarnesFold
import KPZJT.Proofs.SpectralBarnesFubini
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace KPZJT

variable {d : ℕ}

namespace BarnesDescent

variable {tau : Fin (d+1) → ℝ} {q : BarnesParams (d+1)}
  {C D : BarnesContourFamily (d+1)} {G : Fin (d+1) → ℂ → ℂ} {value : ℂ}

def jac (C : BarnesContourFamily (d+1)) (s : Fin (d+1) → ℝ) (k : Fin (d+1)) :=
  C.derivative k (fun j => C.point s j.1,s k)

def history (tau : Fin (d+1) → ℝ) (q : BarnesParams (d+1)) (C : BarnesContourFamily (d+1))
    (s : Fin (d+1) → ℝ) (k : Fin (d+1)) :=
  barnesLeftBoundary q (C.point s 0) *
    ∏ j : Fin d with j.val < k.val,
      barnesGaussianFactor tau q j.castSucc (C.point s j.castSucc) * jac C s j.castSucc *
        barnesTransitionKernel q j (C.point s j.castSucc) (C.point s j.succ)

def tailWeight (s : Fin (d+1) → ℝ) (k : Fin (d+1)) :=
  ∏ j ∈ Finset.Ioi k, dummy (s j)

def stage (tau : Fin (d+1) → ℝ) (q : BarnesParams (d+1)) (C : BarnesContourFamily (d+1))
    (G : Fin (d+1) → ℂ → ℂ) (k : Fin (d+1)) (s : Fin (d+1) → ℝ) :=
  history tau q C s k * jac C s k * G k (C.point s k) * tailWeight s k

theorem jac_update (s : Fin (d+1) → ℝ) {j k : Fin (d+1)} (hj : j < k) (t : ℝ) :
    jac C (Function.update s k t) j = jac C s j := by
  have he : (fun i : {i : Fin (d+1) // i < j} => C.point (Function.update s k t) i.1) =
      fun i => C.point s i.1 := funext fun i => C.point_update_of_lt s (i.2.trans hj) t
  rw [jac,jac,he,Function.update_of_ne hj.ne]

theorem jac_update_ae (hc : BarnesAdmissible tau q C) (s : Fin (d+1) → ℝ) (k : Fin (d+1)) :
    ∀ᵐ t : ℝ, jac C (Function.update s k t) k = deriv (C.slice s k) t := by
  filter_upwards [BarnesContourFamily.derivative_ae_agrees hc s k] with t ht
  have he : (fun i : {i : Fin (d+1) // i < k} => C.point (Function.update s k t) i.1) =
      fun i => C.point s i.1 := funext fun i => C.point_update_of_lt s i.2 t
  rw [jac,he,Function.update_self,ht]

theorem history_update (i : Fin d) (s : Fin (d+1) → ℝ) (t : ℝ) :
    history tau q C (Function.update s i.succ t) i.castSucc = history tau q C s i.castSucc := by
  rw [history,history,C.point_update_of_lt s (Fin.succ_pos _) t]
  refine congrArg (fun z => barnesLeftBoundary q (C.point s 0) * z) ?_
  apply Finset.prod_congr rfl
  intro j hj
  have hlt := (Finset.mem_filter.mp hj).2
  have h1 : j.succ < i.succ := Fin.succ_lt_succ_iff.mpr hlt
  have h2 := j.castSucc_lt_succ.trans h1
  rw [C.point_update_of_lt s h1, C.point_update_of_lt s h2, jac_update s h2]

theorem history_succ (i : Fin d) (s : Fin (d+1) → ℝ) :
    history tau q C s i.succ = history tau q C s i.castSucc *
      (barnesGaussianFactor tau q i.castSucc (C.point s i.castSucc) * jac C s i.castSucc *
        barnesTransitionKernel q i (C.point s i.castSucc) (C.point s i.succ)) := by
  have he : Finset.univ.filter (fun j : Fin d => j.val < i.succ.val) =
      insert i (Finset.univ.filter (fun j : Fin d => j.val < i.castSucc.val)) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff,
      Fin.val_succ,Fin.val_castSucc]
    omega
  rw [history,history,he,Finset.prod_insert (by simp),mul_comm (_ * barnesTransitionKernel ..)]
  simp only [mul_assoc]

theorem tail_update (s : Fin (d+1) → ℝ) (k : Fin (d+1)) (t : ℝ) :
    tailWeight (Function.update s k t) k = tailWeight s k := by
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_Ioi.mp hj).ne']

theorem tail_castSucc (s : Fin (d+1) → ℝ) (i : Fin d) :
    tailWeight s i.castSucc = dummy (s i.succ) * tailWeight s i.succ := by
  have he : Finset.Ioi i.castSucc = insert i.succ (Finset.Ioi i.succ) := by
    ext j
    simp only [Finset.mem_Ioi,Finset.mem_insert,Fin.lt_def,Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]
    omega
  rw [tailWeight,tailWeight,he,Finset.prod_insert (by simp)]

theorem factor (w : Fin (d+1) → ℂ) :
    barnesIntegrand tau q w = (∏ i, barnesGaussianFactor tau q i (w i)) *
      (barnesLeftBoundary q (w 0) * barnesRightBoundary q (w (Fin.last d))) *
      ∏ i, barnesTransitionKernel q i (w i.castSucc) (w i.succ) := by
  simp only [barnesIntegrand,barnesGaussianFactor,barnesTransitionKernel,barnesTransitionArg,
    barnesLeftBoundary,barnesRightBoundary,Finset.prod_mul_distrib,← Complex.exp_sum,
    Complex.ofReal_div,Complex.ofReal_ofNat,Finset.sum_div,div_mul_eq_mul_div,mul_assoc]

theorem stage_last (h : BarnesDescent tau q G value) :
    stage tau q C G (Fin.last d) = barnesPullback tau q C := by
  funext s
  have h1 : Finset.univ.filter (fun j : Fin d => j.val < (Fin.last d).val) = Finset.univ :=
    Finset.filter_true_of_mem fun j _ => j.isLt
  have h2 : Finset.Ioi (Fin.last d) = ∅ := by ext j; simp [Fin.le_last j]
  rw [stage,history,h1,tailWeight,h2,h.last,barnesPullback,factor,
    Fin.prod_univ_castSucc (fun i => barnesGaussianFactor tau q i (C.point s i))]
  change _ = _ * ∏ i, jac C s i
  rw [Fin.prod_univ_castSucc (jac C s)]
  simp only [Finset.prod_mul_distrib,Finset.prod_empty]
  ring

end BarnesDescent
end KPZJT
