import KPZJT.Proofs.AuxShift
noncomputable section
open Filter Set
open scoped Topology BigOperators
namespace KPZJT.Aux

variable {q : ℝ} {R : BoundaryRoots} {w : List Bool → ℝ}


theorem sum_head {N : ℕ} (f : Configuration (N+1) → ℝ) :
    ∑ τ, f τ = (∑ τ : Configuration N, f (Fin.cons true τ)) +
      (∑ τ : Configuration N, f (Fin.cons false τ)) := by
  let e := Fin.consEquiv (fun _ : Fin (N+1) => Bool)
  rw [← e.sum_comp f,Fintype.sum_prod_type,Fintype.sum_bool]
  rfl

theorem Z_succ (w : List Bool → ℝ) (N : ℕ) :
    Z w (N+1) = Z (fun l => w (true::l)) N + Z (fun l => w (false::l)) N := by
  simp only [Z,sum_head,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ]

def rate (q : ℝ) (a b : Bool) :=
  if a then (if b then (0:ℝ) else 1) else (if b then -q else 0)

def flux (q : ℝ) (w : List Bool → ℝ) {N : ℕ} (i : Fin N) :=
  ∑ τ : Configuration (N+1), w (List.ofFn τ) * rate q (τ i.castSucc) (τ i.succ)

theorem flux_zero {N : ℕ} (h : ∀ r, w (true::false::r) - q * w (false::true::r) =
    (1-q)*(w (true::r)+w (false::r))) :
    flux q w (0 : Fin (N+1)) = (1-q)*Z w (N+1) := by
  rw [flux,sum_head,sum_head (N := N),sum_head (N := N),Z_succ]
  simp only [Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,List.ofFn_succ,
    rate,Bool.false_eq_true,ite_false,ite_true,mul_zero,Finset.sum_const_zero,mul_one,zero_add,
    add_zero,Z,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  simpa only [mul_neg,← sub_eq_add_neg,mul_comm q] using h (List.ofFn τ)

theorem flux_succ {N : ℕ} (i : Fin N) : flux q w i.succ =
    flux q (fun l => w (true::l)) i + flux q (fun l => w (false::l)) i := by
  rw [flux,sum_head]
  simp only [flux,← Fin.succ_castSucc,Fin.cons_succ,List.ofFn_succ,Fin.cons_zero]

theorem flux_const (h : ∀ l r, w (l ++ [true,false] ++ r) - q * w (l ++ [false,true] ++ r) =
    (1-q)*(w (l ++ [true] ++ r) + w (l ++ [false] ++ r))) {N : ℕ} (i : Fin N) :
    flux q w i = (1-q)*Z w N := by
  induction N generalizing w with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases (flux_zero (fun r => h [] r)) (fun j => ?_) i
    rw [flux_succ,ih (fun l r => h (true::l) r),ih (fun l r => h (false::l) r),← mul_add,Z_succ w]

def avg01 (q : ℝ) (R : BoundaryRoots) (N : ℕ) :=
  (∑ i : Fin (N+1), (∑ τ : Configuration (N+2), asepMass q (rootRates q R) τ *
     (if τ i.castSucc = false ∧ τ i.succ = true then (1:ℝ) else 0))) / ((N:ℝ)+1)

def site {N : ℕ} (q : ℝ) (R : BoundaryRoots) (i : Fin N) :=
  ∑ τ : Configuration N, asepMass q (rootRates q R) τ * (if τ i then (1:ℝ) else 0)

theorem site_range {N : ℕ} (h : Fan q R) (i : Fin N) : site q R i ∈ Icc (0:ℝ) 1 := by
  have hR := rootRates_physical h.phys
  constructor
  · apply Finset.sum_nonneg
    intro τ _
    exact mul_nonneg (asepMass_nonneg hR _) (by split <;> norm_num)
  rw [← sum_asepMass_eq_one (N := N) hR]
  apply Finset.sum_le_sum
  intro τ _
  exact mul_le_of_le_one_right (asepMass_nonneg hR _) (by split <;> norm_num)

theorem Word.flux (h : Word q R w) {N : ℕ} (i : Fin N) :
    (1-q)*(Z w N / Z w (N+1)) =
      site q R i.castSucc - site q R i.succ + (1-q) *
        (∑ τ : Configuration (N+1), asepMass q (rootRates q R) τ *
          (if τ i.castSucc = false ∧ τ i.succ = true then (1:ℝ) else 0)) := by
  rw [← mul_div_assoc,div_eq_iff (h.pos _).ne',← flux_const h.bulk i]
  simp only [Aux.flux,h.mass,site,← Finset.sum_sub_distrib,Finset.mul_sum,
    ← Finset.sum_add_distrib,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro τ _
  cases h1 : τ i.castSucc <;> cases h2 : τ i.succ <;> simp [rate] <;> ring

theorem Word.avg (h : Word q R w) (N : ℕ) :
    Z w (N+1) / Z w (N+2) - avg01 q R N =
      (site q R (0 : Fin (N+2)) - site q R (Fin.last (N+1))) / (((N:ℝ)+1)*(1-q)) := by
  have he := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin (N+1))) = Finset.univ) (fun i _ => h.flux i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at he
  have ht := Fin.sum_univ_castSucc (fun i : Fin (N+2) => site q R i)
  have hu := Fin.sum_univ_succ (fun i : Fin (N+2) => site q R i)
  have hq := h.fan.phys.2.1
  unfold avg01
  field_simp
  linear_combination he + hu - ht

end KPZJT.Aux
