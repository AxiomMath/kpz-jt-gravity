import KPZJT.Proofs.MeshOperator
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KPZJT.Mesh
open FK
variable {e : ℝ}

theorem lattice_formula (he : 0 < e) (k : ℝ) (F : Site → ℂ) (n : ℕ) (l : ℤ) :
    latticeStep e k F (n,l) = (1/4 : ℂ) *
      ((Real.exp (-(k*e)) : ℂ) * ((Real.sqrt (1 - Real.exp (-e)^(n+1)) : ℂ) * F (n+1,l) +
        F (n,l+1)) + (Real.exp (k*e) : ℂ) *
        ((Real.sqrt (1 - Real.exp (-e)^n) : ℂ) * F (n-1,l) + F (n,l-1))) := by
  let q := Real.exp (-e)
  have h (s : ℂ) :
      ∑ b ∈ liftedNeighbors (n,l), liftedTilt q s (n,l) b * F b =
      (Complex.exp (-s) * (oscillatorScale q : ℂ)) *
        ((Real.sqrt (1 - q^(n+1)) : ℂ) * F (n+1,l) + F (n,l+1)) +
      (Complex.exp s * (oscillatorScale q : ℂ)) *
        ((Real.sqrt (1 - q^n) : ℂ) * F (n-1,l) + F (n,l-1)) := by
    simp (disch := simp <;> omega) only [liftedNeighbors,Finset.sum_insert,Finset.sum_singleton]
    cases n <;> simp +arith [liftedTilt,liftedTMinus,liftedTPlus,qAnnihilation] <;> ring
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hn : (Real.sqrt (1-q) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (sub_pos.mpr hq)).ne'
  unfold latticeStep
  dsimp only
  rw [h,oscillatorScale,Complex.ofReal_inv,Complex.ofReal_exp,Complex.ofReal_exp,
    Complex.ofReal_neg]
  unfold q at *
  field_simp

theorem embed_def (e : ℝ) (F : Site → ℂ) (x : Plane) :
    cellEmbedding e F x =
      if 0 ≤ row e x.1 then (e : ℂ)⁻¹ * F ((row e x.1).toNat,⌊x.2/e⌋) else 0 := rfl

theorem weight_row {x : ℝ} {j : ℤ} {n : ℕ} (h : row e x + j = n) :
    weight e x j = Real.sqrt (1 - Real.exp (-e)^n) := by
  rw [weight,h,Int.cast_natCast,← Real.exp_nat_mul]
  ring_nf

theorem weight_zero (he : 0 < e) {x : ℝ} {j : ℤ} (h : row e x + j ≤ 0) :
    weight e x j = 0 := by
  rw [weight,Real.sqrt_eq_zero_of_nonpos]
  rw [sub_nonpos,Real.one_le_exp_iff,neg_nonneg]
  exact mul_nonpos_of_nonneg_of_nonpos he.le (by exact_mod_cast h)

def value (e k : ℝ) (g : Plane → ℂ) (x : Plane) : ℂ :=
  (1/4 : ℂ) * ((Real.exp (-(k*e)) : ℂ) *
    ((weight e x.1 1 : ℂ) * g (x.1+e,x.2) + g (x.1,x.2+e)) +
    (Real.exp (k*e) : ℂ) * ((weight e x.1 0 : ℂ) * g (x.1-e,x.2) + g (x.1,x.2-e)))

theorem value_embedding (he : 0 < e) (k : ℝ) (F : Site → ℂ) (x : Plane) :
    value e k (cellEmbedding e F) x = cellEmbedding e (latticeStep e k F) x := by
  have h1 (a : ℝ) : ⌊(a+e)/e⌋ = ⌊a/e⌋+1 := by rw [add_div,div_self he.ne',Int.floor_add_one]
  have h2 (a : ℝ) : ⌊(a-e)/e⌋ = ⌊a/e⌋-1 := by rw [sub_div,div_self he.ne',Int.floor_sub_one]
  have h3 : row e (x.1+e) = row e x.1+1 := by unfold row; rw [h1]; ring
  have h4 : row e (x.1-e) = row e x.1-1 := by unfold row; rw [h2]; ring
  simp only [value,embed_def,h1,h2,h3,h4]
  by_cases hr : 0 ≤ row e x.1
  · let n := (row e x.1).toNat
    have hn : row e x.1 = n := (Int.toNat_of_nonneg hr).symm
    have hp : row e x.1 + 1 = ((n+1 : ℕ) : ℤ) := by omega
    rw [weight_row hp,weight_row (show row e x.1 + 0 = n by omega),if_pos hr,
      if_pos (show 0 ≤ row e x.1 + 1 by omega),if_pos hr,if_pos hr,lattice_formula he]
    rw [show (row e x.1 + 1).toNat = n+1 by omega,show (row e x.1 - 1).toNat = n-1 by omega]
    split
    · unfold n; ring
    · have hz : n = 0 := by omega
      change _ = (e : ℂ)⁻¹ * ((1/4 : ℂ) * _)
      simp only [show (row e x.1).toNat = 0 from hz,hz,pow_zero,sub_self,Real.sqrt_zero,
        Complex.ofReal_zero,zero_mul]
      ring
  · rw [weight_zero he (show row e x.1 + 1 ≤ 0 by omega),weight_zero he
      (show row e x.1 + 0 ≤ 0 by omega)]
    simp [hr]

theorem branch_ae {f : H} {g : Plane → ℂ} (h : f =ᵐ[volume] g) (e s : ℝ) (j : ℤ) :
    branch e s j f =ᵐ[volume] fun x => (weight e x.1 j : ℂ) * g (x.1+s,x.2) +
      g (x.1,x.2+s) := by
  have ht (v : Plane) : translate v f =ᵐ[volume] fun x => g (x+v) :=
    (translate_ae v f).trans ((measurePreserving_add_right volume v).quasiMeasurePreserving.ae h)
  rw [branch_apply]
  filter_upwards [Lp.coeFn_add (mulWeight e j (translate (s • plane.e) f))
    (translate (s • plane.d) f),mulWeight_ae e j (translate (s • plane.e) f),
    ht (s • plane.e),ht (s • plane.d)] with x hx hy he hd
  rw [hx,Pi.add_apply,hy,weighted,he,hd]
  cases x
  simp [plane,Prod.mk_add_mk]

theorem step_ae {f : H} {g : Plane → ℂ} (h : f =ᵐ[volume] g) (e k : ℝ) :
    step e k f =ᵐ[volume] value e k g := by
  rw [step_apply]
  refine (Lp.coeFn_smul ..).trans ?_
  let u := Real.exp (-(k*e)) • branch e e 1 f
  let v := Real.exp (k*e) • branch e (-e) 0 f
  filter_upwards [Lp.coeFn_add u v,Lp.coeFn_smul (Real.exp (-(k*e))) (branch e e 1 f),
    Lp.coeFn_smul (Real.exp (k*e)) (branch e (-e) 0 f),branch_ae h e e 1,
    branch_ae h e (-e) 0] with x h₁ h₂ h₃ h₄ h₅
  unfold u v at h₁
  simp only [Pi.smul_apply,h₁,Pi.add_apply,h₂,h₃,h₄,h₅,Complex.real_smul,value,sub_eq_add_neg]
  push_cast
  rfl

theorem step_embed (he : 0 < e) (k : ℝ) {f : H} {F : Site → ℂ}
    (h : f =ᵐ[volume] cellEmbedding e F) :
    step e k f =ᵐ[volume] cellEmbedding e (latticeStep e k F) :=
  (step_ae h e k).trans (ae_of_all _ (value_embedding he k F))

end KPZJT.Mesh
