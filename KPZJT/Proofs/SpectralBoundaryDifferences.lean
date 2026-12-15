module

public import KPZJT.Proofs.SpectralBoundaryZeroOrder
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Finsupp.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

public section

open Set Filter MeasureTheory Finset
open scoped Topology BigOperators ENNReal

namespace KPZJT

private abbrev Site := ℕ × ℤ

private def phiShift (a : Site) : Site := (a.1+1, a.2)

private theorem phiShift_inj : Function.Injective phiShift := by
  intro a b h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  exact Prod.ext (Nat.succ_inj.mp h₁) h₂

private noncomputable def phiDiffFin (eps : ℝ) (F : Site →₀ ℂ) : Site →₀ ℂ :=
  (eps : ℂ)⁻¹ • (Finsupp.comapDomain phiShift F phiShift_inj.injOn - F)

@[simp] private theorem phiDiffFin_apply (eps : ℝ) (F : Site →₀ ℂ) (a : Site) :
    phiDiffFin eps F a = latticePhiDifference eps F a := by
  simp [phiDiffFin, Finsupp.comapDomain_apply, latticePhiDifference, phiShift, div_eq_inv_mul]

private noncomputable def mulFin (g : Site → ℂ) (F : Site →₀ ℂ) : Site →₀ ℂ :=
  Finsupp.onFinset F.support (fun a => g a * F a) (fun a ha => Finsupp.mem_support_iff.mpr
    (fun h => ha (by simp [h])))

@[simp] private theorem mulFin_apply (g : Site → ℂ) (F : Site →₀ ℂ) (a : Site) :
    mulFin g F a = g a * F a := Finsupp.onFinset_apply

private noncomputable def phiDiffLin (eps : ℝ) : Module.End ℂ (Site → ℂ) where
  toFun := latticePhiDifference eps
  map_add' f g := by
    ext a
    simp only [latticePhiDifference, Pi.add_apply]
    ring
  map_smul' _ _ := by
    ext a
    simp only [latticePhiDifference, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private theorem phiDiff_iter_add (eps : ℝ) (k : ℕ) (F G : Site → ℂ) :
    (latticePhiDifference eps)^[k] (F+G) =
      (latticePhiDifference eps)^[k] F + (latticePhiDifference eps)^[k] G := by
  have h := map_add ((phiDiffLin eps)^k) F G
  simpa only [pow_apply_eq_iterate, phiDiffLin, LinearMap.coe_mk, AddHom.coe_mk] using h

private theorem phiDiff_prod (eps : ℝ) (g F : Site → ℂ) :
    latticePhiDifference eps (g * F) =
      (g ∘ phiShift) * latticePhiDifference eps F + latticePhiDifference eps g * F := by
  ext a
  simp only [latticePhiDifference, Pi.mul_apply, Pi.add_apply, phiShift, Function.comp_apply]
  ring

private theorem coe_phiDiffFin_iter (eps : ℝ) (k : ℕ) (F : Site →₀ ℂ) :
    ((phiDiffFin eps)^[k] F : Site →₀ ℂ) =
      (latticePhiDifference eps)^[k] (F : Site → ℂ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    funext a
    rw [phiDiffFin_apply, ih]

private theorem phiDiff_iter_shift (eps : ℝ) (k : ℕ) (g : Site → ℂ) :
    (latticePhiDifference eps)^[k] (g ∘ phiShift) =
      ((latticePhiDifference eps)^[k] g) ∘ phiShift := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    rfl

private def alternatingSign (a : Site) : ℂ := (-1 : ℂ)^a.1

private theorem norm_alternatingSign (a : Site) : ‖alternatingSign a‖ = 1 := by
  simp [alternatingSign]

private noncomputable def alternatingPair (eps : ℝ) (F : Site →₀ ℂ) : ℂ :=
  (eps : ℂ) * ∑' a, alternatingSign a * F a

private theorem summable_finsupp_mul (G : Site → ℂ) (F : Site →₀ ℂ) :
    Summable (fun a => G a * F a) := by
  apply summable_of_ne_finset_zero (s := F.support)
  intro a ha
  simp [Finsupp.notMem_support_iff.mp ha]

private theorem alternatingPair_add (eps : ℝ) (F G : Site →₀ ℂ) :
    alternatingPair eps (F+G) = alternatingPair eps F + alternatingPair eps G := by
  simp only [alternatingPair, Finsupp.add_apply, mul_add,
    (summable_finsupp_mul alternatingSign F).tsum_add (summable_finsupp_mul alternatingSign G)]

private theorem alternatingPair_mul_bound (L eps rho C D B : ℝ)
    (hpair : ∀ {eps rho C D : ℝ}, 0 < eps → eps ≤ 1 → 0 ≤ C → 0 ≤ D → D+1 ≤ rho →
      ∀ (G : Site → ℂ) (F : Site →₀ ℂ),
        (∀ a, ‖G a‖ ≤ C*Real.exp (D * |(softEdgePoint eps a).1|)) →
        ‖(eps : ℂ) * ∑ a ∈ F.support, G a * F a‖ ≤
          C*Real.exp D*L *
            (eLpNorm (fun z => exponentialSpatialWeight rho z * cellEmbedding eps F z) 2 volume).toReal)
    (he : 0 < eps) (he₁ : eps ≤ 1) (hC : 0 ≤ C) (hD : 0 ≤ D) (hL : 0 ≤ L) (hρ : D+1 ≤ rho)
    (M : ℕ) (g : Site → ℂ) (F : Site →₀ ℂ)
    (hG : ∀ j ≤ M, ∀ a, ‖((latticePhiDifference eps)^[j] g) a‖ ≤
        C*Real.exp (D * |(softEdgePoint eps a).1|))
    (hF : ∀ j ≤ M, (eLpNorm (fun z => exponentialSpatialWeight rho z *
        cellEmbedding eps ((latticePhiDifference eps)^[j] (F : Site → ℂ)) z) 2 volume).toReal ≤ B) :
    ‖alternatingPair eps ((phiDiffFin eps)^[M] (mulFin g F))‖ ≤
      (2*Real.exp D)^M * C * Real.exp D * L * B := by
  induction M generalizing g F C with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
    have hE : alternatingPair eps (mulFin g F) =
        (eps : ℂ) * ∑ a ∈ F.support, (alternatingSign a * g a) * F a := by
      unfold alternatingPair
      rw [tsum_eq_sum (s := F.support)]
      · simp only [mulFin_apply, mul_assoc]
      · intro a ha
        simp [Finsupp.notMem_support_iff.mp ha]
    rw [hE]
    have hp := hpair he he₁ hC hD hρ (fun a => alternatingSign a * g a) F (fun a => by
      rw [norm_mul, norm_alternatingSign, one_mul]
      exact hG 0 le_rfl a)
    exact hp.trans (mul_le_mul_of_nonneg_left (hF 0 le_rfl) (by positivity))
  | succ k ih =>
    let g₁ := g ∘ phiShift
    let g₂ := latticePhiDifference eps g
    let F₁ := phiDiffFin eps F
    have hProd : phiDiffFin eps (mulFin g F) = mulFin g₁ F₁ + mulFin g₂ F := by
      ext a
      rw [phiDiffFin_apply]
      change latticePhiDifference eps (g * (F : Site → ℂ)) a = _
      rw [phiDiff_prod]
      simp [g₁, g₂, F₁]
    have hSum : (phiDiffFin eps)^[k] (mulFin g₁ F₁ + mulFin g₂ F) =
        (phiDiffFin eps)^[k] (mulFin g₁ F₁) + (phiDiffFin eps)^[k] (mulFin g₂ F) := by
      apply DFunLike.coe_injective
      simp only [coe_phiDiffFin_iter, Finsupp.coe_add, phiDiff_iter_add]
    have hG₁ (j : ℕ) (hj : j ≤ k) (a : Site) :
        ‖((latticePhiDifference eps)^[j] g₁) a‖ ≤
          (C*Real.exp D)*Real.exp (D * |(softEdgePoint eps a).1|) := by
      simp only [g₁, phiDiff_iter_shift, Function.comp_apply]
      refine (hG j (hj.trans (Nat.le_succ _)) _).trans ?_
      have hShift : (softEdgePoint eps (phiShift a)).1 = (softEdgePoint eps a).1 + eps := by
        simp [softEdgePoint, phiShift, Nat.cast_add]
        ring
      rw [hShift, mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC
      have hh : |(softEdgePoint eps a).1+eps| ≤ 1+|(softEdgePoint eps a).1| := by
        linarith [abs_add_le ((softEdgePoint eps a).1) eps, abs_of_pos he]
      linarith only [mul_le_mul_of_nonneg_left hh hD]
    have hG₂ (j : ℕ) (hj : j ≤ k) (a : Site) :
        ‖((latticePhiDifference eps)^[j] g₂) a‖ ≤
          (C*Real.exp D)*Real.exp (D * |(softEdgePoint eps a).1|) := by
      dsimp only [g₂]
      rw [← Function.iterate_succ_apply]
      exact (hG (j+1) (Nat.succ_le_succ hj) a).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC (Real.one_le_exp hD))
          (Real.exp_pos _).le)
    have hF₁ (j : ℕ) (hj : j ≤ k) :
        (eLpNorm (fun z => exponentialSpatialWeight rho z *
          cellEmbedding eps ((latticePhiDifference eps)^[j] (F₁ : Site → ℂ)) z) 2 volume).toReal ≤ B := by
      have heq : (F₁ : Site → ℂ) = latticePhiDifference eps F := by
        funext a
        exact phiDiffFin_apply eps F a
      rw [heq, ← Function.iterate_succ_apply]
      exact hF (j+1) (Nat.succ_le_succ hj)
    have h₁ := ih (C*Real.exp D) (by positivity) g₁ F₁ hG₁ hF₁
    have h₂ := ih (C*Real.exp D) (by positivity) g₂ F hG₂
      (fun j hj => hF j (hj.trans (Nat.le_succ _)))
    rw [Function.iterate_succ_apply, hProd, hSum, alternatingPair_add]
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by rw [pow_succ]; ring))

private theorem alternatingPair_diff (eps : ℝ) (he : 0 < eps) (F : Site →₀ ℂ)
    (h0 : ∀ j : ℤ, F (0, j) = 0) :
    (eps : ℂ)*alternatingPair eps (phiDiffFin eps F) = (-2 : ℂ)*alternatingPair eps F := by
  let g := fun a => alternatingSign a * F a
  let h := fun a => alternatingSign a * F (phiShift a)
  have hs : Summable g := summable_finsupp_mul alternatingSign F
  have ht : Summable h := summable_finsupp_mul alternatingSign
    (Finsupp.comapDomain phiShift F phiShift_inj.injOn)
  have heq : ∑' a : Site, h a = -(∑' a : Site, g a) := by
    rw [ht.tsum_prod, hs.tsum_prod]
    have hs0 : (∑' χ : ℤ, g (0, χ)) = 0 := by simp [g, h0]
    rw [hs.prod.tsum_eq_zero_add, hs0, zero_add, ← tsum_neg]
    apply tsum_congr
    intro n
    rw [← tsum_neg]
    apply tsum_congr
    intro χ
    simp [h, g, alternatingSign, phiShift, pow_succ]
  have he' : (eps : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
  have hd (a : Site) : alternatingSign a * phiDiffFin eps F a = (h a-g a)/(eps : ℂ) := by
    rw [phiDiffFin_apply]
    unfold latticePhiDifference
    dsimp [h, g, phiShift]
    ring
  simp only [alternatingPair, hd, div_eq_mul_inv, tsum_mul_right, ht.tsum_sub hs, heq]
  field_simp
  ring

private theorem alternatingPair_iter_diff (eps : ℝ) (he : 0 < eps)
    (M : ℕ) (F : Site →₀ ℂ) (h0 : ∀ n < M, ∀ j : ℤ, F (n, j) = 0) :
    (eps : ℂ)^M * alternatingPair eps ((phiDiffFin eps)^[M] F) =
      (-2 : ℂ)^M * alternatingPair eps F := by
  induction M generalizing F with
  | zero => simp
  | succ k ih =>
    have hzero : ∀ n < k, ∀ j : ℤ, phiDiffFin eps F (n,j) = 0 := by
      intro n hn j
      rw [phiDiffFin_apply, latticePhiDifference, h0 n (hn.trans (Nat.lt_succ_self _)),
        h0 (n+1) (Nat.succ_lt_succ hn), sub_self, zero_div]
    rw [Function.iterate_succ_apply, pow_succ, pow_succ]
    calc
      _ = (eps : ℂ) * ((eps : ℂ)^k * alternatingPair eps ((phiDiffFin eps)^[k] (phiDiffFin eps F))) := by ring
      _ = (-2 : ℂ)^k * ((eps : ℂ)*alternatingPair eps (phiDiffFin eps F)) := by
        rw [ih _ hzero]
        ring
      _ = _ := by
        rw [alternatingPair_diff eps he F (h0 0 (Nat.succ_pos _))]
        ring

noncomputable def cutEdge (eps x y : ℝ) (n : ℕ) : ℂ :=
  if -(Real.log eps⁻¹)/2 ≤ (softEdgePoint eps (n, 0)).1 then boundaryEdge eps x y n else 0

private theorem softEdgePoint_first_add (eps : ℝ) (n j : ℕ) :
    (softEdgePoint eps (n+j, 0)).1 = (softEdgePoint eps (n, 0)).1 + eps*(j : ℝ) := by
  simp [softEdgePoint, Nat.cast_add]
  ring

private theorem phiDiff_iter_eq_fwdDiff (eps : ℝ) (k : ℕ) (g : ℕ → ℂ) (a : Site) :
    ((latticePhiDifference eps)^[k] (fun s : Site => g s.1)) a =
      ((eps : ℂ)⁻¹)^k * ((fwdDiff 1)^[k] g) a.1 := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply', latticePhiDifference, fwdDiff, ih, pow_succ]
    ring

private theorem norm_fwdDiff_iter_le_of_sup (k n : ℕ) (g : ℕ → ℂ) (B : ℝ)
    (h : ∀ j ≤ k, ‖g (n+j)‖ ≤ B) :
    ‖((fwdDiff 1)^[k] g) n‖ ≤ 2^k*B := by
  induction k generalizing n with
  | zero => simpa using h 0 le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', fwdDiff]
    refine (norm_sub_le _ _).trans ?_
    have h₁ := ih (n+1) (fun j hj => by
      rw [show n+1+j = n+(j+1) by omega]
      exact h (j+1) (Nat.succ_le_succ hj))
    have h₂ := ih n (fun j hj => h j (hj.trans (Nat.le_succ _)))
    exact (add_le_add h₁ h₂).trans_eq (by rw [pow_succ]; ring)

theorem cutEdge_norm_diffs (x y : ℝ) (M : ℕ) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ∀ j ≤ M, ∀ a : ℕ × ℤ,
        ‖((latticePhiDifference eps)^[j] (fun s : ℕ × ℤ => cutEdge eps x y s.1)) a‖ ≤
          C*Real.exp (D * |(softEdgePoint eps a).1|) := by
  let C := (2^M + (M.factorial : ℝ)) * (3*Real.exp (|x| * ((M : ℝ)+1)))
  let D := |x| + 2*(M : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨C, D, hC, hD, ?_⟩
  filter_upwards [eventually_boundaryEdge_window] with eps he k hk a
  obtain ⟨he₀, he₁, he⟩ := he
  let n := a.1
  let t := (softEdgePoint eps (n, 0)).1
  have ht : t = (softEdgePoint eps a).1 := rfl
  have hek : 0 < eps^k := pow_pos he₀ _
  have hcoef : ‖((eps : ℂ)⁻¹)^k‖ = (eps^k)⁻¹ := by
    rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg he₀.le, inv_pow]
  rw [phiDiff_iter_eq_fwdDiff, norm_mul, hcoef, ← ht]
  by_cases hWin : -(Real.log eps⁻¹)/2 ≤ t
  · have h0 (j : ℕ) :
        cutEdge eps x y (n+j) = boundaryEdge eps x y (n+j) := by
      rw [cutEdge, softEdgePoint_first_add]
      exact ite_eq_left (hWin.trans (le_add_of_nonneg_right (by positivity)))
    have heq : ((fwdDiff 1)^[k] (cutEdge eps x y)) n =
        ((fwdDiff 1)^[k] (boundaryEdge eps x y)) n := by
      rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
      congr 1
      funext j
      simp only [nsmul_eq_mul, mul_one, h0]
    change (eps^k)⁻¹ * ‖((fwdDiff 1)^[k] (cutEdge eps x y)) n‖ ≤ _
    rw [heq]
    have hh := norm_boundaryEdge_fwdDiff_le he₀ he₁ x y n k (he t hWin)
    refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
    rw [← mul_assoc, inv_mul_cancel₀ hek.ne', one_mul]
    have harg : |x| * (|t|+k+1) ≤ D * |t| + |x| * (M+1) := by
      have h : (k : ℝ) ≤ M := Nat.cast_le.mpr hk
      dsimp [D]
      nlinarith [mul_nonneg (Nat.cast_nonneg M : (0 : ℝ) ≤ M) (abs_nonneg t),
        mul_le_mul_of_nonneg_left h (abs_nonneg x)]
    have hExp := Real.exp_le_exp.mpr harg
    rw [Real.exp_add] at hExp
    have hf : (k.factorial : ℝ) ≤ (M.factorial : ℝ) := Nat.cast_le.mpr (Nat.factorial_le hk)
    have hPow : 0 ≤ (2 : ℝ)^M := by positivity
    refine (mul_le_mul hf (mul_le_mul_of_nonneg_left hExp (by norm_num)) (by positivity)
      (Nat.cast_nonneg _)).trans ?_
    dsimp [C]
    nlinarith [mul_nonneg hPow (show 0 ≤ 3*Real.exp (D * |t|) * Real.exp (|x| * (M+1)) by positivity)]
  · have ht' : t ≤ -(Real.log eps⁻¹)/2 := (not_le.mp hWin).le
    have hB (j : ℕ) (hj : j ≤ k) :
        ‖cutEdge eps x y (n+j)‖ ≤ 3*Real.exp (|x| * (|t|+M+1)) := by
      by_cases hj' : -(Real.log eps⁻¹)/2 ≤ (softEdgePoint eps (n+j, 0)).1
      · rw [cutEdge, ite_eq_left hj']
        have hh := norm_boundaryEdge_fwdDiff_le he₀ he₁ x y (n+j) 0 (he _ hj')
        simp only [Function.iterate_zero, id_eq, pow_zero, Nat.factorial_zero, Nat.cast_zero,
          Nat.cast_one, add_zero, one_mul, softEdgePoint_first_add] at hh
        refine hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg x)
        have hj'' : (j : ℝ) ≤ M := Nat.cast_le.mpr (hj.trans hk)
        have hja : |eps*(j : ℝ)| ≤ M := by
          rw [abs_of_nonneg (by positivity)]
          exact (mul_le_of_le_one_left (Nat.cast_nonneg _) he₁).trans hj''
        linarith [abs_add_le t (eps*(j : ℝ))]
      · simp only [cutEdge, ite_eq_right hj', norm_zero]
        positivity
    have hh := norm_fwdDiff_iter_le_of_sup k n (cutEdge eps x y) _ hB
    refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
    have hmesh : (eps^k)⁻¹ ≤ Real.exp ((2*(k : ℝ)) * |t|) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg he₀.le]
      exact exponent_inv_mesh_le he₀ (Nat.cast_nonneg _) ht'
    have hExp : Real.exp ((2*(k : ℝ)) * |t|) *
        Real.exp (|x| * (|t|+M+1)) ≤ Real.exp (|x| * (M+1)) * Real.exp (D * |t|) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h : (k : ℝ) ≤ M := Nat.cast_le.mpr hk
      dsimp [D]
      nlinarith [mul_le_mul_of_nonneg_right h (abs_nonneg t)]
    have hi : (2 : ℝ)^k ≤ 2^M := pow_le_pow_right₀ (by norm_num) hk
    have heq : Real.exp ((2*(k : ℝ)) * |t|) * (2^k * (3*Real.exp (|x| * (|t|+M+1)))) =
        (2^k*3) * (Real.exp ((2*(k : ℝ)) * |t|) * Real.exp (|x| * (|t|+M+1))) := by ring
    apply (mul_le_mul_of_nonneg_right hmesh (by positivity)).trans
    rw [heq]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hi (by norm_num)) hExp (by positivity)
      (by positivity)).trans ?_
    dsimp [C]
    nlinarith [mul_nonneg (Nat.cast_nonneg M.factorial : (0 : ℝ) ≤ M.factorial)
      (show 0 ≤ 3*Real.exp (|x| * ((M : ℝ)+1))*Real.exp (D * |t|) by positivity)]

theorem eventually_cutEdge_zero (x y : ℝ) (M : ℕ) :
    ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ n < M, cutEdge eps x y n = 0 := by
  have H := Real.tendsto_log_nhdsGT_zero.eventually_lt_atBot (-(M : ℝ)-1)
  filter_upwards [eventually_boundaryEdge_window, H] with eps he hlog n hn
  obtain ⟨he₀, he₁, _⟩ := he
  have hf : 2 * eps⁻¹ * Real.log eps⁻¹ < (softEdge eps : ℝ) + 1 := Int.lt_floor_add_one _
  have hm := mul_lt_mul_of_pos_left hf he₀
  have heq : eps * (2 * eps⁻¹ * Real.log eps⁻¹) = 2 * Real.log eps⁻¹ := by field_simp
  rw [heq] at hm
  have hh : eps*((n : ℝ)+1) ≤ M :=
    (mul_le_of_le_one_left (by positivity) he₁).trans (by
      exact_mod_cast Nat.succ_le_of_lt hn)
  rw [cutEdge, ite_eq_right]
  rw [not_le, Real.log_inv] at *
  dsimp only [softEdgePoint]
  nlinarith

noncomputable def mainEdge (eps x y : ℝ) (n : ℕ) : ℂ :=
  if -(Real.log eps⁻¹)/2 ≤ (softEdgePoint eps (n, 0)).1 then boundaryEdge eps x y n
  else boundaryCoefficient eps x y n / boundaryOmega eps x y

theorem mainEdge_eq_boundaryEdge {eps : ℝ} (x y : ℝ) (n : ℕ)
    (h : -(Real.log eps⁻¹)/2 ≤ (softEdgePoint eps (n,0)).1) :
    mainEdge eps x y n = boundaryEdge eps x y n :=
  ite_eq_left h

theorem mainEdge_norm_growth (x y : ℝ) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ∀ a : ℕ × ℤ, ‖mainEdge eps x y a.1‖ ≤ C * Real.exp (D * |(softEdgePoint eps a).1|) := by
  obtain ⟨C₁, K, D₁, hC₁, hK, hD₁, hwall⟩ := normalized_boundaryCoefficient_global_growth x y
  obtain ⟨C₂, D₂, hC₂, hD₂, hcut⟩ := cutEdge_norm_diffs x y 0
  let D := max (D₁+2*K) D₂
  refine ⟨C₁+C₂, D, by positivity, (show 0 ≤ D₁+2*K by positivity).trans (le_max_left _ _), ?_⟩
  filter_upwards [hwall, hcut, eventually_boundaryEdge_window] with eps hwall hcut he a
  let t := (softEdgePoint eps a).1
  have ht : t = (softEdgePoint eps (a.1,0)).1 := rfl
  by_cases h : -(Real.log eps⁻¹)/2 ≤ t
  · have hp := hcut 0 le_rfl a
    rw [Function.iterate_zero, id_eq, cutEdge, ← ht, ite_eq_left h] at hp
    rw [mainEdge, ← ht, ite_eq_left h]
    exact hp.trans (mul_le_mul (le_add_of_nonneg_left hC₁.le)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)))
      (Real.exp_pos _).le (by positivity))
  · rw [mainEdge, ← ht, ite_eq_right h]
    have H := exponent_inv_mesh_le he.1 hK (not_le.mp h).le
    have hz := (hwall a.1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left H hC₁.le) (Real.exp_pos _).le)
    rw [← ht, mul_assoc, ← Real.exp_add, ← add_mul] at hz
    apply hz.trans
    exact mul_le_mul (le_add_of_nonneg_right hC₂)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by
        rw [add_comm (2*K)]
        exact le_max_left (D₁+2*K) D₂) (abs_nonneg _)))
      (Real.exp_pos _).le (by positivity)

theorem boundaryCoefficient_split (eps x y : ℝ) (he : 0 < eps) (n : ℕ) :
    boundaryCoefficient eps x y n / boundaryOmega eps x y =
      mainEdge eps x y n + boundaryZeta eps x y * (-1 : ℂ)^n * cutEdge eps y x n := by
  by_cases ha : -(Real.log eps⁻¹)/2 ≤ (softEdgePoint eps (n,0)).1
  · rw [mainEdge, cutEdge, ite_eq_left ha, ite_eq_left ha, boundaryCoefficient_two_edges he]
    ring
  · rw [mainEdge, cutEdge, ite_eq_right ha, ite_eq_right ha, mul_zero, add_zero]

private theorem homogeneousBoundary_split (eps x y : ℝ) (he : 0 < eps) (F : Site →₀ ℂ) :
    homogeneousBoundary eps x y F =
      (eps : ℂ) * ∑ a ∈ F.support, mainEdge eps x y a.1 * F a +
      boundaryZeta eps x y * alternatingPair eps (mulFin (fun a => cutEdge eps y x a.1) F) := by
  have hSplit (a : Site) := boundaryCoefficient_split eps x y he a.1
  rw [homogeneousBoundary_eq_finsupp_sum, alternatingPair, tsum_eq_sum (s := F.support)]
  · simp_rw [mulFin_apply, hSplit, add_mul]
    rw [Finset.sum_add_distrib, mul_add]
    congr 1
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    dsimp [alternatingSign]
    ring
  · intro a ha
    simp [Finsupp.notMem_support_iff.mp ha]

private theorem eventually_mesh_pow_boundaryZeta_le (x y : ℝ) (M : ℕ)
    (hM : 2 * max (x-y) 0 < (M : ℝ)) :
    ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      eps^M * ‖boundaryZeta eps x y‖ ≤ (3/2) * (2 : ℝ)^(2*(x-y)) := by
  filter_upwards [eventually_boundaryZeta_norm_bounds x y, eventually_boundaryEdge_window]
    with eps hz he
  have hpow : 0 ≤ (M : ℝ) + 2*(y-x) := by
    linarith [le_max_left (x-y) (0 : ℝ)]
  let B := (3/2 : ℝ)*(2 : ℝ)^(2*(x-y))
  refine (mul_le_mul_of_nonneg_left hz.2 (pow_nonneg he.1.le _)).trans ?_
  change eps^M * ((3/2) * ((2 : ℝ)^(2*(x-y)) * eps^(2*(y-x)))) ≤ B
  rw [show eps^M * ((3/2) * ((2 : ℝ)^(2*(x-y)) * eps^(2*(y-x)))) =
    B*(eps^M*eps^(2*(y-x))) by dsimp [B]; ring,
    ← Real.rpow_natCast, ← Real.rpow_add he.1]
  exact mul_le_of_le_one_right (by dsimp [B]; positivity) (Real.rpow_le_one he.1.le he.2.1 hpow)

theorem uniformBoundaryBound_of_order (x y : ℝ) (M : ℕ)
    (hM : 2 * max (x-y) 0 < (M : ℝ)) : UniformBoundaryBound x y M := by
  obtain ⟨C₁, D₁, hC₁, hD₁, hmain⟩ := mainEdge_norm_growth x y
  obtain ⟨C₂, D₂, hC₂, hD₂, hcut⟩ := cutEdge_norm_diffs y x M
  obtain ⟨L, hL, hpair⟩ := norm_latticeBoundaryPair_le
  let rhoStar := max D₁ D₂ + 1
  let A := C₁*Real.exp D₁*L
  let B := (3/2 : ℝ)*(2 : ℝ)^(2*(x-y))
  let R := (2*Real.exp D₂)^M*C₂*Real.exp D₂*L
  refine ⟨rhoStar, fun rho hρ => ⟨A+B*R, by dsimp [A, B, R]; positivity, ?_⟩⟩
  have hρ₁ : D₁+1 ≤ rho := (add_le_add (le_max_left D₁ D₂) le_rfl).trans hρ.le
  have hρ₂ : D₂+1 ≤ rho := (add_le_add (le_max_right D₁ D₂) le_rfl).trans hρ.le
  filter_upwards [eventually_boundaryEdge_window, hmain, hcut, eventually_cutEdge_zero y x M,
    eventually_mesh_pow_boundaryZeta_le x y M hM] with eps he hmain hcut hzero hz F
  let U := fun a : Site => mainEdge eps x y a.1
  let V := fun a : Site => cutEdge eps y x a.1
  let N := discreteBoundaryNorm eps rho M F
  have hF (j : ℕ) (hj : j ≤ M) :
      (eLpNorm (fun z => exponentialSpatialWeight rho z *
        cellEmbedding eps ((latticePhiDifference eps)^[j] (F : Site → ℂ)) z) 2 volume).toReal ≤ N := by
    let S := fun k : ℕ => (eLpNorm (fun z => exponentialSpatialWeight rho z *
      cellEmbedding eps ((latticePhiDifference eps)^[k] (F : Site → ℂ)) z) 2 volume).toReal
    exact Finset.single_le_sum (f := S) (fun _ _ => ENNReal.toReal_nonneg)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hU := (hpair he.1 he.2.1 hC₁ hD₁ hρ₁ U F hmain).trans
    (mul_le_mul_of_nonneg_left (hF 0 (Nat.zero_le _)) (by positivity))
  have hV := alternatingPair_mul_bound L eps rho C₂ D₂ N hpair he.1 he.2.1 hC₂ hD₂ hL hρ₂
    M V F hcut hF
  have hV₀ : ∀ n < M, ∀ j : ℤ, mulFin V F (n,j) = 0 := by
    intro n hn j
    simp [V, hzero n hn]
  have hP := congrArg norm (alternatingPair_iter_diff eps he.1 M (mulFin V F) hV₀)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg he.1.le,
    norm_mul, norm_pow, norm_neg, Complex.norm_two] at hP
  have hAlt : ‖boundaryZeta eps x y * alternatingPair eps (mulFin V F)‖ ≤ B*(R*N) := by
    rw [norm_mul]
    have hpos : (1 : ℝ) ≤ (2 : ℝ)^M := one_le_pow₀ (by norm_num)
    have hZ : ‖alternatingPair eps (mulFin V F)‖ ≤
        eps^M * ‖alternatingPair eps ((phiDiffFin eps)^[M] (mulFin V F))‖ :=
      (le_mul_of_one_le_left (norm_nonneg _) hpos).trans_eq hP.symm
    refine (mul_le_mul_of_nonneg_left hZ (norm_nonneg _)).trans ?_
    rw [← mul_assoc, mul_comm ‖boundaryZeta eps x y‖]
    exact mul_le_mul hz hV (norm_nonneg _) (by dsimp [B]; positivity)
  rw [homogeneousBoundary_split eps x y he.1 F]
  change ‖(eps : ℂ) * ∑ a ∈ F.support, U a * F a +
    boundaryZeta eps x y * alternatingPair eps (mulFin V F)‖ ≤ (A+B*R)*N
  exact (norm_add_le _ _).trans ((add_le_add hU hAlt).trans_eq (by ring))

/-- The pointwise product estimate for the normalized forward difference. -/
theorem norm_phiDiff_iter_product_le {eps C B D E : ℝ} (he : 0 < eps) (he₁ : eps ≤ 1)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (M : ℕ) (g F : (ℕ × ℤ) → ℂ)
    (hG : ∀ j ≤ M, ∀ a, ‖((latticePhiDifference eps)^[j] g) a‖ ≤
        C*Real.exp (D * |(softEdgePoint eps a).1|))
    (hF : ∀ j ≤ M, ∀ a, ‖((latticePhiDifference eps)^[j] F) a‖ ≤
        B*Real.exp (-E*(|(softEdgePoint eps a).1|+|(softEdgePoint eps a).2|))) :
    ∀ a, ‖((latticePhiDifference eps)^[M] (g*F)) a‖ ≤
      (2*Real.exp D)^M*C*B *
        (Real.exp (D * |(softEdgePoint eps a).1|) *
          Real.exp (-E*(|(softEdgePoint eps a).1|+|(softEdgePoint eps a).2|))) := by
  induction M generalizing g F C with
  | zero =>
    intro a
    simp only [Function.iterate_zero, id_eq, Pi.mul_apply, norm_mul, pow_zero, one_mul]
    exact (mul_le_mul (hG 0 le_rfl a) (hF 0 le_rfl a) (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  | succ k ih =>
    intro a
    let g₁ := g ∘ phiShift
    let g₂ := latticePhiDifference eps g
    have hG₁ (j : ℕ) (hj : j ≤ k) (a : Site) :
        ‖((latticePhiDifference eps)^[j] g₁) a‖ ≤
        (C*Real.exp D)*Real.exp (D * |(softEdgePoint eps a).1|) := by
      simp only [g₁, phiDiff_iter_shift, Function.comp_apply]
      refine (hG j (hj.trans (Nat.le_succ _)) _).trans ?_
      have hs : (softEdgePoint eps (phiShift a)).1 = (softEdgePoint eps a).1 + eps := by
        dsimp [phiShift, softEdgePoint]
        push_cast
        ring
      rw [hs, mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC
      have hh : |(softEdgePoint eps a).1+eps| ≤ 1+|(softEdgePoint eps a).1| := by
        linarith [abs_add_le ((softEdgePoint eps a).1) eps, abs_of_pos he]
      linarith only [mul_le_mul_of_nonneg_left hh hD]
    have hG₂ (j : ℕ) (hj : j ≤ k) (a : Site) :
        ‖((latticePhiDifference eps)^[j] g₂) a‖ ≤
        (C*Real.exp D)*Real.exp (D * |(softEdgePoint eps a).1|) := by
      dsimp only [g₂]
      rw [← Function.iterate_succ_apply]
      exact (hG (j+1) (Nat.succ_le_succ hj) a).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC (Real.one_le_exp hD))
          (Real.exp_pos _).le)
    have hh₁ := ih (C := C*Real.exp D) (by positivity) g₁ (latticePhiDifference eps F) hG₁
      (fun j hj a => by rw [← Function.iterate_succ_apply]; exact hF (j+1) (Nat.succ_le_succ hj) a) a
    have hh₂ := ih (C := C*Real.exp D) (by positivity) g₂ F hG₂
      (fun j hj a => hF j (hj.trans (Nat.le_succ _)) a) a
    rw [Function.iterate_succ_apply, phiDiff_prod, phiDiff_iter_add, Pi.add_apply]
    exact (norm_add_le _ _).trans ((add_le_add hh₁ hh₂).trans_eq (by rw [pow_succ]; ring))

/-- Iterated alternating cancellation for absolutely summable lattice sequences. -/
theorem alternatingTsum_iter_diff (eps : ℝ) (he : 0 < eps) (M : ℕ)
    (F : (ℕ × ℤ) → ℂ) (h0 : ∀ n < M, ∀ j : ℤ, F (n,j) = 0)
    (hs : ∀ j ≤ M, Summable (fun a : ℕ × ℤ =>
      (-1 : ℂ)^a.1 * ((latticePhiDifference eps)^[j] F) a)) :
    (eps : ℂ)^M * (∑' a : ℕ × ℤ, (-1 : ℂ)^a.1 * ((latticePhiDifference eps)^[M] F) a) =
      (-2 : ℂ)^M * (∑' a : ℕ × ℤ, (-1 : ℂ)^a.1 * F a) := by
  induction M generalizing F with
  | zero => simp
  | succ k ih =>
    let g := fun a : Site => (-1 : ℂ)^a.1 * F a
    let h := fun a : Site => (-1 : ℂ)^a.1 * F (phiShift a)
    have hg : Summable g := hs 0 (Nat.zero_le _)
    have heq (a : Site) : h a = -g (phiShift a) := by simp [h, g, phiShift, pow_succ]
    have hh : Summable h := ((hg.comp_injective phiShift_inj).neg).congr (fun a => (heq a).symm)
    have hts : ∑' a : Site, h a = -(∑' a : Site, g a) := by
      rw [hh.tsum_prod, hg.tsum_prod]
      have hz : ∑' χ : ℤ, g (0,χ) = 0 := by simp [g, h0 0 (Nat.succ_pos _)]
      rw [hg.prod.tsum_eq_zero_add, hz, zero_add, ← tsum_neg]
      apply tsum_congr
      intro n
      rw [← tsum_neg]
      exact tsum_congr fun χ => heq (n,χ)
    have hDiff :
        (eps : ℂ) * (∑' a : Site, (-1 : ℂ)^a.1 * latticePhiDifference eps F a) =
          (-2 : ℂ) * (∑' a : Site, g a) := by
      have H (a : Site) :
          (-1 : ℂ)^a.1 * latticePhiDifference eps F a = (h a-g a)/(eps : ℂ) := by
        dsimp [latticePhiDifference, h, g, phiShift]
        ring
      simp_rw [H, div_eq_mul_inv, tsum_mul_right, hh.tsum_sub hg, hts]
      field_simp [Complex.ofReal_ne_zero.mpr he.ne']
      ring
    have hD : ∀ n < k, ∀ j : ℤ, latticePhiDifference eps F (n,j) = 0 := by
      intro n hn j
      rw [latticePhiDifference]
      simp [h0 n (hn.trans (Nat.lt_succ_self _)), h0 (n+1) (Nat.succ_lt_succ hn)]
    have hs' (j : ℕ) (hj : j ≤ k) : Summable (fun a : Site =>
        (-1 : ℂ)^a.1 * ((latticePhiDifference eps)^[j] (latticePhiDifference eps F)) a) := by
      rw [← Function.iterate_succ_apply]
      exact hs (j+1) (Nat.succ_le_succ hj)
    have H := ih (latticePhiDifference eps F) hD hs'
    rw [Function.iterate_succ_apply, pow_succ, pow_succ]
    calc
      _ = (eps : ℂ)*((eps : ℂ)^k * ∑' a : Site,
          (-1 : ℂ)^a.1 * ((latticePhiDifference eps)^[k] (latticePhiDifference eps F)) a) := by ring
      _ = (-2 : ℂ)^k*((eps : ℂ) * ∑' a : Site, (-1 : ℂ)^a.1 * latticePhiDifference eps F a) := by
        rw [H]
        ring
      _ = _ := by rw [hDiff]; dsimp [g]; ring

end KPZJT
