module

public import KPZJT.Proofs.SpectralBoundaryResidues
public import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

public section

open Set Filter Finset
open scoped Topology BigOperators

namespace KPZJT

theorem boundary_one_sub_exp_neg_lower {e : ℝ} (he : 0 < e) :
    e / (1 + e) ≤ 1 - Real.exp (-e) := by
  have hpos : 0 < 1 + e := by positivity
  have h := (div_le_div_iff_of_pos_left (show 0 < (1 : ℝ) by norm_num)
    (Real.exp_pos e) hpos).mpr (by linarith [Real.add_one_le_exp e])
  simp only [one_div, ← Real.exp_neg] at h
  have hh : e / (1 + e) + (1 + e)⁻¹ = 1 := by field_simp; ring
  linarith

private theorem boundaryRootFactors_ge_one {q : ℝ} (hq : 0 < q) (d : ℝ) (j : ℕ) :
    1 ≤ ∏ k ∈ range j, (1 + q ^ (d - (k + 1 : ℕ))) := by
  exact one_le_prod₀ fun k _ => le_add_of_nonneg_right (Real.rpow_nonneg hq.le _)

private noncomputable def edgeTerm (q d : ℝ) (j : ℕ) (z : ℂ) : ℂ :=
  (-1 : ℂ)^j * (q : ℂ)^(j*(j+1)/2-j) * z^j /
    ((qFactorial q j : ℂ) * ∏ k ∈ range j, (1 + ((q ^ (d - (k + 1 : ℕ)) : ℝ) : ℂ)))

private theorem edgeTerm_zero (q d : ℝ) (z : ℂ) : edgeTerm q d 0 z = 1 := by
  simp [edgeTerm, qFactorial]

private theorem norm_edgeTerm_le {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (d : ℝ) (j : ℕ) (z : ℂ) :
    ‖edgeTerm q d j z‖ ≤ (‖z‖ / (1-q))^j := by
  have hfac : (1-q)^j ≤ qFactorial q j := by
    rw [qFactorial, ← card_range j, ← prod_const]
    simp only [card_range]
    refine Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.mpr hq₁.le) fun k _ => ?_
    rw [sub_le_sub_iff_left]
    simpa only [pow_one] using
      (pow_le_pow_of_le_one hq.le hq₁.le (Nat.succ_pos k) : q ^ (k+1) ≤ q ^ 1)
  have hprod : (∏ k ∈ range j, (1 + ((q ^ (d - (k+1 : ℕ)) : ℝ) : ℂ))) =
      ((∏ k ∈ range j, (1 + q ^ (d - (k+1 : ℕ))) : ℝ) : ℂ) := by push_cast; rfl
  have hp := boundaryRootFactors_ge_one hq d j
  rw [edgeTerm, hprod, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq.le,
    Complex.norm_real, Real.norm_of_nonneg (qFactorial_pos hq.le hq₁ j).le, Complex.norm_real,
    Real.norm_of_nonneg (zero_le_one.trans hp), div_pow]
  apply div_le_div₀ (by positivity)
  · exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) _) (pow_le_one₀ hq.le hq₁.le)
  · positivity
  · exact hfac.trans (le_mul_of_one_le_right (qFactorial_pos hq.le hq₁ j).le hp)

private noncomputable def edgeSeries (q d : ℝ) (z : ℂ) : ℂ :=
  ∑' j : ℕ, edgeTerm q d j z

private theorem edgeSeries_differentiableOn {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (d : ℝ) :
    DifferentiableOn ℂ (edgeSeries q d) (Metric.ball 0 ((1-q)/4)) := by
  apply Complex.differentiableOn_tsum_of_summable_norm
    (u := fun j : ℕ => (1/4 : ℝ)^j) (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  · intro j
    unfold edgeTerm
    fun_prop
  · exact Metric.isOpen_ball
  · intro j z hz
    apply (norm_edgeTerm_le hq hq₁ d j z).trans
    apply pow_le_pow_left₀ (by positivity)
    apply (div_le_iff₀ (sub_pos.mpr hq₁)).mpr
    have h : ‖z‖ < (1-q)/4 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    linarith

private theorem norm_edgeSeries_le {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (d : ℝ) {z : ℂ} (hz : ‖z‖ / (1-q) ≤ 1/4) : ‖edgeSeries q d z‖ ≤ 4/3 := by
  let a := ‖z‖ / (1-q)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hs := summable_geometric_of_lt_one ha (hz.trans_lt (by norm_num))
  have ht := Summable.of_nonneg_of_le (fun j => norm_nonneg (edgeTerm q d j z))
    (norm_edgeTerm_le hq hq₁ d · z) hs
  apply (norm_tsum_le_tsum_norm ht).trans
  rw [show (4/3 : ℝ) = (1 - 1/4)⁻¹ by norm_num,
    ← tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1/4 : ℝ)) (by norm_num)]
  exact ht.tsum_le_tsum (fun j => (norm_edgeTerm_le hq hq₁ d j z).trans
    (pow_le_pow_left₀ ha hz j))
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

private theorem norm_qPochhammer_sub_one_le {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (z : ℂ) :
    ‖qPochhammer q z - 1‖ ≤ Real.exp (‖z‖ / (1-q)) - 1 := by
  have hm := ((qPochhammer_product_and_zeros hq hq₁ z).1.hasProd.tendsto_prod_nat.sub_const
    (1 : ℂ)).norm
  apply le_of_tendsto' hm
  intro N
  have h := (Finset.range N).norm_prod_one_add_sub_one_le (fun j => -(z * (q : ℂ)^j))
  simp only [← sub_eq_add_neg, norm_neg, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hq.le] at h
  apply h.trans (sub_le_sub_right (Real.exp_le_exp.mpr ?_) _)
  rw [div_eq_mul_inv, ← tsum_geometric_of_lt_one hq.le hq₁, ← tsum_mul_left]
  exact (summable_geometric_of_lt_one hq.le hq₁).mul_left ‖z‖ |>.sum_le_tsum _
    (fun _ _ => by positivity)

private theorem qPochhammer_re_ge_half {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    {z : ℂ} (hz : ‖z‖ / (1-q) ≤ 1/4) : 1/2 ≤ (qPochhammer q z).re := by
  have h := (norm_qPochhammer_sub_one_le hq hq₁ z).trans
    (sub_le_sub_right (Real.exp_le_exp.mpr hz) _)
  have he := Real.exp_bound_div_one_sub_of_interval (x := 1/4) (by norm_num) (by norm_num)
  have hr := Complex.abs_re_le_norm (qPochhammer q z - 1)
  rw [Complex.sub_re, Complex.one_re, abs_le] at hr
  linarith [hr.1]

private noncomputable def edgeFactor (q d : ℝ) (z : ℂ) : ℂ :=
  qPochhammer q z ^ ((-(1/2 : ℝ)) : ℂ) * edgeSeries q d z

private theorem edgeFactor_differentiableOn {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (d : ℝ) :
    DifferentiableOn ℂ (edgeFactor q d) (Metric.ball 0 ((1-q)/4)) := by
  apply DifferentiableOn.mul _ (edgeSeries_differentiableOn hq hq₁ d)
  intro z hz
  have hqz := qPochhammer_analyticOnNhd hq.le hq₁ z (mem_univ z)
  have hnorm : ‖z‖ / (1-q) ≤ 1/4 := by
    rw [div_le_iff₀ (sub_pos.mpr hq₁), mul_comm, ← div_eq_mul_one_div]
    exact (by simpa only [Metric.mem_ball, dist_zero_right] using hz : ‖z‖ < (1-q)/4).le
  have hp : 0 < (qPochhammer q z).re :=
    (by norm_num : (0 : ℝ) < 1/2).trans_le (qPochhammer_re_ge_half hq hq₁ hnorm)
  exact (hqz.cpow analyticAt_const (Complex.mem_slitPlane_iff.mpr (Or.inl hp))).differentiableAt.differentiableWithinAt

private theorem norm_edgeFactor_le {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (d : ℝ) {z : ℂ} (hz : ‖z‖ / (1-q) ≤ 1/4) : ‖edgeFactor q d z‖ ≤ 3 := by
  have hn : 1/2 ≤ ‖qPochhammer q z‖ :=
    (qPochhammer_re_ge_half hq hq₁ hz).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  rw [edgeFactor, norm_mul, ← Complex.ofReal_neg, Complex.norm_cpow_real]
  have hb : ‖qPochhammer q z‖ ^ (-(1/2 : ℝ)) ≤ 2 := by
    rw [Real.rpow_neg (norm_nonneg _), ← Real.sqrt_eq_rpow]
    have hh := Real.sqrt_le_sqrt hn
    have hhalf : (1/2 : ℝ) ≤ Real.sqrt (1/2) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [inv_le_comm₀ (Real.sqrt_pos.mpr ((by norm_num : (0 : ℝ) < 1/2).trans_le hn))
      (by norm_num : 0 < (2 : ℝ))]
    norm_num
    exact hhalf.trans hh
  exact (mul_le_mul hb (norm_edgeSeries_le hq hq₁ d hz) (norm_nonneg _) (by positivity)).trans
    (by norm_num)

private theorem qFactorial_mul_qPochhammer_tail {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (n : ℕ) : (qFactorial q n : ℂ) * qPochhammer q ((q : ℂ)^(n+1)) =
      qPochhammer q q := by
  have ht : Multipliable (fun i : ℕ => 1 - (q : ℂ) * (q : ℂ)^(i+n)) := by
    refine ((qPochhammer_product_and_zeros hq hq₁ ((q : ℂ)^(n+1))).1).congr ?_
    intro k
    rw [← pow_add, ← pow_succ']
    congr 2
    omega
  have h := ht.prod_mul_tprod_nat_mul' (f := fun i : ℕ => 1 - (q : ℂ) * (q : ℂ)^i)
  calc
    _ = (∏ i ∈ range n, (1 - (q : ℂ) * (q : ℂ)^i)) *
        (∏' i : ℕ, (1 - (q : ℂ) * (q : ℂ)^(i+n))) := by
      congr 1
      · unfold qFactorial
        push_cast
        apply prod_congr rfl
        intro i _
        rw [pow_succ']
      · unfold qPochhammer
        apply tprod_congr
        intro i
        rw [← pow_add, ← pow_succ']
        congr 2
        omega
    _ = _ := h

private noncomputable def edgeArgument (eps : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (-((eps * ((softEdge eps : ℝ) + 1) : ℝ) : ℂ) - w)

private theorem edgeArgument_lattice (eps : ℝ) (n : ℕ) :
    edgeArgument eps ((softEdgePoint eps (n, 0)).1 : ℂ) =
      ((Real.exp (-eps) : ℝ) : ℂ)^(n+1) := by
  rw [edgeArgument, ← Complex.ofReal_neg, ← Complex.ofReal_sub, ← Complex.ofReal_exp,
    ← Complex.ofReal_pow, ← Real.exp_nat_mul]
  congr 2
  simp only [softEdgePoint, Nat.cast_add, Nat.cast_one]
  ring

private theorem edgeArgument_norm_le {eps : ℝ} (he : 0 < eps) (w : ℂ) :
    ‖edgeArgument eps w‖ ≤ eps^2 * Real.exp (-w.re) := by
  have hf : 2 * eps⁻¹ * Real.log eps⁻¹ < (softEdge eps : ℝ) + 1 := Int.lt_floor_add_one _
  have hm := mul_lt_mul_of_pos_left hf he
  have heq : eps * (2 * eps⁻¹ * Real.log eps⁻¹) = 2 * Real.log eps⁻¹ := by
    field_simp
  rw [heq, Real.log_inv] at hm
  rw [edgeArgument, Complex.norm_exp, Complex.sub_re, Complex.neg_re, Complex.ofReal_re,
    sub_eq_add_neg, Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [← Real.exp_log he, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  rw [Real.exp_log he]
  push_cast
  linarith

private theorem edgeArgument_ratio_le {eps : ℝ} (he : 0 < eps) (he₁ : eps ≤ 1) (w : ℂ) :
    ‖edgeArgument eps w‖ / (1 - Real.exp (-eps)) ≤ 2 * eps * Real.exp (-w.re) := by
  have hp := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he))
  calc
    _ ≤ eps^2 * Real.exp (-w.re) / (1 - Real.exp (-eps)) :=
      div_le_div_of_nonneg_right (edgeArgument_norm_le he w) hp.le
    _ ≤ eps^2 * Real.exp (-w.re) / (eps / (1+eps)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (boundary_one_sub_exp_neg_lower he)
    _ ≤ _ := by
      have h : eps^2 * Real.exp (-w.re) / (eps / (1+eps)) =
          eps * (1+eps) * Real.exp (-w.re) := by field_simp
      calc
        _ = (eps * Real.exp (-w.re)) * (1+eps) := by rw [h]; ring
        _ ≤ (eps * Real.exp (-w.re)) * 2 := by gcongr; linarith
        _ = _ := by ring

/-- The analytic expression for either residue edge as a function of the Liouville coordinate. -/
noncomputable def boundaryEdgeAnalytic (eps x y : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (-(x : ℂ) * w) * edgeFactor (Real.exp (-eps)) (y-x) (edgeArgument eps w)

private theorem boundaryEdgeAnalytic_eq {eps : ℝ} (he : 0 < eps) (x y : ℝ) (n : ℕ)
    (h : ‖edgeArgument eps ((softEdgePoint eps (n, 0)).1 : ℂ)‖ /
      (1 - Real.exp (-eps)) ≤ 1/4) :
    boundaryEdgeAnalytic eps x y ((softEdgePoint eps (n, 0)).1 : ℂ) = boundaryEdge eps x y n := by
  let q := Real.exp (-eps)
  have hq : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he)
  let w := (softEdgePoint eps (n, 0)).1
  have hw := edgeArgument_lattice eps n
  change edgeArgument eps (w : ℂ) = (q : ℂ)^(n+1) at hw
  change ‖edgeArgument eps (w : ℂ)‖ / (1-q) ≤ 1/4 at h
  rw [hw] at h
  have hp := qPochhammer_re_ge_half hq hq₁ h
  have hsplit := qFactorial_mul_qPochhammer_tail hq hq₁ n
  let A := qPochhammer q ((q : ℂ)^(n+1))
  have him : A.im = 0 := by
    have hm := ((qPochhammer_product_and_zeros hq hq₁ ((q : ℂ)^(n+1))).1.hasProd.tendsto_prod_nat)
    apply tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hm)
    convert tendsto_const_nhds using 1
    ext N
    change (∏ j ∈ range N, (1 - (q : ℂ)^(n+1) * (q : ℂ)^j)).im = 0
    have heq : ((∏ j ∈ range N, (1 - q^(n+1) * q^j) : ℝ) : ℂ) =
        ∏ j ∈ range N, (1 - (q : ℂ)^(n+1) * (q : ℂ)^j) := by push_cast; rfl
    rw [← heq, Complex.ofReal_im]
  have hreal : A = (A.re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using him
  change 1/2 ≤ A.re at hp
  change (qFactorial q n : ℂ) * A = qPochhammer q q at hsplit
  have hqre := congrArg Complex.re hsplit
  rw [hreal, ← Complex.ofReal_mul, Complex.ofReal_re] at hqre
  have helt : 0 < A.re := (by norm_num : (0 : ℝ) < 1/2).trans_le hp
  have hratio : qFactorial q n / (qPochhammer q q).re = (A.re)⁻¹ := by
    rw [← hqre]
    field_simp [(qFactorial_pos hq.le hq₁ n).ne', helt.ne']
  have hsqrt : A ^ ((-(1/2 : ℝ)) : ℂ) =
      (Real.sqrt (qFactorial q n / (qPochhammer q q).re) : ℂ) := by
    rw [hreal, ← Complex.ofReal_neg, ← Complex.ofReal_cpow helt.le, hratio, Real.sqrt_eq_rpow,
      Real.inv_rpow helt.le, Real.rpow_neg helt.le]
  unfold boundaryEdgeAnalytic
  change Complex.exp (-(x : ℂ) * (w : ℂ)) * edgeFactor q (y-x) (edgeArgument eps (w : ℂ)) = _
  rw [hw, edgeFactor, ← mul_assoc, hsqrt, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  unfold boundaryEdge
  dsimp only [q, w]
  congr 1
  apply tsum_congr
  intro j
  unfold edgeTerm
  rw [← pow_mul, mul_assoc, ← pow_add]
  congr 3
  have hj : j ≤ j*(j+1)/2 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    by_cases hzero : j = 0
    · simp [hzero]
    · have htwo : 2 ≤ j+1 := by omega
      exact Nat.mul_le_mul_left j htwo
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm n j]
  omega

private theorem edgeFactor_zero {q d : ℝ} : edgeFactor q d 0 = 1 := by
  have h : edgeSeries q d 0 = 1 := by
    unfold edgeSeries
    rw [tsum_eq_single 0]
    · exact edgeTerm_zero _ _ _
    · intro j hj
      simp [edgeTerm, zero_pow hj]
  simp [edgeFactor, h, qPochhammer]

private theorem norm_edgeFactor_sub_one_le {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (d : ℝ) {z : ℂ} (hz : ‖z‖ / (1-q) ≤ 1/8) :
    ‖edgeFactor q d z - 1‖ ≤ 48 * (‖z‖ / (1-q)) := by
  let R := (1-q)/16
  have hp : 0 < 1-q := sub_pos.mpr hq₁
  have hR : 0 < R := by dsimp [R]; positivity
  have hnorm (v : ℂ) (hv : v ∈ Metric.closedBall 0 ((1-q)/8)) : ‖v‖ ≤ (1-q)/8 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hv
  have hc (v : ℂ) (hv : v ∈ Metric.closedBall 0 ((1-q)/8)) :
      Metric.closedBall v R ⊆ Metric.ball 0 ((1-q)/4) := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    rw [Metric.mem_ball, dist_zero_right]
    have hn := (norm_add_le (u-v) v).trans (add_le_add hu (hnorm v hv))
    rw [sub_add_cancel] at hn
    dsimp [R] at hn
    linarith
  have hd := edgeFactor_differentiableOn hq hq₁ d
  have hdiff (v : ℂ) (hv : v ∈ Metric.closedBall 0 ((1-q)/8)) :
      HasDerivWithinAt (edgeFactor q d) (deriv (edgeFactor q d) v)
        (Metric.closedBall 0 ((1-q)/8)) v := by
    have ht : v ∈ Metric.ball (0 : ℂ) ((1-q)/4) := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith [hnorm v hv]
    exact ((hd.differentiableAt (Metric.isOpen_ball.mem_nhds ht)).hasDerivAt).hasDerivWithinAt
  have hb (v : ℂ) (hv : v ∈ Metric.closedBall 0 ((1-q)/8)) :
      ‖deriv (edgeFactor q d) v‖ ≤ 48 / (1-q) := by
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1 hR
      (hd.diffContOnCl_ball (hc v hv)) (C := 3) (fun u hu => by
        have hu' := hc v hv (Metric.sphere_subset_closedBall hu)
        have hh : ‖u‖ < (1-q)/4 := by
          simpa only [Metric.mem_ball, dist_zero_right] using hu'
        apply norm_edgeFactor_le hq hq₁
        rw [div_le_iff₀ hp]
        linarith)
    norm_num [iteratedDeriv_succ, R, div_div_eq_mul_div] at h ⊢
    exact h
  have hzero : (0 : ℂ) ∈ Metric.closedBall 0 ((1-q)/8) :=
    Metric.mem_closedBall_self (by positivity)
  have hz' : z ∈ Metric.closedBall 0 ((1-q)/8) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h := (div_le_iff₀ hp).mp hz
    linarith
  have hh := (convex_closedBall (0 : ℂ) ((1-q)/8)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hdiff hb hzero hz'
  simpa [edgeFactor_zero, div_mul_eq_mul_div, mul_div_assoc, mul_comm ‖z‖] using hh

private theorem edgeArgument_ratio_closedBall_le {eps : ℝ} (he : 0 < eps) (he₁ : eps ≤ 1)
    {t : ℝ} {w : ℂ} (hw : w ∈ Metric.closedBall (t : ℂ) 1) :
    ‖edgeArgument eps w‖ / (1 - Real.exp (-eps)) ≤ 2 * eps * Real.exp (1-t) := by
  have h := Complex.abs_re_le_norm (w - (t : ℂ))
  rw [Complex.sub_re, Complex.ofReal_re, abs_le] at h
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  have h' : -w.re ≤ 1-t := by linarith [h.1]
  exact (edgeArgument_ratio_le he he₁ w).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h') (by positivity))

/-- On any fixed-radius neighborhood in the moving window, the analytic edge is
bounded by the exponential of its real Liouville coordinate. -/
private theorem boundaryEdgeAnalytic_window {eps : ℝ} (he : 0 < eps) (he₁ : eps ≤ 1)
    (x y t : ℝ) (ht : 2 * eps * Real.exp (1-t) ≤ 1/8) :
    DifferentiableOn ℂ (boundaryEdgeAnalytic eps x y)
      {w | ‖edgeArgument eps w‖ / (1 - Real.exp (-eps)) < 1/4} ∧
    ∀ k : ℕ, ‖iteratedDeriv k (boundaryEdgeAnalytic eps x y) (t : ℂ)‖ ≤
      (k.factorial : ℝ) * (3 * Real.exp (|x| * (|t| + 1))) := by
  let q := Real.exp (-eps)
  have hq : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he)
  have hd : Differentiable ℂ (edgeArgument eps) := by unfold edgeArgument; fun_prop
  have hD : DifferentiableOn ℂ (boundaryEdgeAnalytic eps x y)
      {w | ‖edgeArgument eps w‖ / (1-q) < 1/4} := by
    unfold boundaryEdgeAnalytic
    refine DifferentiableOn.mul (by fun_prop) ?_
    apply (edgeFactor_differentiableOn hq hq₁ (y-x)).comp hd.differentiableOn
    intro w hw
    rw [mem_ofPred_eq, div_lt_iff₀ (sub_pos.mpr hq₁)] at hw
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hr (w : ℂ) (hw : w ∈ Metric.closedBall (t : ℂ) 1) :
      ‖edgeArgument eps w‖ / (1-q) ≤ 1/8 :=
    (edgeArgument_ratio_closedBall_le he he₁ hw).trans ht
  refine ⟨hD, fun k => ?_⟩
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
    (show 0 < (1 : ℝ) by norm_num)
    (hD.diffContOnCl_ball (fun w hw => (hr w hw).trans_lt (by norm_num)))
    (C := 3 * Real.exp (|x| * (|t| + 1))) (fun w hw => by
      have hw' := Metric.sphere_subset_closedBall hw
      have hnorm := Complex.abs_re_le_norm (w - (t : ℂ))
      rw [Complex.sub_re, Complex.ofReal_re] at hnorm
      have hd' : ‖w - (t : ℂ)‖ ≤ 1 := by
        simpa only [Metric.mem_closedBall, dist_eq_norm] using hw'
      have hW : |w.re| ≤ |t|+1 := by
        have hh := abs_add_le (w.re-t) t
        rw [sub_add_cancel] at hh
        linarith [hnorm.trans hd']
      have hh : -x * w.re ≤ |x| * (|t|+1) := by
        calc
          _ ≤ |-x * w.re| := le_abs_self _
          _ = |x| * |w.re| := by rw [abs_mul, abs_neg]
          _ ≤ _ := mul_le_mul_of_nonneg_left hW (abs_nonneg _)
      rw [boundaryEdgeAnalytic, norm_mul, Complex.norm_exp, ← Complex.ofReal_neg,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm (3 : ℝ)]
      exact mul_le_mul (Real.exp_le_exp.mpr hh)
        (norm_edgeFactor_le hq hq₁ _ ((hr w hw').trans (by norm_num))) (norm_nonneg _)
        (Real.exp_pos _).le)
  simpa using h

theorem boundaryEdge_local_approximation {eps : ℝ} (he : 0 < eps) (he₁ : eps ≤ 1)
    (x y : ℝ) (n : ℕ) (ht : 2 * eps * Real.exp (1-(softEdgePoint eps (n, 0)).1) ≤ 1/8) :
    ‖boundaryEdge eps x y n - (Real.exp (-x * (softEdgePoint eps (n, 0)).1) : ℂ)‖ ≤
      96 * eps * Real.exp (-(x+1) * (softEdgePoint eps (n, 0)).1) := by
  let t := (softEdgePoint eps (n, 0)).1
  let q := Real.exp (-eps)
  have hq : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he)
  have hn := edgeArgument_ratio_le he he₁ (t : ℂ)
  rw [Complex.ofReal_re] at hn
  have hb : ‖edgeArgument eps (t : ℂ)‖ / (1-q) ≤ 1/8 :=
    (edgeArgument_ratio_closedBall_le he he₁ (Metric.mem_closedBall_self (by norm_num))).trans ht
  rw [← boundaryEdgeAnalytic_eq he x y n (hb.trans (by norm_num)), boundaryEdgeAnalytic,
    ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← mul_sub_one,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  change Real.exp (-x*t) * ‖edgeFactor q (y-x) (edgeArgument eps (t : ℂ)) - 1‖ ≤ _
  apply (mul_le_mul_of_nonneg_left (norm_edgeFactor_sub_one_le hq hq₁ _ hb) (by positivity)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (by norm_num)) (by positivity)).trans
  change Real.exp (-x*t) * (48 * (2 * eps * Real.exp (-t))) ≤
    96 * eps * Real.exp (-(x+1)*t)
  rw [show -(x+1)*t = -x*t + -t by ring, Real.exp_add]
  ring_nf
  rfl

private theorem hasDerivAt_fwdDiff_iter {e : ℝ} {f g : ℝ → ℂ} (n : ℕ) {t : ℝ}
    (h : ∀ k : ℕ, k ≤ n → HasDerivAt f (g (t+(k : ℝ)*e)) (t+(k : ℝ)*e)) :
    HasDerivAt ((fwdDiff e)^[n] f) (((fwdDiff e)^[n] g) t) t := by
  induction n generalizing t with
  | zero => simpa using h 0 le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fwdDiff]
    have h₁ := ih (t := t) (fun k hk => h k (hk.trans (Nat.le_succ n)))
    have h₂ := ih (t := t+e) (fun k hk => by
      have hk' := h (k+1) (Nat.succ_le_succ hk)
      rw [show t+((k+1 : ℕ) : ℝ)*e = t+e+(k : ℝ)*e by push_cast; ring] at hk'
      exact hk')
    exact (h₂.comp_add_const t e).sub h₁

theorem norm_fwdDiff_iter_le_of_derivative {e a b B : ℝ} (he : 0 ≤ e) (n : ℕ)
    (F : ℕ → ℝ → ℂ)
    (hd : ∀ j < n, ∀ t ∈ Icc a b, HasDerivAt (F j) (F (j+1) t) t)
    (hb : ∀ t ∈ Icc a b, ‖F n t‖ ≤ B) (t : ℝ) (ha : a ≤ t) (ht : t+(n : ℝ)*e ≤ b) :
    ‖((fwdDiff e)^[n] (F 0)) t‖ ≤ e^n * B := by
  induction n generalizing t F with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
    exact hb t ⟨ha, by simpa using ht⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', fwdDiff]
    let g := (fwdDiff e)^[n] (F 1)
    have H (s : ℝ) (hs : s ∈ Icc t (t+e)) : s+(n : ℝ)*e ≤ b := by
      push_cast at ht
      nlinarith [hs.2]
    have hD (s : ℝ) (hs : s ∈ Icc t (t+e)) :
        HasDerivWithinAt ((fwdDiff e)^[n] (F 0)) (g s) (Icc t (t+e)) s := by
      apply (hasDerivAt_fwdDiff_iter n (f := F 0) (g := F 1) ?_).hasDerivWithinAt
      intro k hk
      apply hd 0 (Nat.succ_pos _)
      refine ⟨?_, ?_⟩
      · exact (ha.trans hs.1).trans (le_add_of_nonneg_right (by positivity))
      · exact (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) he) s).trans (H s hs)
    have hbound (s : ℝ) (hs : s ∈ Icc t (t+e)) : ‖g s‖ ≤ e^n * B := by
      refine ih (fun j => F (j+1)) (fun j hj w hw => ?_) (fun w hw => hb w hw)
        s (ha.trans hs.1) (H s hs)
      exact hd (j+1) (Nat.succ_lt_succ hj) w hw
    have hh := (convex_Icc t (t+e)).norm_image_sub_le_of_norm_hasDerivWithin_le hD hbound
      (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
    rw [add_sub_cancel_left, Real.norm_of_nonneg he] at hh
    exact hh.trans_eq (by rw [pow_succ]; ring)

private theorem edgeArgument_ratio_small_on_ray {eps t : ℝ} (he : 0 < eps) (he₁ : eps ≤ 1)
    (ht : 2 * eps * Real.exp (1-t) ≤ 1/8) {u : ℝ} (hu : t ≤ u) :
    ‖edgeArgument eps (u : ℂ)‖ / (1-Real.exp (-eps)) ≤ 1/8 := by
  apply (edgeArgument_ratio_closedBall_le he he₁ (Metric.mem_closedBall_self (by norm_num))).trans
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith : 1-u ≤ 1-t))
    (by positivity)).trans ht

/-- Fixed-order forward differences on the moving window have the expected mesh factor. -/
theorem norm_boundaryEdge_fwdDiff_le {eps : ℝ} (he : 0 < eps) (he₁ : eps ≤ 1)
    (x y : ℝ) (n k : ℕ) (ht : 2 * eps * Real.exp (1-(softEdgePoint eps (n, 0)).1) ≤ 1/8) :
    ‖((fwdDiff 1)^[k] (boundaryEdge eps x y)) n‖ ≤ eps^k *
      ((k.factorial : ℝ) * (3 * Real.exp (|x| * (|(softEdgePoint eps (n, 0)).1| + k + 1)))) := by
  let t := (softEdgePoint eps (n, 0)).1
  let P := boundaryEdgeAnalytic eps x y
  let U : Set ℂ := {w | ‖edgeArgument eps w‖ / (1-Real.exp (-eps)) < 1/4}
  have hU : IsOpen U := by
    apply isOpen_lt (Continuous.div_const _ _) continuous_const
    apply Continuous.norm
    unfold edgeArgument
    fun_prop
  have hD : ∀ j : ℕ, DifferentiableOn ℂ (iteratedDeriv j P) U := by
    intro j
    induction j with
    | zero =>
      rw [iteratedDeriv_zero]
      exact (boundaryEdgeAnalytic_window he he₁ x y t ht).1
    | succ j ih => simpa only [iteratedDeriv_succ] using ih.deriv hU
  have hPos (u : ℝ) (hu : t ≤ u) : (u : ℂ) ∈ U :=
    (edgeArgument_ratio_small_on_ray he he₁ ht hu).trans_lt (by norm_num)
  have hin (u : ℝ) (hu : t ≤ u) : 2*eps*Real.exp (1-u) ≤ 1/8 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith : 1-u ≤ 1-t)) (by positivity)).trans ht
  have hshift : ∀ m, (softEdgePoint eps (m+1, 0)).1 = (softEdgePoint eps (m, 0)).1 + eps := by
    intro m
    simp only [softEdgePoint, Nat.cast_add, Nat.cast_one]
    ring
  have heq : ∀ j m, n ≤ m → ((fwdDiff 1)^[j] (boundaryEdge eps x y)) m =
      ((fwdDiff eps)^[j] (fun u : ℝ => P (u : ℂ))) (softEdgePoint eps (m, 0)).1 := by
    intro j
    induction j with
    | zero =>
      intro m hm
      have htm : t ≤ (softEdgePoint eps (m, 0)).1 := by
        dsimp only [t, softEdgePoint]
        gcongr
      exact (boundaryEdgeAnalytic_eq he x y m
        ((edgeArgument_ratio_small_on_ray he he₁ ht htm).trans (by norm_num))).symm
    | succ j ih =>
      intro m hm
      simp only [Function.iterate_succ_apply', fwdDiff, ← hshift,
        ih m hm, ih (m+1) (hm.trans (Nat.le_succ m))]
  rw [heq k n le_rfl]
  change ‖((fwdDiff eps)^[k] (fun u : ℝ => P (u : ℂ))) t‖ ≤ _
  let F := fun j : ℕ => fun u : ℝ => iteratedDeriv j P (u : ℂ)
  rw [show (fun u : ℝ => P (u : ℂ)) = F 0 by simp [F]]
  refine norm_fwdDiff_iter_le_of_derivative he.le k F (a := t) (b := t+(k : ℝ)*eps) ?_ ?_ t le_rfl le_rfl
  · intro j _ u hu
    have h := ((hD j).differentiableAt (hU.mem_nhds (hPos u hu.1))).hasDerivAt
    exact HasDerivAt.comp_ofReal (by simpa only [F, iteratedDeriv_succ] using h)
  · intro u hu
    have h := (boundaryEdgeAnalytic_window he he₁ x y u (hin u hu.1)).2 k
    refine h.trans ?_
    have ha : |u| ≤ |t| + k := by
      have hdiff : |u-t| ≤ (k : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
        have h := mul_le_mul_of_nonneg_left he₁ (Nat.cast_nonneg k)
        nlinarith [hu.2]
      calc
        |u| = |(u-t)+t| := by rw [sub_add_cancel]
        _ ≤ |u-t| + |t| := abs_add_le _ _
        _ ≤ _ := by linarith
    gcongr

/-- The estimates apply throughout the half-logarithmic moving window for small meshes. -/
theorem eventually_boundaryEdge_window :
    ∀ᶠ eps in 𝓝[>] (0 : ℝ), 0 < eps ∧ eps ≤ 1 ∧
      ∀ t ≥ -(Real.log eps⁻¹)/2, 2 * eps * Real.exp (1-t) ≤ 1/8 := by
  have hlim : Tendsto (fun e : ℝ => 2 * Real.exp 1 * Real.sqrt e) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun e : ℝ => 2 * Real.exp 1 * Real.sqrt e) := by fun_prop
    simpa using hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
  have hsmall := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1/8 by norm_num))
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0), hsmall,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with eps he hS h₁
  change 0 < eps at he
  change 2 * Real.exp 1 * Real.sqrt eps < 1/8 at hS
  change eps < 1 at h₁
  refine ⟨he, h₁.le, fun t ht => ?_⟩
  have hh : -t ≤ -(1/2 : ℝ) * Real.log eps := by
    rw [Real.log_inv] at ht
    linarith
  have h := Real.exp_le_exp.mpr hh
  rw [show -(1/2 : ℝ) * Real.log eps = Real.log eps * -(1/2) by ring,
    ← Real.rpow_def_of_pos he, Real.rpow_neg he.le, ← Real.sqrt_eq_rpow] at h
  rw [sub_eq_add_neg, Real.exp_add]
  have hsq : eps * (Real.sqrt eps)⁻¹ = Real.sqrt eps := by
    rw [← div_eq_mul_inv, div_eq_iff (Real.sqrt_pos.mpr he).ne', ← pow_two, Real.sq_sqrt he.le]
  calc
    _ ≤ 2 * eps * (Real.exp 1 * (Real.sqrt eps)⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le) (by positivity)
    _ = (2 * Real.exp 1) * (eps * (Real.sqrt eps)⁻¹) := by ring
    _ = 2 * Real.exp 1 * Real.sqrt eps := by rw [hsq]
    _ ≤ _ := hS.le

end KPZJT
