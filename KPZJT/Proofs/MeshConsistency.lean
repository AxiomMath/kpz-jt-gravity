import KPZJT.Proofs.MeshAction
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KPZJT.Mesh
open FK

def loss (e : ℝ) (j : ℤ) (v : Plane) (f : Test Plane) : H :=
  (e^2)⁻¹ • (translate (e • v) f.vec - mulWeight e j (translate (e • v) f.vec))

theorem loss_ae (e : ℝ) (j : ℤ) (v : Plane) (f : Test Plane) :
    loss e j v f =ᵐ[volume] fun x => (defect e x.1 j : ℂ) * f (x + e • v) := by
  let u := translate (e • v) f.vec
  have hu : u =ᵐ[volume] (f.shift (e • v)).fn := by
    unfold u
    rw [translate_test]
    exact Test.vec_ae _
  filter_upwards [Lp.coeFn_smul (e^2)⁻¹ (u - mulWeight e j u),
    Lp.coeFn_sub u (mulWeight e j u), mulWeight_ae e j u, hu] with x h1 h2 h3 h4
  change ((e^2)⁻¹ • (u - mulWeight e j u) : H) x = _
  rw [h1,Pi.smul_apply,h2,Pi.sub_apply,h3,weighted,h4,Complex.real_smul,defect]
  simp only [Test.shift,div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
  ring

theorem half_potential_ae (f : Test Plane) :
    ((1/2 : ℝ) • plane.potential f : H) =ᵐ[volume] fun x => (Real.exp (-x.1) / 2 : ℝ) * (f x : ℂ) := by
  rw [Frame.potential]
  filter_upwards [Lp.coeFn_smul (1/2 : ℝ) (f.times (V plane.ℓ) (smoothV plane.ℓ)).vec,
    (f.times (V plane.ℓ) (smoothV plane.ℓ)).vec_ae] with x h1 h2
  rw [h1,Pi.smul_apply,h2,Complex.real_smul]
  simp [Test.times,V,plane]
  ring

theorem loss_limit {j : ℤ} (hj : 0 ≤ j) (v : Plane) (f : Test Plane) :
    Tendsto (fun e => loss e j v f) (𝓝[>] 0) (𝓝 ((1/2 : ℝ) • plane.potential f)) := by
  obtain ⟨K,hK,h⟩ := f.support_family (continuous_id.smul (continuous_const (y := v)))
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  obtain ⟨C,hC⟩ := f.support.exists_bound_of_continuous f.continuous
  have hC0 := (norm_nonneg _).trans (hC 0)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn
    (f := fun x : Plane => Real.exp (-x.1 + 2)) (by fun_prop)
  apply tendsto_L2_compact (fun e => loss_ae e j v f) (half_potential_ae f) _ hK.measurableSet
    hK.measure_lt_top.ne (C := M*C + M*C)
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with e he he' x
    have h1 : 0 < e := he
    have h2 : e ≤ 1 := (show e < 1 from he').le
    by_cases hx : x ∈ K
    · have hm := (Real.le_norm_self _).trans (hM x hx)
      rw [indicator_of_mem hx]
      apply (norm_sub_le ..).trans
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
        Real.norm_of_nonneg (defect_nonneg ..),Real.norm_of_nonneg (by positivity : 0 ≤ Real.exp (-x.1)/2)]
      exact add_le_add (mul_le_mul ((defect_le h1 h2 x.1 hj).trans hm) (hC _) (norm_nonneg _)
        ((Real.exp_pos _).le.trans hm)) (mul_le_mul (by
          apply le_trans _ hm
          exact (half_le_self (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr (by linarith)))
          (hC _) (norm_nonneg _) ((Real.exp_pos _).le.trans hm))
    have hx0 := h 0 (left_mem_Icc.mpr zero_le_one) x hx
    have hxe := h e ⟨h1.le,h2⟩ x hx
    change f (x + (0:ℝ) • v) = 0 at hx0
    change f (x + e • v) = 0 at hxe
    rw [zero_smul,add_zero] at hx0
    simp [hx,hxe,hx0]
  · intro x
    have hc : Continuous (fun e : ℝ => f (x + e • v)) := f.continuous.comp (by fun_prop)
    have ht := (Complex.continuous_ofReal.continuousAt.tendsto.comp (defect_limit x.1 j)).mul
      (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    simpa only [Function.comp_apply,zero_smul,add_zero] using ht

def path (k : ℝ) (v : Plane) (f : Test Plane) (s : ℝ) : H :=
  Real.exp (-(k*s)) • translate (s • v) f.vec

def first (k : ℝ) (v : Plane) (f : Test Plane) (s : ℝ) : H :=
  (-k) • path k v f s + path k v (f.D v) s

def second (k : ℝ) (v : Plane) (f : Test Plane) (s : ℝ) : H :=
  (-k) • first k v f s + first k v (f.D v) s

theorem path_deriv (k : ℝ) (v : Plane) (f : Test Plane) (s : ℝ) :
    HasDerivAt (path k v f) (first k v f s) s := by
  have h := (((hasDerivAt_id' s).const_mul k).neg.exp).smul (translate_deriv f v s)
  convert h using 1
  · rfl
  unfold first path
  simp only [mul_one,smul_smul]
  module

theorem first_deriv (k : ℝ) (v : Plane) (f : Test Plane) (s : ℝ) :
    HasDerivAt (first k v f) (second k v f s) s :=
  ((path_deriv k v f s).const_smul (-k)).add (path_deriv k v (f.D v) s)

theorem second_continuous (k : ℝ) (v : Plane) (f : Test Plane) :
    Continuous (second k v f) :=
  ((continuous_iff_continuousAt.mpr fun s => (first_deriv k v f s).continuousAt).const_smul (-k)).add
    (continuous_iff_continuousAt.mpr fun s => (first_deriv k v (f.D v) s).continuousAt)

theorem path_zero (k : ℝ) (v : Plane) (f : Test Plane) : path k v f 0 = f.vec := by
  simp [path,translate_zero]

def symmetric (e k : ℝ) (v : Plane) (f : Test Plane) : H :=
  (e^2)⁻¹ • (path k v f e + path k v f (-e) - (2 : ℝ) • f.vec)

theorem symmetric_limit (k : ℝ) (v : Plane) (f : Test Plane) :
    Tendsto (fun e => symmetric e k v f) (𝓝[>] 0) (𝓝 (second k v f 0)) := by
  let R := remainder₂ (second k v f)
  have hc : Continuous (fun e => R e + R (-e)) :=
    (remainder₂_continuous (second_continuous ..)).add
      ((remainder₂_continuous (second_continuous ..)).comp continuous_neg)
  have h := (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  rw [neg_zero,show R 0 + R 0 = second k v f 0 by unfold R;rw [remainder₂_zero];module] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  have he' : 0 < e := he
  have hh := expand₂ (path_deriv k v f) (first_deriv k v f) (second_continuous k v f)
  simp_rw [path_zero] at hh
  rw [symmetric,sub_eq_iff_eq_add.mp (hh e),sub_eq_iff_eq_add.mp (hh (-e))]
  symm
  rw [inv_smul_eq_iff₀ (by positivity : e^2 ≠ 0)]
  unfold R
  module

end KPZJT.Mesh

namespace KPZJT.Mesh
open FK

def difference (e k : ℝ) : H →L[ℂ] H :=
  (tick e)⁻¹ • (step e k - ContinuousLinearMap.id ℂ H)

theorem difference_apply (e k : ℝ) (f : H) : difference e k f =
    (tick e)⁻¹ • (step e k f - f) := rfl

theorem difference_eq (e k : ℝ) (f : Test Plane) :
    difference e k f.vec = symmetric e k plane.e f + symmetric e k plane.d f -
      (Real.exp (-(k*e)) • loss e 1 plane.e f + Real.exp (k*e) • loss e 0 (-plane.e) f) := by
  simp only [difference_apply,step_apply,branch_apply,symmetric,path,loss,tick,neg_smul,smul_neg,
    mul_neg,neg_neg,inv_div,div_eq_mul_inv, mul_inv_rev,inv_inv]
  module

theorem second_eq (k : ℝ) (v : Plane) (f : Test Plane) :
    second k v f 0 = k^2 • f.vec + (-2*k) • (f.D v).vec + ((f.D v).D v).vec := by
  simp only [second,first,path_zero]
  module

theorem consistency (k : ℝ) (f : Test Plane) :
    Tendsto (fun e => difference e k f.vec) (𝓝[>] 0) (𝓝 (plane.infinitesimal k f)) := by
  have h : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h1 := (h.const_mul k).neg.rexp.smul (loss_limit zero_le_one plane.e f)
  have h2 := (h.const_mul k).rexp.smul (loss_limit le_rfl (-plane.e) f)
  have ht := ((symmetric_limit k plane.e f).add (symmetric_limit k plane.d f)).sub (h1.add h2)
  simp only [mul_zero,neg_zero,Real.exp_zero,one_smul,second_eq,← difference_eq] at ht
  convert ht using 2
  unfold Frame.infinitesimal Frame.grad Frame.laplace
  module

end KPZJT.Mesh
