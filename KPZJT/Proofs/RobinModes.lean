import KPZJT.Proofs.RobinFourier
noncomputable section
open MeasureTheory
open scoped Topology
namespace KPZJT.Robin
open Real (pi)

theorem mode_cont (n : ℕ) : Continuous (mode n) := by
  unfold mode
  split_ifs <;> fun_prop

theorem mode_noise {L : ℝ} (hL : 0 < L) (k : ℕ) (x : U) :
    noiseMode L k (L*x) = mode k x / Real.sqrt L := by
  cases k with
  | zero => simp [noiseMode,mode]
  | succ n =>
    rw [noiseMode,mode,ite_eq_right (Nat.succ_ne_zero _),Real.sqrt_div (by norm_num)]
    rw [show (↑(n+1) : ℝ)*pi*(L*x)/L = ↑(n+1)*pi*x by field_simp]
    ring

def cosine (n : ℤ) (x : U) := Real.cos (n*pi*x)

theorem cos_cont (n : ℤ) : Continuous (cosine n) := by unfold cosine; fun_prop

theorem cos_int (n : ℤ) : (∫ x, cosine n x) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · simp [hn,cosine]
  rw [ite_eq_right hn]
  have h : (n : ℝ) * pi ≠ 0 := mul_ne_zero (by exact_mod_cast hn) Real.pi_ne_zero
  unfold cosine
  rw [integral_subtype measurableSet_Icc (fun x => Real.cos (n*pi*x)),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left Real.cos h,integral_cos]
  simp [Real.sin_int_mul_pi]

theorem cos_prod (n m : ℤ) :
    (∫ x, cosine n x * cosine m x) =
      ((if n-m = 0 then 1 else 0) + (if n+m = 0 then 1 else 0)) / 2 := by
  have he (x : U) : cosine n x * cosine m x =
      (cosine (n-m) x + cosine (n+m) x) / 2 := by
    simp only [cosine,Int.cast_add,Int.cast_sub,add_mul,sub_mul,Real.cos_sub,Real.cos_add]
    ring
  simp_rw [he]
  have hi (k : ℤ) : Integrable (cosine k) := (cos_cont k).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  rw [integral_div, integral_add (hi _) (hi _),cos_int,cos_int]

theorem mode_pos_eq {n : ℕ} (hn : n ≠ 0) (x : U) :
    mode n x = Real.sqrt 2 * cosine n x := by simp [mode,hn,cosine]

theorem mode_int (n : ℕ) : (∫ x, mode n x) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · simp [mode,hn]
  simp_rw [mode_pos_eq hn]
  rw [integral_const_mul,cos_int]
  simp [hn]

theorem mode_ortho (n m : ℕ) :
    (∫ x, mode n x * mode m x) = if n = m then 1 else 0 := by
  have h0 (x : U) : mode 0 x = 1 := by simp [mode]
  by_cases hn : n = 0
  · simp only [hn,h0,one_mul,mode_int,eq_comm]
  by_cases hm : m = 0
  · simp only [hm,h0,mul_one,mode_int]
  simp_rw [mode_pos_eq hn,mode_pos_eq hm,mul_mul_mul_comm (Real.sqrt 2) _ (Real.sqrt 2),
    Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [integral_const_mul,cos_prod, ite_eq_right (by omega : (n : ℤ) + m ≠ 0)]
  simp [sub_eq_zero]
  ring
  
variable {L t s : ℝ}

theorem decay_pos (L t : ℝ) (n : ℕ) : 0 < decay L t n := Real.exp_pos _

theorem decay_add (L t s : ℝ) (n : ℕ) : decay L (t+s) n = decay L t n * decay L s n := by
  unfold decay
  rw [← Real.exp_add]
  ring_nf

theorem decay_anti (hL : 0 < L) (hst : s ≤ t) (n : ℕ) : decay L t n ≤ decay L s n := by
  rw [decay,decay,Real.exp_le_exp,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hst (freq_pos hL).le) (sq_nonneg _)

theorem mode_prod_bound (L t : ℝ) (n : ℕ) (x y : U) :
    ‖decay L t n * mode n x * mode n y‖ ≤ decay L t n * (2*2) := by
  rw [mul_assoc,norm_mul,norm_mul,Real.norm_of_nonneg (decay_pos ..).le]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (mode_bound ..) (mode_bound ..) (norm_nonneg _)
    (by norm_num)) (decay_pos ..).le

def Regular (K : ℝ → U → U → ℝ) : Prop :=
  ∀ {t : ℝ}, 0 < t → ∀ x y, ContinuousAt (fun p : ℝ × U × U => K p.1 p.2.1 p.2.2) (t,x,y)

theorem Regular.comp {K : ℝ → U → U → ℝ} (h : Regular K)
    {X : Type*} [TopologicalSpace X] {p : X} {r : X → ℝ} {x y : X → U}
    (hr : ContinuousAt r p) (hx : ContinuousAt x p) (hy : ContinuousAt y p)
    (hp : 0 < r p) : ContinuousAt (fun q => K (r q) (x q) (y q)) p :=
  (h hp (x p) (y p)).tendsto.comp (hr.prodMk_nhds (hx.prodMk_nhds hy))

theorem Regular.spatial {K : ℝ → U → U → ℝ} (h : Regular K)
    (ht : 0 < t) (x : U) : Continuous (K t x) := by
  rw [continuous_iff_continuousAt]
  exact fun y => h.comp continuousAt_const continuousAt_const continuousAt_id ht

theorem regular_N (hL : 0 < L) : Regular (N L) := by
  intro t ht x y
  let S := {p : ℝ × U × U | t/2 ≤ p.1}
  have hs : S ∈ 𝓝 (t,x,y) := continuous_fst.continuousAt (le_mem_nhds (by dsimp; linarith : t/2 < (t,x,y).1))
  have hf (n : ℕ) : Continuous (fun p : ℝ × U × U =>
      decay L p.1 n * mode n p.2.1 * mode n p.2.2) := by
    have := mode_cont n
    unfold decay
    fun_prop
  refine ContinuousOn.continuousAt (s := S) ?_ hs
  refine (continuousOn_tsum (fun n => (hf n).continuousOn)
    ((decay_sum hL (half_pos ht)).mul_right (2*2)) ?_).congr ?_
  · intro n p hp
    exact (mode_prod_bound ..).trans (mul_le_mul_of_nonneg_right (decay_anti hL hp n) (by norm_num))
  intro p hp
  exact N_fourier hL ((half_pos ht).trans_le hp) _ _

end KPZJT.Robin
