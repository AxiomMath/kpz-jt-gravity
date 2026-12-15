import KPZJT.Proofs.MeshEvolution
noncomputable section
open MeasureTheory Set Filter TauCeti.Semigroups
open scoped Topology NNReal
namespace KPZJT.Mesh
open FK

variable {e k a T δ : ℝ}

def growth (k t : ℝ) := Real.exp (2*k^2*t)

theorem growth_pos (k t : ℝ) : 0 < growth k t := Real.exp_pos _

theorem growth_one (k : ℝ) (ht : 0 ≤ T) : 1 ≤ growth k T :=
  Real.one_le_exp_iff.mpr (by positivity)

theorem growth_mono (k : ℝ) : Monotone (growth k) := fun _ _ h =>
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (by positivity))

theorem growth_succ (k h : ℝ) (n : ℕ) :
    growth k ((↑(n+1 : ℕ))*h) = growth k h * growth k (n*h) := by
  unfold growth
  rw [← Real.exp_add]
  push_cast
  congr 1
  ring

theorem step_bound (e k : ℝ) (f : H) : ‖step e k f‖ ≤ growth k (tick e) * ‖f‖ :=
  ((step e k).le_opNorm _).trans (mul_le_mul_of_nonneg_right (step_norm ..) (norm_nonneg _))

theorem power_bound (e k : ℝ) (n : ℕ) (f : H) :
    ‖(step e k ^ n) f‖ ≤ growth k (n*tick e) * ‖f‖ := by
  induction n with
  | zero => simp [growth]
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,growth_succ,mul_assoc]
    exact (step_bound ..).trans (mul_le_mul_of_nonneg_left ih (growth_pos ..).le)

theorem telescope (h : Small e k a) {x y : H} (hδ : 0 < δ)
    (hr : ∀ t ∈ Icc 0 T, ‖residual e k a x t‖ ≤ δ)
    (n : ℕ) (hn : n*tick e ≤ T) :
    ‖(step e k ^ n) y - curve e k a x (n*tick e)‖ ≤
      growth k (n*tick e) * (‖y - resolvent e k a x‖ + (n*tick e)*δ) := by
  have hp := tick_pos h.pos
  induction n with
  | zero => simp [growth,curve,flow]
  | succ n ih =>
    have ht : 0 ≤ (n:ℝ)*tick e := by positivity
    have he : ((n+1:ℕ) : ℝ)*tick e = n*tick e + tick e := by push_cast;ring
    have hn' := (le_add_of_nonneg_right hp.le).trans (he.symm.le.trans hn)
    specialize ih hn'
    have h1 := mul_le_mul_of_nonneg_left ih (growth_pos k (tick e)).le
    have h2 : ‖step e k (curve e k a x (n*tick e)) - curve e k a x (n*tick e + tick e)‖ ≤
        growth k (n*tick e + tick e) * (tick e * δ) := by
      rw [h.residual_eq _ ht,norm_smul,Real.norm_of_nonneg hp.le]
      exact (mul_le_mul_of_nonneg_left (hr _ ⟨ht,hn'⟩) hp.le).trans (le_mul_of_one_le_left
        (by positivity) (growth_one _ (add_nonneg ht hp.le)))
    rw [pow_succ',mul_apply_eq_comp,he]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (step e k (curve e k a x (n*tick e))) _).trans
    rw [← map_sub]
    have h3 := add_le_add ((step_bound ..).trans h1) h2
    exact h3.trans_eq (by rw [← he,growth_succ,he];ring)

def count (e t : ℝ) := ⌊4*t/e^2⌋₊

def rounded (e t : ℝ) := (count e t : ℝ)*tick e

theorem rounded_bounds (he : 0 < e) {t : ℝ} (ht : 0 ≤ t) :
    rounded e t ≤ t ∧ t - tick e < rounded e t := by
  have h : count e t = ⌊t / tick e⌋₊ := by
    unfold count tick
    congr 1
    field_simp
  rw [rounded,h]
  have hp := tick_pos he
  constructor
  · exact (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  have hh := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (t/tick e))
  linarith

theorem rounded_limit {ι : Type*} {l : Filter ι} {ε t : ι → ℝ} {s : ℝ}
    (he : Tendsto ε l (𝓝[>] 0)) (ht : Tendsto t l (𝓝 s)) (hp : ∀ᶠ i in l, 0 ≤ t i) :
    Tendsto (fun i => rounded (ε i) (t i)) l (𝓝 s) := by
  have hh := ht.sub ((tick_limit.comp he).mono_right nhdsWithin_le_nhds)
  rw [sub_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hh ht
  · filter_upwards [he.eventually self_mem_nhdsWithin,hp] with i hi hi'
    exact (rounded_bounds hi hi').2.le
  filter_upwards [he.eventually self_mem_nhdsWithin,hp] with i hi hi'
  exact (rounded_bounds hi hi').1

end KPZJT.Mesh
