import KPZJT.Proofs.NoisePhase
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

open Complex (I)
open scoped ComplexConjugate

theorem phase_sub (x y : ℝ) : phase (x-y) = phase x * conj (phase y) := by
  simp only [phase,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,
    ← Complex.exp_add,Complex.ofReal_sub]
  congr 1
  ring

variable {ι : Type*} [Fintype ι] {R : ℝ}

def quad (M : ι → ι → ℂ) (z : ι → ℂ) := (∑ i, ∑ j, z i * conj (z j) * M i j).re

def spin (z : ι → ℂ) (v : ι → ℝ) (t : ℝ) (i : ι) := z i * phase (v i * t)

theorem spin_mem {z : ι → ℂ} (hz : z ∈ Metric.closedBall 0 R) (v : ι → ℝ) (t : ℝ) :
    spin z v t ∈ Metric.closedBall 0 R := by
  rw [Metric.mem_closedBall,dist_zero_right] at hz ⊢
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hz)).mpr
  intro i
  simpa [spin] using (norm_le_pi_norm z i).trans hz

def angular (M : ι → ι → ℂ) (v : ι → ℝ) (z : ι → ℂ) :=
  (∑ i, ∑ j, z i * conj (z j) * (I * (↑(v i-v j) : ℂ) * M i j)).re

theorem angular_deriv (M : ι → ι → ℂ) (v : ι → ℝ) (z : ι → ℂ) :
    HasDerivAt (fun t => quad M (spin z v t)) (angular M v z) 0 := by
  let A (i j : ι) (w : ℂ) := z i * conj (z j) *
    (Complex.exp (I * (↑(v i-v j) : ℂ) * w) * M i j)
  have h (i j : ι) : HasDerivAt (A i j)
      (z i * conj (z j) * (I * (↑(v i-v j) : ℂ) * M i j)) (↑(0:ℝ) : ℂ) := by
    simpa [A] using (((((hasDerivAt_id' (↑(0:ℝ) : ℂ)).const_mul
      (I * (↑(v i-v j) : ℂ))).cexp).mul_const (M i j)).const_mul (z i*conj (z j)))
  have he (t : ℝ) (i j : ι) : A i j t = spin z v t i * conj (spin z v t j) * M i j := by
    unfold A spin
    rw [mul_assoc I,← Complex.ofReal_mul,show Complex.exp (I * (↑((v i-v j)*t) : ℂ)) = phase ((v i-v j)*t) from rfl,sub_mul,phase_sub,map_mul]
    ring
  have hh := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ => h i j).real_of_complex
  simp only [he] at hh
  exact hh

theorem angular_zero (M : ι → ι → ℂ) (v : ι → ℝ) (z : ι → ℂ)
    (hz : z ∈ Metric.closedBall 0 R) (hmin : IsMinOn (quad M) (Metric.closedBall 0 R) z) :
    angular M v z = 0 := by
  apply IsLocalMin.hasDerivAt_eq_zero _ (angular_deriv M v z)
  have he : spin z v 0 = z := by ext1 i;simp [spin]
  filter_upwards with t
  change quad M (spin z v 0) ≤ quad M (spin z v t)
  rw [he]
  exact hmin (spin_mem hz v t)

end KPZJT.Robin
