import KPZJT.Proofs.MeshEdge
import KPZJT.Proofs.FeynmanKac
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KPZJT.Mesh
open FK

def weighted (e : ℝ) (j : ℤ) (f : H) (x : Plane) := (weight e x.1 j : ℂ) * f x

theorem weighted_le (e : ℝ) (j : ℤ) (f : H) (x : Plane) : ‖weighted e j f x‖ ≤ ‖f x‖ := by
  rw [weighted,norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ weight e x.1 j from Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (weight_le_one ..)

theorem weighted_mem (e : ℝ) (j : ℤ) (f : H) : MemLp (weighted e j f) 2 volume := by
  refine (Lp.memLp f).norm.mono' ?_ (ae_of_all _ (weighted_le e j f))
  have hm := (Lp.stronglyMeasurable f).measurable
  apply Measurable.aestronglyMeasurable
  unfold weighted weight row
  fun_prop

def mulWeight (e : ℝ) (j : ℤ) : H →L[ℂ] H := by
  let L : H →ₗ[ℂ] H :=
    { toFun f := (weighted_mem e j f).toLp _
      map_add' f g := by
        apply Lp.ext
        filter_upwards [(weighted_mem e j (f+g)).coeFn_toLp,
          Lp.coeFn_add ((weighted_mem e j f).toLp _) ((weighted_mem e j g).toLp _),
          (weighted_mem e j f).coeFn_toLp,(weighted_mem e j g).coeFn_toLp,Lp.coeFn_add f g]
          with x h₁ h₂ h₃ h₄ h₅
        simp only [h₁,h₂,Pi.add_apply,h₃,h₄,weighted,h₅,mul_add]
      map_smul' c f := by
        apply Lp.ext
        filter_upwards [(weighted_mem e j (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((weighted_mem e j f).toLp _),
          (weighted_mem e j f).coeFn_toLp,Lp.coeFn_smul c f] with x h₁ h₂ h₃ h₄
        simp only [RingHom.id_apply,h₁,h₂,Pi.smul_apply,h₃,weighted,h₄,smul_eq_mul,mul_left_comm] }
  refine L.mkContinuous 1 fun f => ?_
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(weighted_mem e j f).coeFn_toLp] with x hx
  exact (congrArg norm hx).le.trans (weighted_le ..)

theorem mulWeight_ae (e : ℝ) (j : ℤ) (f : H) :
    mulWeight e j f =ᵐ[volume] weighted e j f := (weighted_mem e j f).coeFn_toLp

theorem mulWeight_bound (e : ℝ) (j : ℤ) (f : H) : ‖mulWeight e j f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [mulWeight_ae e j f] with x hx
  exact (congrArg norm hx).le.trans (weighted_le ..)

def branch (e s : ℝ) (j : ℤ) : H →L[ℂ] H :=
  (mulWeight e j).comp (translate (s • plane.e)).toContinuousLinearMap +
    (translate (s • plane.d)).toContinuousLinearMap

theorem branch_apply (e s : ℝ) (j : ℤ) (f : H) :
    branch e s j f = mulWeight e j (translate (s • plane.e) f) + translate (s • plane.d) f := rfl

theorem branch_norm (e s : ℝ) (j : ℤ) (f : H) : ‖branch e s j f‖ ≤ 2 * ‖f‖ := by
  rw [branch_apply,two_mul]
  exact (norm_add_le _ _).trans (add_le_add ((mulWeight_bound ..).trans_eq
    ((translate _).norm_map f)) ((translate _).norm_map f).le)

def step (e k : ℝ) : H →L[ℂ] H :=
  (1/4 : ℝ) • (Real.exp (-(k*e)) • branch e e 1 + Real.exp (k*e) • branch e (-e) 0)

theorem step_apply (e k : ℝ) (f : H) :
    step e k f = (1/4 : ℝ) •
      (Real.exp (-(k*e)) • branch e e 1 f + Real.exp (k*e) • branch e (-e) 0 f) := rfl

def tick (e : ℝ) : ℝ := e^2 / 4

theorem tick_pos {e : ℝ} (he : 0 < e) : 0 < tick e := by unfold tick; positivity

theorem tick_limit : Tendsto tick (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · exact (show Continuous tick from by unfold tick; fun_prop).continuousWithinAt.tendsto.trans
      (by simp [tick])
  exact (show ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e from self_mem_nhdsWithin).mono fun _ h => tick_pos h

theorem step_norm (e k : ℝ) : ‖step e k‖ ≤ Real.exp (2*k^2*tick e) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro f
  rw [step_apply,norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/4)]
  have h (s : ℝ) (j : ℤ) : ‖Real.exp (-(k*s)) • branch e s j f‖ ≤ Real.exp (-(k*s)) * (2*‖f‖) := by
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (branch_norm ..) (Real.exp_pos _).le
  have h' := h (-e) 0
  rw [mul_neg,neg_neg] at h'
  apply (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (h e 1) h'))
    (by norm_num : (0 : ℝ) ≤ 1/4)).trans
  rw [show 2*k^2*tick e = (k*e)^2/2 by unfold tick; ring]
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.cosh_le_exp_half_sq (k*e)) (norm_nonneg f))
  rw [Real.cosh_eq]
  exact le_of_eq (by ring)

end KPZJT.Mesh
