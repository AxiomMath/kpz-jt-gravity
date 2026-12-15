import KPZJT.Proofs.NoiseTilt
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


variable {L a b S T R : ℝ} {X : RV} {f g : Profile} {Z V : SHEField}

theorem Stable.front_eq (h : Stable L a b (S+T) f Z) (v : Stable L a b S f V)
    (hL : 0 < L) (hS : 0 < S) (hT : 0 < T) (hx : Cyl X) (hr : R ∈ Icc 0 S) :
    h.motion hx R = mass T (X ∘ rear S T) • v.motion (hx.comp (front_cyl S T)) R := by
  let A := X ∘ front S T
  let B := X ∘ rear S T
  have ha : Cyl A := hx.comp (front_cyl S T)
  rcases hr.1.eq_or_lt with rfl|hR
  · rw [h.motion_zero,v.motion_zero,smul_smul,mul_comm,split_mass hS hT hx]
  let Y := A ∘ reverseBlock S R R
  have hy : Cyl Y := ha.comp (reverse_cyl S R R)
  have ho := opposite_reverse ha hS hR le_rfl hr.2
  have hq : R ≤ S+T := hr.2.trans (le_add_of_nonneg_right hT.le)
  have ho' : Opposite (S+T) X R R Y := by
    have hh : Opposite S (X ∘ insertBlock (S+T) 0 S) (R-0) R Y := by rw [sub_zero]; exact ho
    exact hh.block hx (add_pos hS hT) hS le_rfl (by linarith) (by simp) (by simpa using hr.2)
  apply bil_ext
  intro g
  have hg := process_stable hL a b hR g
  apply mul_left_cancel₀ (mass_ne R hy.linear)
  rw [bil_mul,h.pair_start hg hL (add_pos hS hT) hR hq hx hy ho',
    mul_left_comm,v.pair_start hg hL hS hR hr.2 ha hy ho,split_mass hS hT hx]
  ring

theorem process_front (hL : 0 < L) (a b : ℝ) (hS : 0 < S) (hT : 0 < T) (f : Profile)
    (hr : R ∈ Icc 0 S) :
    (fun p => process hL a b (add_pos hS hT) f (concat S T p) (posTime (S+T) R))
      =ᵐ[jointNoise S T] fun p => process hL a b hS f p.1 (posTime S R) := by
  let F (ω : Ω) := process hL a b hS f ω (posTime S R)
  have hi : Integrable F (noiseLaw S) := process_int ..
  refine profile_pull (concat_law hS hT) (extract_meas S T) (extract_inv hS hT)
    (process_int ..) (hi.comp_fst (noiseLaw T)) (fun X hx => ?_)
  have h := (process_stable hL a b (add_pos hS hT) f).front_eq
    (process_stable hL a b hS f) hL hS hT hx hr
  rw [motion_tilt,motion_tilt] at h
  rw [h]
  let A := X ∘ front S T
  let B := X ∘ rear S T
  have ht := tilt_int (hx.linear.meas.comp (concat_law hS hT).measurable) (hi.comp_fst (noiseLaw T))
  rw [integral_prod _ ht,← integral_smul]
  apply integral_congr_ae
  filter_upwards with ω
  change mass T B • tilt A F ω =
    ∫ η, phase (X (front S T ω + rear S T η)) • liftReal (F ω) ∂noiseLaw T
  simp only [hx.split,phase_add,tilt,A,B,mass,smul_smul,integral_smul_const,integral_const_mul]
  rw [mul_comm]
  rfl

end KPZJT.Robin
