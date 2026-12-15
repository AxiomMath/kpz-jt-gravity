import KPZJT.Proofs.NoisePrefix
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


variable {L a b S T R : ℝ} {X Y : RV}

theorem chain_pair (hL : 0 < L) (a b : ℝ) (hS : 0 < S) (hT : 0 < T) (f g : Profile)
    (hx : Cyl X) (hR : 0 < R) (hr : R ≤ T)
    (hy : Cyl Y) (ho : Opposite T (X ∘ rear S T) R R Y) :
    mass R Y * bil (∫ z, tilt (X ∘ concat S T)
      (fun p => chainProc hL a b hS hT f p (posTime T R)) z ∂jointNoise S T) (liftReal g) =
    mass T (X ∘ rear S T) * bil ((process_stable hL a b hS f).motion (hx.comp (front_cyl S T)) S)
      ((process_stable hL a b hR g).motion hy R) := by
  let A := X ∘ front S T
  let B := X ∘ rear S T
  let U (ω : Ω) := process hL a b hS f ω 1
  have ha : Cyl A := hx.comp (front_cyl S T)
  have hb : Cyl B := hx.comp (rear_cyl S T)
  have hi := tilt_int (hx.linear.meas.comp (concat_law hS hT).measurable)
    (chain_int hL a b hS hT f (posTime T R))
  let P (z : Ω × Ω) := tilt (X ∘ concat S T)
    (fun p => chainProc hL a b hS hT f p (posTime T R)) z
  let G := (process_stable hL a b hR g).motion hy R
  rw [motion_tilt,posTime_end hS,bil_tilt ha.linear.meas (process_int ..)]
  change mass R Y * bilinear (liftReal g) (∫ z, P z ∂jointNoise S T) = _
  rw [← (bilinear _).integral_comp_comm hi,integral_prod _ ((bilinear _).integrable_comp hi),
    ← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  rw [(bilinear _).integral_comp_comm]
  · have he : (∫ η, P (ω,η) ∂noiseLaw T) =
        phase (A ω) • (process_stable hL a b hT (U ω)).motion hb R := by
      rw [motion_tilt,← integral_smul]
      exact integral_congr_ae (ae_of_all _ fun η => by
        simp only [P,tilt,Function.comp_apply,concat,hx.split,phase_add,chainProc,A,U,B,smul_smul])
    change mass R Y * bil (∫ η, P (ω,η) ∂noiseLaw T) (liftReal g) =
      mass T B * (phase (A ω) * bil (liftReal (U ω)) G)
    rw [he,bil_mul,mul_left_comm,
      (process_stable hL a b hT (U ω)).pair_start (process_stable hL a b hR g)
        hL hT hR hr hb hy ho,mul_left_comm]
  have hj := tilt_int hb.linear.meas (process_int hL a b hT (U ω) (posTime T R))
  apply (hj.smul (phase (A ω))).congr
  exact ae_of_all _ fun η => by
    simp only [Pi.smul_apply,tilt,Function.comp_apply,concat,hx.split,phase_add,chainProc,A,U,B,smul_smul]

theorem process_rear (hL : 0 < L) (a b : ℝ) (hS : 0 < S) (hT : 0 < T)
    (f : Profile) (hR : 0 < R) (hr : R ≤ T) :
    (fun p => process hL a b (add_pos hS hT) f (concat S T p) (posTime (S+T) (S+R)))
      =ᵐ[jointNoise S T] fun p => chainProc hL a b hS hT f p (posTime T R) := by
  refine profile_pull (concat_law hS hT) (extract_meas S T) (extract_inv hS hT)
    (process_int ..) (chain_int ..) (fun X hx => ?_)
  let Y := X ∘ rear S T ∘ reverseBlock T R R
  have hb := hx.comp (rear_cyl S T)
  have hy : Cyl Y := hb.comp (reverse_cyl T R R)
  have ho := opposite_reverse hb hT hR le_rfl hr
  have ho' : Opposite (S+T) X (S+R) R Y := by
    have hh : Opposite T (X ∘ insertBlock (S+T) S T) (S+R-S) R Y := by
      rw [add_sub_cancel_left]
      exact ho
    exact hh.block hx (add_pos hS hT) hT hS.le le_rfl (by simp) (by linarith)
  rw [← motion_tilt hL a b (add_pos hS hT) f hx]
  apply bil_ext
  intro g
  apply mul_left_cancel₀ (mass_ne R hy.linear)
  have H := process_stable hL a b (add_pos hS hT) f
  rw [H.pair_block (process_stable hL a b hR g) hL (add_pos hS hT) hR
    (by linarith : R ≤ S+R) (by linarith) hx hy ho',add_sub_cancel_right,
    H.front_eq (process_stable hL a b hS f) hL hS hT hx ⟨hS.le,le_rfl⟩,bil_mul]
  exact (chain_pair hL a b hS hT f g hx hR hr hy ho).symm

end KPZJT.Robin
