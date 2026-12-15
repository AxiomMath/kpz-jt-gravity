import KPZJT.Proofs.NoiseFlow
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


variable {L a b T R : ℝ} {X : RV} {f g : Profile}

theorem liftReal_sub_smul (f g : Profile) (c : ℝ) :
    liftReal (f-c • g) = liftReal f-c • liftReal g := by
  ext1 x
  simp [Complex.real_smul]

theorem motion_linear (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (f g : Profile) (c : ℝ)
    (hx : Cyl X) (hr : R ∈ Icc 0 T) :
    (process_stable hL a b hT (f-c • g)).motion hx R =
    (process_stable hL a b hT f).motion hx R - c • (process_stable hL a b hT g).motion hx R := by
  rcases hr.1.eq_or_lt with rfl|hR
  · rw [Stable.motion_zero,Stable.motion_zero,Stable.motion_zero,liftReal_sub_smul,smul_sub,
      smul_comm (mass T X)]
  have hy := hx.comp (reverse_cyl T R R)
  have hop := opposite_reverse hx hT hR le_rfl hr.2
  apply bil_ext
  intro u
  have h (w : Profile) := (process_stable hL a b hT w).pair_start
    (process_stable hL a b hR u) hL hT hR hr.2 hx hy hop
  apply mul_left_cancel₀ (mass_ne R hy.linear)
  rw [bil_sub,bil_scale,mul_sub,mul_left_comm (mass R _) (c:ℂ),h,h,h,liftReal_sub_smul,bil_sub,bil_scale]
  ring

theorem process_linear (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (f g : Profile) (c : ℝ) :
    process hL a b hT (f-c • g) =ᵐ[noiseLaw T] process hL a b hT f-c • process hL a b hT g := by
  apply field_ext
  intro r x
  let F (f : Profile) (ω : Ω) := process hL a b hT f ω r x
  have hi f : Integrable (F f) (noiseLaw T) := (process_equation hL a b hT f).int r x
  apply test_ext (hi _) ((hi f).sub ((hi g).const_mul c))
  intro X hx
  have he := DFunLike.congr_fun (motion_linear hL a b hT f g c hx (R := T*r)
    ⟨mul_nonneg hT.le r.2.1,mul_le_of_le_one_right hT.le r.2.2⟩) x
  simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,Complex.real_smul,
    Stable.motion_apply,motion,posTime_mul hT] at he
  change test T X (F (f-c • g)) = test T X (fun ω => F f ω - c * F g ω)
  rw [he]
  unfold test
  rw [← integral_const_mul,← integral_sub (test_int hx.linear (hi f))
    ((test_int hx.linear (hi g)).const_mul (c:ℂ))]
  apply integral_congr_ae
  filter_upwards with ω
  rw [Complex.ofReal_sub,Complex.ofReal_mul]
  ring

theorem process_smul (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (f : Profile) (c : ℝ) :
    process hL a b hT (c • f) =ᵐ[noiseLaw T] c • process hL a b hT f := by
  have h := process_linear hL a b hT (c • f) f c
  have h' := process_linear hL a b hT f f 1
  rw [sub_self] at h
  rw [one_smul,one_smul,sub_self,sub_self] at h'
  filter_upwards [h.symm.trans h'] with ω hw
  exact sub_eq_zero.mp hw

theorem process_le (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (c : ℝ)
    (h : ∀ x, c*g x ≤ f x) : ∀ᵐ ω ∂noiseLaw T, ∀ r x,
      c * process hL a b hT g ω r x ≤ process hL a b hT f ω r x := by
  have hn := (process_stable hL a b hT (f-c • g)).nonneg hL hT (fun x => sub_nonneg.mpr (h x))
  filter_upwards [hn,process_linear hL a b hT f g c] with ω hω he
  intro r x
  rw [he] at hω
  exact sub_nonneg.mp (hω r x)

end KPZJT.Robin
