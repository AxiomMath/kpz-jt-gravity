import KPZJT.Proofs.NoisePositive
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


variable {L t : ℝ}

def bil (f g : State) := ∫ x, f x * g x

def liftReal (f : Profile) : State := ⟨fun x => f x,Complex.continuous_ofReal.comp f.continuous⟩

@[simp] theorem liftReal_apply (f : Profile) (x : U) : liftReal f x = f x := rfl

theorem bil_cont : Continuous (fun p : State × State => bil p.1 p.2) := by
  have hi : LipschitzWith 1 (fun g : State => ∫ x, g x) := by
    apply LipschitzWith.of_dist_le_mul
    intro f g
    rw [dist_eq_norm_sub,← integral_sub (intU f.continuous) (intU g.continuous)]
    simpa only [Measure.real,measure_univ,ENNReal.toReal_one,mul_one,NNReal.coe_one,one_mul,dist_eq_norm_sub] using
      norm_integral_le_of_norm_le_const (μ := (volume : Measure U))
        (f := fun x => f x - g x) (C := ‖f-g‖) (ae_of_all _ fun x => (f-g).norm_coe_le_norm x)
  exact hi.continuous.comp (continuous_fst.mul continuous_snd)

theorem bil_swap (f g : State) : bil f g = bil g f := by
  simp only [bil,mul_comm]

theorem bil_sub (f g u : State) : bil (f-g) u = bil f u - bil g u := by
  simp only [bil,ContinuousMap.sub_apply,sub_mul]
  exact integral_sub (intU (f.continuous.mul u.continuous)) (intU (g.continuous.mul u.continuous))

theorem bil_mul (c : ℂ) (f g : State) : bil (c • f) g = c * bil f g := by
  simp only [bil,ContinuousMap.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

theorem bil_scale (c : ℝ) (f g : State) : bil (c • f) g = (c:ℂ) * bil f g := by
  simp only [bil,ContinuousMap.smul_apply,Complex.real_smul,mul_assoc,integral_const_mul]

theorem bil_move (hL : 0 < L) (a b : ℝ) (ht : 0 < t) (f g : State) :
    bil (evolve hL a b t f) g = bil (evolve hL a b t g) f := by
  let H (x y : U) := K L a b t x y • f y * g x
  have hc : Continuous (Function.uncurry H) :=
    ((K_cont hL a b ht).smul (f.continuous.comp continuous_snd)).mul (g.continuous.comp continuous_fst)
  have hi : Integrable (Function.uncurry H) (volume.prod volume) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [bil,evolve_apply,act_pos ht,← integral_mul_const]
  refine (integral_integral_swap hi).trans ?_
  refine integral_congr_ae (ae_of_all _ fun y => integral_congr_ae (ae_of_all _ fun x => ?_))
  dsimp only [H]
  rw [K_symm hL a b ht x y,Complex.real_smul,Complex.real_smul]
  ring

theorem bil_ext {f g : State} (h : ∀ u, bil f (liftReal u) = bil g (liftReal u)) : f = g := by
  let F := f-g
  have hz (u : Profile) : bil F (liftReal u) = 0 := by rw [bil_sub,h,sub_self]
  have hu (p : ℂ →L[ℝ] ℝ) (hp : ∀ (z : ℂ) (c : ℝ), p (z*c) = p z*c) :
      ∀ x, p (F x) = 0 := by
    let u : Profile := ⟨_,p.continuous.comp F.continuous⟩
    have he : (∫ x, u x * u x) = 0 := by
      have he := congrArg p (hz u)
      erw [bil,← p.integral_comp_comm (intU (F.continuous.mul (liftReal u).continuous)),map_zero] at he
      simp only [Pi.mul_apply,liftReal_apply,hp,Function.comp_apply] at he
      exact he
    have hw := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun x => mul_self_nonneg (u x)))
      (intU (u.continuous.mul u.continuous))).mp he
    have hu : (fun x => u x) =ᵐ[volume] fun _ => 0 :=
      hw.mono fun _ he => mul_self_eq_zero.mp he
    intro x
    have hc := ((act_cont (L := 1) zero_lt_one 0 0 u).comp
      (continuous_id.prodMk (continuous_const (y := x)))).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
    have h0 : act (K 1 0 0) 0 u x = 0 := by
      apply tendsto_nhds_unique hc
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      change (0:ℝ) = act (K 1 0 0) t u x
      rw [act_pos (show 0 < t from ht)]
      exact (integral_eq_zero_of_ae (by filter_upwards [hu] with y hy; simp [hy])).symm
    simpa [act,u] using h0
  apply sub_eq_zero.mp
  ext1 x
  exact Complex.ext (hu Complex.reCLM (by intros; simp) x) (hu Complex.imCLM (by intros; simp) x)

end KPZJT.Robin
