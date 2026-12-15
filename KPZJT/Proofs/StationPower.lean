import KPZJT.Proofs.StationScalar
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}

def magnitude (hL : 0 < L) (a b : ℝ) (f : Profile) (p : U × U) (T : ℝ) :=
  if hT : 0 < T then ‖evalField hL a b hT f p‖ else 0

theorem magnitude_limit (hL : 0 < L) (a b : ℝ) (f : Profile) (p : U × U) :
    Tendsto (magnitude hL a b f p) (𝓝[>] 0) (𝓝 ‖f p.2‖) := by
  obtain ⟨A,hA,ha⟩ := walsh_bounds hL a b zero_lt_one
  obtain ⟨B,hB,hb⟩ := solve_bd hL a b zero_lt_one
  have hc : Continuous (fun t => ‖start L a b t f p‖) :=
    (act_cont_vary hL a b (t := fun t : ℝ => t*p.1) (by fun_prop)
      (continuous_const (y := f)) (continuous_const (y := p.2))).norm
  have hs : Tendsto (fun t => ‖start L a b t f p‖) (𝓝[>] 0) (𝓝 ‖f p.2‖) := by
    simpa [start,act] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hh : Tendsto (fun t => (magnitude hL a b f p t - ‖start L a b t f p‖)^2)
      (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun t => A * (B*‖f‖)^2 * Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
      simpa [Pi.mul_def] using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
        (((continuous_const (y := A*(B*‖f‖)^2)).mul Real.continuous_sqrt).tendsto 0))
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ ht
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    let Z := solve hL a b ht.1 f
    have he := congrArg Prod.snd (solve_point hL a b ht.1 f p)
    let X := (diag t (start L a b t f p)).2
    have hn : ‖X‖ = ‖start L a b t f p‖ := by simp [X,diag,norm_smul,det_norm]
    have hw : evalField hL a b ht.1 f p - X = (walsh hL a b Z.property p).2 :=
      sub_eq_iff_eq_add.mpr (he.trans (add_comm ..))
    rw [magnitude,dite_eq_left ht.1,← hn,← sq_abs]
    have hb' := hb t ht.1 ht.2 f
    have hu := abs_norm_sub_norm_le (evalField hL a b ht.1 f p) X
    rw [hw] at hu
    refine (pow_le_pow_left₀ (abs_nonneg _) (hu.trans (norm_snd_le _)) 2).trans
      ((ha t ht.1 ht.2 Z.property p p).1.trans ?_)
    gcongr
  have hk : Tendsto (fun t => magnitude hL a b f p t - ‖start L a b t f p‖) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.sqrt_sq_eq_abs,Real.sqrt_zero,Real.norm_eq_abs] using hh.sqrt
  simpa only [sub_add_cancel,zero_add] using hk.add hs

def power (hL : 0 < L) (a b : ℝ) (f w : Profile) (T : ℝ) (s y : U) :=
  (Real.sqrt L)⁻¹ ^ 2 * (evolve hL a b (T*(1-s)) w y)^2 * magnitude hL a b f (s,y) T ^ 2

theorem power_eq (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (f w : Profile) (s y : U) :
    power hL a b f w T s y = ‖intensity hL a b w (solve hL a b hT f).val s y‖^2 := by
  simp only [power,magnitude,dite_eq_left hT,intensity,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  rfl

theorem power_cont (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (f w : Profile) :
    Continuous (Function.uncurry (power hL a b f w T)) := by
  change Continuous (fun p : U × U => power hL a b f w T p.1 p.2)
  simp_rw [power_eq hL a b hT]
  exact (intensity_cont hL a b w (solve hL a b hT f).val).norm.pow 2

theorem power_limit (hL : 0 < L) (a b : ℝ) (f w : Profile) (s y : U) :
    Tendsto (fun T => power hL a b f w T s y) (𝓝[>] 0) (𝓝 ((w y*f y)^2 / L)) := by
  have ht : Tendsto (fun T => evolve hL a b (T*(1-s)) w y) (𝓝[>] 0) (𝓝 (w y)) := by
    have hc : Continuous (fun T : ℝ => evolve hL a b (T*(1-s)) w y) :=
      (evolve_cont hL a b (by fun_prop) continuous_const).eval continuous_const
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hh := ((ht.pow 2).const_mul ((Real.sqrt L)⁻¹ ^ 2)).mul
    ((magnitude_limit hL a b f (s,y)).pow 2)
  rw [inv_pow,Real.sq_sqrt hL.le,Real.norm_eq_abs,sq_abs] at hh
  convert hh using 2
  · simp [power,Real.sq_sqrt hL.le]
  ring

theorem power_bound (hL : 0 < L) (a b : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ T ∈ Ioc (0:ℝ) 1, ∀ f w : Profile, ∀ s y,
      ‖power hL a b f w T s y‖ ≤ A * ‖w‖^2 * ‖f‖^2 := by
  obtain ⟨B,hB,hb⟩ := act_bd (E := ℝ) hL a b zero_lt_one
  obtain ⟨D,hD,hd⟩ := solve_bd hL a b zero_lt_one
  have hB' : 0 < B := by linarith
  refine ⟨(Real.sqrt L)⁻¹ ^2 * B^2 * D^2,by positivity,fun T ht f w s y => ?_⟩
  have h1 : ‖evolve hL a b (T*(1-s)) w y‖ ≤ B * ‖w‖ :=
    hb _ ((mul_le_of_le_one_right ht.1.le (sub_le_self _ s.2.1)).trans ht.2) _ _
  have h2 : ‖evalField hL a b ht.1 f (s,y)‖ ≤ D*‖f‖ :=
    (norm_snd_le _).trans (((solve hL a b ht.1 f).val.norm_coe_le_norm _).trans (hd _ ht.1 ht.2 f))
  rw [power,magnitude,dite_eq_left ht.1,Real.norm_of_nonneg (by positivity),← sq_abs (evolve _ _ _ _ _ _)]
  convert mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2)
    (sq_nonneg (Real.sqrt L)⁻¹)) (pow_le_pow_left₀ (norm_nonneg _) h2 2)
    (sq_nonneg _) (by positivity) using 1
  ring

end Station
end KPZJT.Robin
