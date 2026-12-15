import KPZJT.Proofs.StationPrimitive
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}

variable {f g : Profile} {t : ℝ} {F G H : Heat}

def hot (L a b : ℝ) (f : Profile) : Heat := fun t x _ => act (K L a b) t f x

theorem free_mix (hL : 0 < L) (ht : 0 < t) (f : Profile) (x y : U) :
    mix (N L) (fixedHeat f) 1 t x y = freeHeat L f t x y := by
  rw [freeHeat,act_pos ht]
  rfl

theorem hot_eq (hL : 0 < L) (a b : ℝ) (ht : 0 < t) (f : Profile) (x y : U) :
    hot L a b f t x y = freeHeat L f t x y +
      wall (slope L a) (slope L b) (K L a b) (freeHeat L f) t x y := by
  have h := mix_K hL a b ht zero_lt_one (good_fixed f) x y
  rw [free_mix hL ht,wall_congr ht _ _ _ _ (fun _ _ _ _ => rfl)
    (fun _ hs => free_mix hL hs f)] at h
  rw [hot,act_pos ht]
  exact h

theorem prim_hot (hL : 0 < L) (a b : ℝ) (ht : 0 < t) (g : Profile) (x y : U) :
    prim (hot L a b g) t x y = prim (freeHeat L g) t x y +
      wall (slope L a) (slope L b) (K L a b) (prim (freeHeat L g)) t x y := by
  have hk := good_K hL a b
  have hg := good_freeHeat hL g
  have h1 := good_fixed 1
  let W := wall (slope L a) (slope L b) (K L a b) (freeHeat L g)
  have he : prim (hot L a b g) t x y = prim (freeHeat L g) t x y + prim W t x y := by
    rw [prim_eq ht,prim_eq ht,prim_eq ht,← integral_add (Good_int hg ht x 0)
      (Good_int (good_wall hk hg _ _) ht x 0)]
    apply integral_congr_ae
    filter_upwards [aet t] with s hs
    exact hot_eq hL a b hs.1 g x 0
  rw [he]
  unfold prim W
  rw [join_wall_left hk hg h1 ht,wall,join_assoc hk hg h1 ht,join_assoc hk hg h1 ht]

theorem gen_hot (hL : 0 < L) (hg : Gen L a b f g) (ht : 0 < t) (x y : U) :
    hot L a b f t x y = fixedHeat f t x y + prim (hot L a b g) t x y := by
  have hK := good_K hL a b
  have hN := good_N hL
  have hf := good_fixed f
  let c := slope L a
  let d := slope L b
  let E : Heat := fun s z w => fixedHeat f s z w + prim (freeHeat L g) s z w
  have h1 := wall_add_right hK (good_freeHeat hL f) (good_wall hN hf c d) ht
    (E := E) (fun _ hs z w => (freeHeat_prim hL hg hs z w).symm) c d x y
  have h2 := wall_add_right hK hf (good_prim (good_freeHeat hL g)) ht
    (E := E) (fun _ _ _ _ => rfl) c d x y
  have h3 := wall_add_left hN (good_wall hK hN c d) hf ht (E := K L a b)
    (fun _ hs => duhamel_right hL a b hs) c d x y
  rw [wall_assoc hK hN hf ht] at h1
  rw [hot_eq hL a b ht,prim_hot hL a b ht]
  unfold c d at h1 h2 h3
  linarith only [h1,h2,h3,freeHeat_prim hL hg ht x y]

theorem Gen.evolve_eq (hg : Gen L a b f g) (hL : 0 < L) (ht : 0 < t) (x : U) :
    evolve hL a b t f x - f x = ∫ s, evolve hL a b s g x ∂dt t := by
  have h := gen_hot hL hg ht x 0
  rw [prim_eq ht] at h
  exact sub_eq_iff_eq_add'.mpr h

theorem Gen.limit {A : Type*} {l : Filter A} {s : A → ℝ} {u v : A → Profile}
    (hL : 0 < L) (h : ∀ᶠ i in l, Gen L a b (u i) (v i)) (hs : Tendsto s l (𝓝[>] 0))
    (hv : Tendsto v l (𝓝 g)) :
    Tendsto (fun i => (s i)⁻¹ • (evolve hL a b (s i) (u i) - u i)) l (𝓝 g) := by
  have he : Continuous (fun p : ℝ × Profile => evolve hL a b p.1 p.2) :=
    evolve_cont hL a b continuous_fst continuous_snd
  have hc := he.continuousAt (x := (0,g))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hc _ (half_pos hε)
  filter_upwards [h,hs.eventually (Ioo_mem_nhdsGT hδ),hv.eventually (Metric.ball_mem_nhds _ hδ)]
    with i hi hi' hvi
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (ContinuousMap.dist_le (half_pos hε).le).mpr
  intro x
  have hp := hi'.1
  rw [Real.dist_eq,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.sub_apply,hi.evolve_eq hL hp]
  have hix : Integrable (fun r => evolve hL a b r (v i) x) (dt (s i)) :=
    (ii_dt hp _).mp (((evolve_cont hL a b continuous_id continuous_const).eval
      continuous_const).intervalIntegrable _ _)
  have hu : (∫ _r, g x ∂dt (s i)) = s i * g x := by
    rw [← int_dt hp,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  rw [← inv_mul_cancel_left₀ hp.ne' (g x)] -- normalize constant
  rw [← hu,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,
    ← integral_sub hix (integrable_const _)]
  rw [← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le_const (C := ε/2) ?_) ?_
  · filter_upwards [aet (s i)] with r hr
    have ht : dist (r,v i) ((0:ℝ),g) < δ := by
      rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_of_pos hr.1]
      exact ⟨hr.2.trans hi'.2,hvi⟩
    have him := hd ht
    rw [evolve_zero] at him
    exact (ContinuousMap.dist_apply_le_dist x).trans him.le
  rw [dt,measureReal_restrict_apply_univ,Real.volume_real_Ioo,sub_zero,max_eq_left hp.le,mul_comm]

end Station
end KPZJT.Robin
