import KPZJT.Proofs.StationNeumann
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}

variable {f g : Profile} {t : ℝ} {F G : Heat}

def fixedHeat (f : Profile) : Heat := fun _ x _ => f x

def prim (F : Heat) : Heat := join 0 F (fixedHeat 1)

theorem prim_eq (ht : 0 < t) (F : Heat) (x y : U) :
    prim F t x y = ∫ s, F s x 0 ∂dt t := by
  simp only [prim,join_flip ht,fixedHeat,ContinuousMap.one_apply,mul_one]

theorem good_uniform (hf : Regular F) (hb : ∀ t, 0 < t → ∀ x y, ‖F t x y‖ ≤ C) :
    Good F where
  reg := hf
  bound T ht := by
    have hc := (norm_nonneg _).trans (hb T ht 0 0)
    refine ⟨C*Real.sqrt T+1,by positivity,fun s hs hsT x y => ?_⟩
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul (hb _ hs x y) (Real.sqrt_le_sqrt hsT) (by positivity) hc).trans
      (le_add_of_nonneg_right zero_le_one)

theorem good_fixed (f : Profile) : Good (fixedHeat f) :=
  good_uniform (C := ‖f‖) (fun _ _ _ => (f.continuous.comp continuous_snd.fst).continuousAt)
    (fun _ _ x _ => f.norm_coe_le_norm x)

theorem good_freeHeat (hL : 0 < L) (f : Profile) : Good (freeHeat L f) := by
  apply good_uniform (C := ‖f‖)
  · intro t ht x y
    exact (act_cont_pos (regular_N hL) ht f x).tendsto.comp
      ((continuous_fst.prodMk continuous_snd.fst).tendsto (t,x,y))
  intro t ht x y
  simpa only [freeHeat,N_mass hL ht,one_mul] using
    act_norm (regular_N hL) ht (fun x y => (N_pos hL ht x y).le) f x

theorem good_prim (h : Good F) : Good (prim F) := good_join 0 h (good_fixed _)

theorem Good_int (h : Good F) (ht : 0 < t) (x y : U) :
    Integrable (fun s => F s x y) (dt t) := by
  simpa only [fixedHeat,ContinuousMap.one_apply,mul_one] using
    int_node_flip h (good_fixed 1) ht y x 0

theorem freeHeat_limit (hL : 0 < L) (f : Profile) (x y : U) :
    Tendsto (fun t => freeHeat L f t x y) (𝓝[>] 0) (𝓝 (f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [near_identity hL f hε,self_mem_nhdsWithin] with t ht hs
  rw [dist_eq_norm_sub,freeHeat,act_pos (show 0 < t from hs)]
  exact ht x

theorem freeHeat_prim (hL : 0 < L) (hg : Gen L a b f g) (ht : 0 < t) (x y : U) :
    freeHeat L f t x y + wall (slope L a) (slope L b) (N L) (fixedHeat f) t x y =
      fixedHeat f t x y + prim (freeHeat L g) t x y := by
  have hc : Regular (freeHeat L f) := (good_freeHeat hL f).reg
  have hu : ContinuousAt (fun s => freeHeat L f s x y) t :=
    Regular.comp hc continuousAt_id continuousAt_const continuousAt_const ht
  have hi := Good_int (good_freeHeat hL g) ht x 0
  have hd (i : U) := (Good_int (good_N hL) ht x i).mul_const (f i)
  have hj : Integrable (speed L a b f g x) (dt t) :=
    (hi.sub ((hd 0).const_mul (slope L a))).sub ((hd 1).const_mul (slope L b))
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht
    (fun s hs => freeHeat_deriv hL hg x y (show 0 < s from hs.1)) ((ii_dt ht _).mpr hj)
    (freeHeat_limit hL f x y) (hu.continuousWithinAt (s := Iio t)).tendsto
  rw [int_dt ht] at hh
  have he : (∫ s, speed L a b f g x s ∂dt t) =
      (∫ s, freeHeat L g s x 0 ∂dt t) - slope L a * (∫ s, N L s x 0 * f 0 ∂dt t) -
        slope L b * (∫ s, N L s x 1 * f 1 ∂dt t) := by
    rw [← integral_const_mul,← integral_const_mul,
      ← integral_sub (f := fun s => freeHeat L g s x 0)
        (g := fun s => slope L a * (N L s x 0 * f 0)) hi ((hd 0).const_mul _),
      ← integral_sub (f := fun s => freeHeat L g s x 0 - slope L a * (N L s x 0 * f 0))
        (g := fun s => slope L b * (N L s x 1 * f 1)) (hi.sub ((hd 0).const_mul _))
          ((hd 1).const_mul _)]
    rfl
  rw [hh] at he
  simp only [wall,join_flip ht,fixedHeat,prim_eq ht]
  linarith

end Station
end KPZJT.Robin
