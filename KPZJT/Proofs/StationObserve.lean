import KPZJT.Proofs.StationMoments
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

namespace Station

variable {L a b S T R C : ℝ}


variable {f g : Profile} {p : Point} {t : ℝ}

theorem mean_cont : Continuous (fun f : Profile => ∫ x, f x) := by
  have h : LipschitzWith 1 (fun f : Profile => ∫ x, f x) := by
    apply LipschitzWith.of_dist_le_mul
    intro f g
    rw [dist_eq_norm_sub,← integral_sub (intU f.continuous) (intU g.continuous),
      NNReal.coe_one,one_mul,dist_eq_norm_sub]
    exact norm_intU fun x => (f-g).norm_coe_le_norm x
  exact h.continuous

theorem overlap_cont : Continuous (fun p : Point => overlapSpace p.1 p.2) :=
  mean_cont.comp (continuous_fst.mul continuous_snd)

theorem overlap_pos (hf : Strict f) (hg : Strict g) : 0 < overlapSpace f g :=
  Geometry.integral_pos_of_pos_weight (intU (f.continuous.mul g.continuous))
    (fun x => mul_pos (hf x) (hg x))

theorem overlap_scale (c : ℝ) (f g : Profile) :
    overlapSpace (c • f) g = c * overlapSpace f g := by
  simp only [overlapSpace,ContinuousMap.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

theorem overlap_add (f g w : Profile) :
    overlapSpace (f+g) w = overlapSpace f w + overlapSpace g w := by
  simp only [overlapSpace,ContinuousMap.add_apply,add_mul]
  exact integral_add (intU (f.continuous.mul w.continuous)) (intU (g.continuous.mul w.continuous))

theorem overlap_sub (f g w : Profile) :
    overlapSpace (f-g) w = overlapSpace f w - overlapSpace g w := by
  simp only [overlapSpace,ContinuousMap.sub_apply,sub_mul]
  exact integral_sub (intU (f.continuous.mul w.continuous)) (intU (g.continuous.mul w.continuous))

theorem overlap_bound (f g : Profile) : ‖overlapSpace f g‖ ≤ ‖f‖ * ‖g‖ := by
  apply norm_intU
  intro x
  rw [norm_mul]
  exact mul_le_mul (f.norm_coe_le_norm x) (g.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _)

theorem overlap_le {w : Profile} (hw : Strict w) (h : ∀ x, f x ≤ g x) :
    overlapSpace f w ≤ overlapSpace g w :=
  integral_mono (intU (f.continuous.mul w.continuous)) (intU (g.continuous.mul w.continuous))
    (fun x => mul_le_mul_of_nonneg_right (h x) (hw x).le)

theorem strict_one : Strict 1 := fun _ => zero_lt_one

def ratio (p : Point) (w : Profile) :=
  Real.log (overlapSpace p.1 w) - Real.log (overlapSpace p.2 w)

theorem ratio_meas : Measurable (Function.uncurry ratio) :=
  (Real.measurable_log.comp (overlap_cont.measurable.comp
    (measurable_fst.fst.prodMk measurable_snd))).sub
  (Real.measurable_log.comp (overlap_cont.measurable.comp
    (measurable_fst.snd.prodMk measurable_snd)))

theorem ratio_scale {w : Profile} {c : ℝ} (hp : inside p) (hw : Strict w) (hc : 0 < c) :
    ratio p (c • w) = ratio p w := by
  unfold ratio
  rw [overlap_swap p.1,overlap_swap p.2,overlap_scale,overlap_scale,
    Real.log_mul hc.ne' (overlap_pos hw hp.1).ne',Real.log_mul hc.ne' (overlap_pos hw hp.2).ne',
    add_sub_add_left_eq_sub,overlap_swap w,overlap_swap w]

theorem ratio_bound {w : Profile} (hc : 1 ≤ C) (hp : valid C p) (hw : Strict w) :
    |ratio p w| ≤ Real.log C := by
  have hc' : 0 < C := by linarith
  have h {f g : Profile} (hf : Strict f) (hg : Strict g) (h : ∀ x, f x ≤ C*g x) :
      Real.log (overlapSpace f w)-Real.log (overlapSpace g w) ≤ Real.log C := by
    rw [sub_le_iff_le_add,← Real.log_mul hc'.ne' (overlap_pos hg hw).ne',← overlap_scale]
    exact Real.log_le_log (overlap_pos hf hw) (overlap_le hw h)
  exact abs_sub_le_iff.mpr ⟨h hp.1.1 hp.1.2 (fun x => (hp.2 x).1),
    h hp.1.2 hp.1.1 (fun x => (hp.2 x).2)⟩

def observation (p : Point) (h : AnchoredProfile) := ratio p (expInitial h)

theorem observation_meas (p : Point) : Measurable (observation p) :=
  meas_joint (F := ratio) (X := fun _ => p) ratio_meas measurable_const expInitial_meas

def average (h : AnchoredProfile) : Profile →L[ℝ] ℝ where
  toFun f := overlapSpace f (expInitial h) / overlapSpace 1 (expInitial h)
  map_add' f g := by rw [overlap_add,add_div]
  map_smul' c f := by rw [overlap_scale,mul_div_assoc]; rfl
  cont := (overlap_cont.comp (continuous_id.prodMk continuous_const)).div_const _

theorem average_bound (h : AnchoredProfile) (f : Profile) : |average h f| ≤ ‖f‖ := by
  have he := expInitial_strict h
  have hp := overlap_pos strict_one he
  change |overlapSpace f (expInitial h) / overlapSpace 1 (expInitial h)| ≤ _
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_le]
  constructor
  · rw [← neg_mul,← overlap_scale]
    exact overlap_le he fun x => by
      simpa using (abs_le.mp (show |f x| ≤ ‖f‖ from f.norm_coe_le_norm x)).1
  rw [← overlap_scale]
  exact overlap_le he fun x => by simpa using (le_abs_self (f x)).trans (f.norm_coe_le_norm x)

theorem average_meas (f : Profile) : Measurable (fun h => average h f) :=
  (overlap_cont.measurable.comp (measurable_const.prodMk expInitial_meas)).div
    (overlap_cont.measurable.comp (measurable_const.prodMk expInitial_meas))

theorem perturb_inside (ht : t ∈ logBall ‖f‖) : inside (1 + t • f,1) :=
  ⟨fun x => lt_trans (by norm_num) (logBall_bounds ht
    (show |f x| ≤ ‖f‖ from f.norm_coe_le_norm x)).1,strict_one⟩

theorem log_average (ht : t ∈ logBall ‖f‖) (h : AnchoredProfile) :
    observation (1 + t • f,1) h = Real.log (1+t*average h f) := by
  have he := expInitial_strict h
  have hp := overlap_pos strict_one he
  change Real.log (overlapSpace (1+t • f) (expInitial h)) - Real.log (overlapSpace 1 (expInitial h)) =
    Real.log (1+t*(overlapSpace f (expInitial h)/overlapSpace 1 (expInitial h)))
  rw [← Real.log_div (overlap_pos (perturb_inside ht).1 he).ne' hp.ne',overlap_add,
    overlap_scale,add_div,div_self hp.ne',mul_div_assoc]

end Station
end KPZJT.Robin
