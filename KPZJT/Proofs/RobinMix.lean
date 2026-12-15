import KPZJT.Proofs.RobinResolve
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KPZJT.Robin

variable {F G H E : Heat} {L t s : ℝ}

def mix (F G : Heat) (s t : ℝ) (x y : U) := ∫ z, F t x z * G s z y

theorem Regular.spatial' (hf : Regular F) (ht : 0 < t) (y : U) :
    Continuous (fun x => F t x y) := by
  rw [continuous_iff_continuousAt]
  exact fun x => hf.comp continuousAt_const continuousAt_id continuousAt_const ht

theorem int_mix (hf : Good F) (hg : Good G) (ht : 0 < t) (hs : 0 < s) (x y : U) :
    Integrable (fun z => F t x z * G s z y) :=
  intU ((Regular.spatial hf.reg ht x).mul (Regular.spatial' hg.reg hs y))

theorem mix_add (hf : Good F) (hg : Good G) (hh : Good H) (ht : 0 < t) (hs : 0 < s)
    (h : ∀ x y, E t x y = F t x y + G t x y) (x y : U) :
    mix E H s t x y = mix F H s t x y + mix G H s t x y := by
  simp only [mix,h,add_mul]
  exact integral_add (int_mix hf hh ht hs _ _) (int_mix hg hh ht hs _ _)

theorem int_singular (ht : 0 < t) (A B : ℝ) :
    Integrable (fun r => A / Real.sqrt (t-r) * (B / Real.sqrt r)) (dt t) := by
  rw [← ii_dt ht,ii_unit ht]
  refine (beta_int.const_mul (A*B)).congr ?_
  filter_upwards [aeR] with r hr
  exact (frac_prod ht hr A B).symm

theorem mix_join_int (hf : Good F) (hg : Good G) (hh : Good H)
    (ht : 0 < t) (hs : 0 < s) (i x y : U) :
    Integrable (Function.uncurry (fun (r : ℝ) (z : U) =>
      F (t-r) x i * G r i z * H s z y)) ((dt t).prod volume) := by
  obtain ⟨A,hA,ha⟩ := hf.bound t ht
  obtain ⟨B,hB,hb⟩ := hg.bound t ht
  have hH := Regular.spatial' hh.reg hs y
  refine ((int_singular ht A B).mul_prod (intU hH.norm)).mono' ?_ ?_
  · rw [dt,Measure.restrict_prod_eq_prod_univ]
    apply ContinuousOn.aestronglyMeasurable _ (measurableSet_Ioo.prod MeasurableSet.univ)
    intro p hp
    have h : p.1 ∈ Ioo 0 t := hp.1
    apply ContinuousAt.continuousWithinAt
    exact ((Regular.comp hf.reg (continuousAt_const.sub continuousAt_fst)
      continuousAt_const continuousAt_const (sub_pos.mpr h.2)).mul
      (Regular.comp hg.reg continuousAt_fst continuousAt_const continuousAt_snd h.1)).mul
      (hH.continuousAt.comp continuousAt_snd)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (aet t)] with p hp
  simp only [Function.uncurry, norm_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (ha _ (sub_pos.mpr hp.2) (sub_le_self _ hp.1.le) _ _)
    (hb _ hp.1 hp.2.le _ _) (norm_nonneg _) (by positivity)) (norm_nonneg _)

theorem mix_join (hf : Good F) (hg : Good G) (hh : Good H)
    (ht : 0 < t) (hs : 0 < s) (i x y : U) :
    mix (join i F G) H s t x y = join i F (mix G H s) t x y := by
  simp only [mix,join_dt ht,← integral_mul_const,← integral_const_mul,mul_assoc]
  have h := integral_integral_swap (mix_join_int hf hg hh ht hs i x y)
  simpa only [mul_assoc] using h.symm

theorem mix_wall (hf : Good F) (hg : Good G) (hh : Good H)
    (ht : 0 < t) (hs : 0 < s) (a b : ℝ) (x y : U) :
    mix (wall a b F G) H s t x y = wall a b F (mix G H s) t x y := by
  have h (i : U) := int_mix (good_join i hf hg) hh ht hs x y
  change _ = a * join 0 F (mix G H s) t x y + b * join 1 F (mix G H s) t x y
  rw [← mix_join hf hg hh ht hs, ← mix_join hf hg hh ht hs]
  simp only [mix,wall,add_mul,mul_assoc]
  rw [integral_add ((h 0).const_mul a) ((h 1).const_mul b),integral_const_mul,integral_const_mul]

end KPZJT.Robin
