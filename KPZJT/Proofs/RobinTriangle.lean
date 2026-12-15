import KPZJT.Proofs.RobinDuhamel
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KPZJT.Robin

variable {F G H : Heat} {t : ℝ}

abbrev dt (t : ℝ) : Measure ℝ := volume.restrict (Ioo 0 t)

theorem aet (t : ℝ) : ∀ᵐ s ∂dt t, s ∈ Ioo 0 t := ae_restrict_mem measurableSet_Ioo

theorem int_dt (ht : 0 < t) (f : ℝ → ℝ) :
    (∫ s in (0:ℝ)..t, f s) = ∫ s, f s ∂dt t := by
  rw [intervalIntegral.integral_of_le ht.le,integral_Ioc_eq_integral_Ioo]

theorem ii_dt (ht : 0 < t) (f : ℝ → ℝ) :
    IntervalIntegrable f volume 0 t ↔ Integrable f (dt t) :=
  intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le

theorem int_flip (ht : 0 < t) (f : ℝ → ℝ) :
    ∫ s, f (t-s) ∂dt t = ∫ s, f s ∂dt t := by
  rw [← int_dt ht,← int_dt ht,intervalIntegral.integral_comp_sub_left,sub_zero,sub_self]

theorem join_dt (ht : 0 < t) (i : U) (F G : Heat) (x y : U) :
    join i F G t x y = ∫ s, F (t-s) x i * G s i y ∂dt t := int_dt ht _

theorem join_flip (ht : 0 < t) (i : U) (F G : Heat) (x y : U) :
    join i F G t x y = ∫ r, F r x i * G (t-r) i y ∂dt t := by
  rw [join_dt ht,← int_flip ht]
  simp only [sub_sub_cancel]

def rev (F : Heat) : Heat := fun t x y => F t y x
def absK (F : Heat) : Heat := fun t x y => ‖F t x y‖

theorem Good.rev (hf : Good F) : Good (rev F) where
  reg := by
    intro t ht x y
    exact Regular.comp hf.reg (p := (t,x,y)) continuousAt_fst continuous_snd.snd.continuousAt
      continuous_snd.fst.continuousAt ht
  bound T hT := by
    obtain ⟨A,hA,h⟩ := hf.bound T hT
    exact ⟨A,hA,fun t ht htT x y => h t ht htT y x⟩

theorem Good.absK (hf : Good F) : Good (absK F) where
  reg := fun ht x y => (hf.reg ht x y).norm
  bound T hT := by
    obtain ⟨A,hA,h⟩ := hf.bound T hT
    exact ⟨A,hA,fun t ht htT x y => by simpa [Robin.absK] using h t ht htT x y⟩

theorem join_rev (ht : 0 < t) (i : U) (F G : Heat) (x y : U) :
    join i (rev G) (rev F) t y x = join i F G t x y := by
  rw [join_dt ht,join_flip ht]
  simp only [rev,mul_comm]

theorem int_node (hf : Good F) (hg : Good G) (ht : 0 < t) (i x y : U) :
    Integrable (fun s => F (t-s) x i * G s i y) (dt t) :=
  (ii_dt ht _).mp (node_int hf hg ht i x y)

theorem int_node_flip (hf : Good F) (hg : Good G) (ht : 0 < t) (i x y : U) :
    Integrable (fun s => F s x i * G (t-s) i y) (dt t) := by
  simpa only [rev,mul_comm] using int_node hg.rev hf.rev ht i y x

theorem Regular.meas {F : Heat} (hf : Regular F) (x y : U) :
    Measurable ((Ioi (0:ℝ)).indicator (fun s => F s x y)) := by
  classical
  have hc : ContinuousOn (fun s => F s x y) (Ioi 0) :=
    fun s hs => (hf.comp continuousAt_id continuousAt_const continuousAt_const
      (show 0 < id s from hs)).continuousWithinAt
  exact hc.measurable_piecewise (continuousOn_const (c := (0:ℝ))) measurableSet_Ioi

def tri (F G H : Heat) (i j x y : U) (t r s : ℝ) :=
  (Ioo 0 (t-r)).indicator (fun z => F r x i * (G (t-r-z) i j * H z j y)) s

theorem tri_meas (hf : Good F) (hg : Good G) (hh : Good H) (i j x y : U) (t : ℝ) :
    AEStronglyMeasurable (Function.uncurry (tri F G H i j x y t)) ((dt t).prod (dt t)) := by
  let d (p : ℝ × ℝ) := t-p.1-p.2
  have hd : Measurable d := by unfold d; fun_prop
  have h := ((Regular.meas hf.reg x i).comp (measurable_fst (β := ℝ))).mul
    (((Regular.meas hg.reg i j).comp hd).mul ((Regular.meas hh.reg j y).comp measurable_snd))
  refine h.aestronglyMeasurable.congr ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst.ae (aet t)).and
    (Measure.quasiMeasurePreserving_snd.ae (aet t))] with p hp
  simp only [Pi.mul_apply,Function.uncurry,tri,Function.comp_apply,d,indicator_of_mem (mem_Ioi.mpr hp.1.1),
    indicator_of_mem (mem_Ioi.mpr hp.2.1)]
  by_cases h : p.2 < t-p.1
  · rw [indicator_of_mem (mem_Ioi.mpr (sub_pos.mpr h)),indicator_of_mem
      (show p.2 ∈ Ioo 0 (t-p.1) from ⟨hp.2.1,h⟩)]
  rw [indicator_of_notMem (show t-p.1-p.2 ∉ Ioi 0 from fun h' => h (sub_pos.mp h')),
    indicator_of_notMem (show p.2 ∉ Ioo 0 (t-p.1) from fun h' => h h'.2)]
  ring

theorem tri_eval (F G H : Heat) (i j x y : U) {t r : ℝ} (hr : r ∈ Ioo 0 t) :
    ∫ s, tri F G H i j x y t r s ∂dt t = F r x i * join j G H (t-r) i y := by
  have hsub : Ioo 0 (t-r) ⊆ Ioo (0:ℝ) t := Ioo_subset_Ioo_right (sub_le_self _ hr.1.le)
  rw [join_dt (sub_pos.mpr hr.2),← integral_const_mul]
  unfold tri dt
  rw [setIntegral_indicator measurableSet_Ioo,inter_eq_self_of_subset_right hsub]

theorem tri_int (hf : Good F) (hg : Good G) (hh : Good H) (ht : 0 < t) (i j x y : U) :
    Integrable (Function.uncurry (tri F G H i j x y t)) ((dt t).prod (dt t)) := by
  rw [integrable_prod_iff (tri_meas hf hg hh i j x y t)]
  constructor
  · filter_upwards [aet t] with r hr
    apply Integrable.integrableOn
    apply IntegrableOn.integrable_indicator _ measurableSet_Ioo
    exact (int_node hg hh (sub_pos.mpr hr.2) j i y).const_mul (F r x i)
  apply (int_node_flip hf.absK (good_join j hg.absK hh.absK) ht i x y).congr
  filter_upwards [aet t] with r hr
  rw [← tri_eval _ _ _ _ _ _ _ hr]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only [Function.uncurry,tri,absK,norm_indicator_eq_indicator_norm,norm_mul]

theorem join_assoc (hf : Good F) (hg : Good G) (hh : Good H) (ht : 0 < t) (i j x y : U) :
    join i F (join j G H) t x y = join j (join i F G) H t x y := by
  rw [join_flip ht,join_dt ht]
  have h := integral_integral_swap (tri_int hf hg hh ht i j x y)
  refine Eq.trans ?_ (h.trans ?_)
  · exact integral_congr_ae ((aet t).mono fun r hr => (tri_eval F G H i j x y hr).symm)
  apply integral_congr_ae
  filter_upwards [aet t] with s hs
  rw [← join_rev (sub_pos.mpr hs.2),mul_comm,show H s j y = rev H s y j from rfl,← tri_eval (rev H) (rev G) (rev F) j i y x hs]
  apply integral_congr_ae
  filter_upwards [aet t] with r hr
  simp only [tri,rev,indicator_apply,mem_Ioo,hr.1,hs.1,true_and,sub_right_comm t r s]
  split_ifs <;> first | linarith | ring

end KPZJT.Robin
