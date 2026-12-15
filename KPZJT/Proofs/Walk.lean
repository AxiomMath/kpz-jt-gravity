import KPZJT.Proofs.BlockArea
import KPZJT.Proofs.Divergence
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace KPZJT

abbrev Plane := ℝ × ℝ
variable {d : ℕ}

def walk (a : Plane) (z : Fin d → Plane) (i : Fin d) : Plane :=
  a + ∑ j, if j ≤ i then z j else 0

@[fun_prop] theorem walk_continuous :
    Continuous (fun p : Plane × (Fin d → Plane) => walk p.1 p.2) := by
  apply continuous_pi
  intro i
  exact continuous_fst.add (continuous_finsetSum _ fun j _ => by
    by_cases h : j ≤ i <;> simp only [h, ↓reduceIte] <;> fun_prop)

@[simp] theorem walk_zero (a : Plane) (z : Fin (d+1) → Plane) :
    walk a z 0 = a + z 0 := by
  simp [walk]

theorem walk_succ (a : Plane) (z : Fin (d+1) → Plane) (i : Fin d) :
    walk a z i.succ = walk (a + z 0) (fun j : Fin d => z j.succ) i := by
  simp [walk, Fin.sum_univ_succ, add_assoc]

theorem walk_preserving (a : Plane) :
    MeasurePreserving (walk (d := d) a) volume volume := by
  let : (volume : Measure Plane).IsAddHaarMeasure := jtVolumeHaar
  induction d generalizing a with
  | zero =>
    rw [show walk (d := 0) a = id from funext fun _ => Subsingleton.elim _ _]
    exact .id _
  | succ d ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => Plane) 0
    have he : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove _ _
    have hs : MeasurePreserving (fun p : Plane × (Fin d → Plane) =>
        (a + p.1, walk (a+p.1) p.2)) volume volume := by
      refine (measurePreserving_add_left (volume : Measure Plane) a).skew_product
        (g := fun x y => walk (a+x) y) ?_ (ae_of_all _ fun x => (ih (a+x)).map_eq)
      exact walk_continuous.measurable.comp
        ((measurable_const.add measurable_fst).prodMk measurable_snd)
    have h : e ∘ walk a = (fun p : Plane × (Fin d → Plane) =>
        (a + p.1, walk (a+p.1) p.2)) ∘ e := by
      funext z
      apply Prod.ext
      · exact walk_zero a z
      funext i
      change walk a z ((0 : Fin (d+1)).succAbove i) =
        walk (a + z 0) (fun j => z ((0 : Fin (d+1)).succAbove j)) i
      simp only [Fin.zero_succAbove, walk_succ]
    have hh := hs.comp he
    rw [← h] at hh
    simpa only [Function.comp_assoc, MeasurableEquiv.symm_comp_self, Function.id_comp,
      ← Function.comp_assoc] using he.symm.comp hh

def positions (w : AmplitudePoints d) : AmplitudePoints d := (w.1, walk (w.1,0) w.2)

theorem positions_preserving : MeasurePreserving (positions (d := d)) volume volume :=
  (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun x y => walk (x,0) y)
    (walk_continuous.measurable.comp ((measurable_fst.prodMk measurable_const).prodMk
      measurable_snd)) (ae_of_all _ fun x => (walk_preserving (x,0)).map_eq)

theorem walk_step (a : Plane) (z : Fin d → Plane) (i : Fin d) :
    walk a z i - Fin.cons (α := fun _ => Plane) a (walk a z) i.castSucc = z i := by
  have h : Fin.cons (α := fun _ => Plane) a (walk a z) i.castSucc = a + ∑ j, if j < i then z j else 0 := by
    cases d with
    | zero => exact Fin.elim0 i
    | succ d =>
      cases i using Fin.cases with
      | zero => simp
      | succ i =>
        rw [Fin.castSucc_succ, Fin.cons_succ, walk]
        congr 1
        exact Finset.sum_congr rfl fun j _ => if_congr
          (show j ≤ i.castSucc ↔ j < i.succ by
            rw [Fin.le_def, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega) rfl rfl
  rw [h, walk, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  intro j _ hji
  simp [le_iff_lt_or_eq, hji]

theorem positions_step (w : AmplitudePoints d) (i : Fin d) :
    amplitudeVertices (positions w) i.succ - amplitudeVertices (positions w) i.castSucc =
      w.2 i := by
  simp only [amplitudeVertices, positions, Fin.cons_succ]
  exact walk_step _ _ _

end KPZJT
