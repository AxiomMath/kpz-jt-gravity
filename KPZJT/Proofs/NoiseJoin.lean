import KPZJT.Proofs.NoiseMass
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


variable {S T t : ℝ} {X Y : RV}

theorem block_cov (hS : 0 < S) (hT : 0 < T) (hx : Cyl X) (k : ℕ) (r : U) :
    cov[X,W (k,r);noiseLaw (S+T)] =
      cov[X ∘ front S T,W (k,r) ∘ front S T;noiseLaw S] +
      cov[X ∘ rear S T,W (k,r) ∘ rear S T;noiseLaw T] := by
  let t := (S+T)*r
  have hsT := add_pos hS hT
  have ht : t ∈ Icc 0 (S+T) := ⟨mul_nonneg hsT.le r.2.1,mul_le_of_le_one_right hsT.le r.2.2⟩
  change _ = cov[X ∘ front S T,W (k,posTime S (t-0));noiseLaw S] +
    cov[X ∘ rear S T,W (k,posTime T (t-S));noiseLaw T]
  rw [cov_start,cov_start S,cov_start T,sub_zero]
  have hw (u : ℝ) (hu : u ∈ Icc 0 S) :
      cov[X,inc k 0 (posTime (S+T) u);noiseLaw (S+T)] =
        cov[X ∘ front S T,inc k 0 (posTime S u);noiseLaw S] := by
    have hh := insert_cov hsT hS le_rfl (by linarith) (u := 0) (v := u)
      ⟨le_rfl,by linarith⟩ ⟨hu.1,by linarith [hu.2]⟩ hx k
    simpa only [posTime_zero,sub_zero,front] using hh
  have he : posTime (S+T) t = r := posTime_mul hsT r
  rcases le_total t S with h|h
  · rw [posTime_left hT (sub_nonpos.mpr h),show inc k 0 0 = 0 by ext; simp [inc],
      covariance_zero_right,add_zero,← hw t ⟨ht.1,h⟩,he]
  have hh := insert_cov hsT hT hS.le le_rfl (u := S) (v := t)
    ⟨le_rfl,le_add_of_nonneg_right hT.le⟩ ⟨h,ht.2⟩ hx k
  rw [sub_self,posTime_zero,he] at hh
  rw [posTime_right hS h,← posTime_end hS,← hw S ⟨hS.le,le_rfl⟩,rear,← hh,
    ← covariance_add_right (hx.linear.mem _) (inc_mem ..) (inc_mem ..)]
  congr 1
  ext ω
  simp only [Pi.add_apply,inc]
  ring

theorem split_cov (hS : 0 < S) (hT : 0 < T) (hx : Cyl X) (hy : Cyl Y) :
    cov[X,Y;noiseLaw (S+T)] =
      cov[X ∘ front S T,Y ∘ front S T;noiseLaw S] +
      cov[X ∘ rear S T,Y ∘ rear S T;noiseLaw T] := by
  let A := front S T
  let B := rear S T
  have ha {X : RV} (h : Cyl X) := (h.comp (front_cyl S T)).linear.mem S
  have hb {X : RV} (h : Cyl X) := (h.comp (rear_cyl S T)).linear.mem T
  apply hy.induct
  · change cov[X,0;noiseLaw (S+T)] = cov[X ∘ A,0;noiseLaw S] + cov[X ∘ B,0;noiseLaw T]
    simp
  · exact fun p => block_cov hS hT hx p.1 p.2
  · intro U V hu hv eu ev
    change _ = cov[X ∘ A,U ∘ A + V ∘ A;noiseLaw S] + cov[X ∘ B,U ∘ B + V ∘ B;noiseLaw T]
    rw [covariance_add_right (hx.linear.mem _) (hu.linear.mem _) (hv.linear.mem _),
      covariance_add_right (ha hx) (ha hu) (ha hv),covariance_add_right (hb hx) (hb hu) (hb hv),
      eu,ev,add_add_add_comm]
  intro c U _ eu
  change _ = cov[X ∘ A,c • (U ∘ A);noiseLaw S] + cov[X ∘ B,c • (U ∘ B);noiseLaw T]
  rw [covariance_smul_right,covariance_smul_right,covariance_smul_right,eu,mul_add]

theorem split_mass (hS : 0 < S) (hT : 0 < T) (hx : Cyl X) :
    mass (S+T) X = mass S (X ∘ front S T) * mass T (X ∘ rear S T) := by
  rw [mass_eq _ hx,mass_eq _ (hx.comp (front_cyl S T)),mass_eq _ (hx.comp (rear_cyl S T)),
    split_cov hS hT hx hx,← Complex.exp_add]
  simp only [Complex.ofReal_add]
  congr 1
  ring

def concat (S T : ℝ) (p : Ω × Ω) := front S T p.1 + rear S T p.2

abbrev jointNoise (S T : ℝ) := (noiseLaw S).prod (noiseLaw T)

theorem concat_law (hS : 0 < S) (hT : 0 < T) :
    MeasurePreserving (concat S T) (jointNoise S T) (noiseLaw (S+T)) := by
  have hm : Measurable (concat S T) := ((block_meas (front_cyl S T)).comp measurable_fst).add
    ((block_meas (rear_cyl S T)).comp measurable_snd)
  refine ⟨hm,ext_phase fun X hx => ?_⟩
  erw [integral_map hm.aemeasurable (phase_meas.comp hx.linear.meas).aestronglyMeasurable]
  change _ = mass (S+T) X
  simp only [Function.comp_apply,concat,hx.split,phase_add,split_mass hS hT hx]
  exact integral_prod_mul (μ := noiseLaw S) (ν := noiseLaw T) (fun ω => phase (X (front S T ω))) (fun η => phase (X (rear S T η)))

end KPZJT.Robin
