import KPZJT.Proofs.NoiseDual
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


variable {T S t : ℝ} {X Y : RV}

theorem W_zero (T : ℝ) : ∀ᵐ ω ∂noiseLaw T, ∀ k, ω k 0 = 0 :=
  ae_all_iff.mpr fun k => (coord_preserving T k).quasiMeasurePreserving.ae
    (ae_eval_zero_wienerMeasure T.toNNReal)

theorem Cyl.center (hx : Cyl X) (T : ℝ) : (∫ ω, X ω ∂noiseLaw T) = 0 := by
  apply hx.induct
  · simp
  · intro p
    have hw := isWienerMeasure_wienerMeasure T.toNNReal
    exact ((coord_preserving T p.1).hasLaw.integral_comp
      (ContinuousMap.measurable_eval p.2).aestronglyMeasurable).trans (hw.integral_eval p.2)
  · intro A B ha hb ea eb
    rw [integral_add' (ha.linear.gaussian T).integrable (hb.linear.gaussian T).integrable,ea,eb,add_zero]
  intro c A ha ea
  simp only [Pi.smul_apply,integral_smul,ea,smul_zero]

theorem mass_eq (T : ℝ) (hx : Cyl X) :
    mass T X = Complex.exp (-(cov[X,X;noiseLaw T]:ℝ) / (2:ℂ)) := by
  have hg := hx.linear.gaussian T
  have hl : HasLaw X (gaussianReal (∫ ω, X ω ∂noiseLaw T) (Var[X;noiseLaw T]).toNNReal)
      (noiseLaw T) := ⟨hg.aemeasurable,hg.map_eq_gaussianReal⟩
  change complexMGF X (noiseLaw T) Complex.I = _
  rw [complexMGF_gaussianReal hl,hx.center,Real.coe_toNNReal _ (variance_nonneg ..),
    covariance_self hg.aemeasurable,Complex.I_sq]
  simp

theorem cov_start (T : ℝ) (X : RV) (k : ℕ) (r : U) :
    cov[X,W (k,r);noiseLaw T] = cov[X,inc k 0 r;noiseLaw T] := by
  have he : W (k,r) =ᵐ[noiseLaw T] inc k 0 r := by
    filter_upwards [W_zero T] with ω h
    simp [inc,W,h]
  unfold covariance
  rw [integral_congr_ae he]
  exact integral_congr_ae (he.mono fun ω h => by simp only [h])

def backward (T : ℝ) := reverseBlock T T T

theorem backward_cyl (T : ℝ) (p : Coord) : Cyl (W p ∘ backward T) := reverse_cyl .. 

theorem backward_cov (hT : 0 < T) (hx : Cyl X) (hy : Cyl Y) :
    cov[X,Y;noiseLaw T] = cov[X ∘ backward T,Y ∘ backward T;noiseLaw T] := by
  rw [covariance_comm,covariance_comm (X := X ∘ backward T)]
  refine cov_lift (backward_cyl T) (hx.linear.mem _) ((hx.comp (backward_cyl T)).linear.mem _)
    (fun p => ?_) hy
  rw [covariance_comm,covariance_comm (X := W p ∘ _)]
  obtain ⟨k,r⟩ := p
  have hh := reverse_cov hT hT le_rfl le_rfl (u := 0) (v := T*r)
    ⟨by simp,hT.le⟩ ⟨by rw [sub_self];exact mul_nonneg hT.le r.2.1,
      mul_le_of_le_one_right hT.le r.2.2⟩ hx k
  rw [posTime_zero,posTime_mul hT,sub_zero,posTime_end hT] at hh
  rw [cov_start]
  exact hh

theorem mass_back (hT : 0 < T) (hx : Cyl X) : mass T X = mass T (X ∘ backward T) := by
  rw [mass_eq T hx,mass_eq T (hx.comp (backward_cyl T)),backward_cov hT hx hx]

theorem backward_preserving (hT : 0 < T) :
    MeasurePreserving (backward T) (noiseLaw T) (noiseLaw T) := by
  have hm := block_meas (backward_cyl T)
  refine ⟨hm,ext_phase fun X hx => ?_⟩
  erw [integral_map hm.aemeasurable (phase_meas.comp hx.linear.meas).aestronglyMeasurable]
  exact (mass_back hT hx).symm

theorem posTime_left (hT : 0 < T) (ht : t ≤ 0) : posTime T t = 0 :=
  Set.projIcc_of_le_left zero_le_one (div_nonpos_of_nonpos_of_nonneg ht hT.le)

theorem posTime_right (hT : 0 < T) (ht : T ≤ t) : posTime T t = 1 :=
  Set.projIcc_of_right_le zero_le_one ((one_le_div hT).mpr ht)

def front (S T : ℝ) := insertBlock (S+T) 0 S
def rear (S T : ℝ) := insertBlock (S+T) S T

theorem front_cyl (S T : ℝ) (p : Coord) : Cyl (W p ∘ front S T) := insert_cyl ..
theorem rear_cyl (S T : ℝ) (p : Coord) : Cyl (W p ∘ rear S T) := insert_cyl ..

end KPZJT.Robin
