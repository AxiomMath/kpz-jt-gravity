import KPZJT.Proofs.GraphIntegrable
noncomputable section
open MeasureTheory Set Filter TauCeti.Semigroups
open scoped Topology LinearPMap NNReal

namespace KPZJT.FK
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

theorem closed_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (G : Submodule ℂ H) (hG : IsClosed (G : Set H)) {f : Ω → H}
    (hi : Integrable f μ) (hm : ∀ᵐ x ∂μ, f x ∈ G) : (∫ x, f x ∂μ) ∈ G := by
  let : IsClosed (G : Set H) := hG
  apply (Submodule.Quotient.mk_eq_zero G).mp
  change G.mkQL (∫ x, f x ∂μ) = 0
  rw [← G.mkQL.integral_comp_comm hi]
  refine integral_eq_zero_of_ae ?_
  exact hm.mono fun x hx => (Submodule.Quotient.mk_eq_zero G).mpr hx

theorem graph_unique (A : H →ₗ.[ℂ] H) {x y z : H}
    (hy : (x,y) ∈ A.graph) (hz : (x,z) ∈ A.graph) : y = z := by
  obtain ⟨u,hu,hu'⟩ := A.mem_graph_iff.mp hy
  obtain ⟨v,hv,hv'⟩ := A.mem_graph_iff.mp hz
  exact hu'.symm.trans ((congrArg A.toFun (Subtype.ext (hu.trans hv.symm))).trans hv')

namespace Frame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [FiniteDimensional ℝ E]
    (F : Frame E)

def ContainsTests (k : ℝ) (G : Submodule ℂ (SpectralL2 E × SpectralL2 E)) : Prop :=
  ∀ f : Test E, (f.vec, F.infinitesimal k f) ∈ G

def graphSecond (k t : ℝ) (f : Test E) : SpectralL2 E :=
  ∫ b, Real.exp (slope k b) • F.infinitesimal k (F.transported f t b) ∂law t

theorem graphAverage (k : ℝ) {G : Submodule ℂ (SpectralL2 E × SpectralL2 E)}
    (hG : IsClosed (G : Set (SpectralL2 E × SpectralL2 E))) (hg : F.ContainsTests k G) (f : Test E) (t : ℝ≥0) :
    (F.semigroup k t f.vec, F.graphSecond k t f) ∈ G := by
  erw [semigroup_apply,average,graphSecond,
    ← integral_pair (F.action_integrable k t.property f.vec)
      (F.action_graph_integrable k f t.property)]
  apply closed_integral G hG ((F.action_integrable k t.property f.vec).prodMk
    (F.action_graph_integrable k f t.property))
  filter_upwards with b
  rw [action,smul_apply,move_test _ (area_nonneg t.property _)]
  exact G.smul_of_tower_mem (Real.exp (slope k b)) (hg (F.transported f t b))

theorem graphAverage_eq (k : ℝ) (f : Test E) (t : ℝ≥0) :
    F.graphSecond k t f = F.semigroup k t (F.infinitesimal k f) := by
  apply graph_unique (F.generator k)
    (F.graphAverage k (F.generator_closed k) (F.generator_on_test k) f t)
  have h := F.average_deriv k f
  have hm := ((F.semigroup k).mem_domain_iff_tendsto f.vec).mpr ⟨_, h⟩
  have he := tendsto_nhds_unique ((F.semigroup k).generator_tendsto ⟨f.vec,hm⟩) h
  apply (F.generator k).mem_graph_iff.mpr
  refine ⟨⟨_,(F.semigroup k).map_mem_domain t hm⟩,rfl,?_⟩
  exact ((F.semigroup k).generator_map t ⟨f.vec,hm⟩).trans (congrArg (F.semigroup k t) he)

theorem resolvent_pair (k : ℝ) {G : Submodule ℂ (SpectralL2 E × SpectralL2 E)}
    (hG : IsClosed (G : Set (SpectralL2 E × SpectralL2 E))) (hg : F.ContainsTests k G)
    {a : ℝ} (ha : 2*k^2 < a) (x : SpectralL2 E) :
    let R := (F.semigroup k).resolvent (F.growth k) a ha
    (R x, a • R x - x) ∈ G := by
  let S := F.semigroup k
  let R := S.resolvent (F.growth k) a ha
  refine Test.vec_dense.induction_on (p := fun f => (R f,a • R f - f) ∈ G) x
    (hG.preimage (show Continuous (fun f => (R f,a • R f - f)) by fun_prop)) ?_
  intro f
  have h := F.average_deriv k f
  have hm := (S.mem_domain_iff_tendsto f.vec).mpr ⟨_,h⟩
  have he := tendsto_nhds_unique (S.generator_tendsto ⟨f.vec,hm⟩) h
  have hr : a • R f.vec - f.vec = R (F.infinitesimal k f) := by
    have hh := S.resolventLeftInv (F.growth k) a ha ⟨f.vec,hm⟩
    change R (a • f.vec - _) = f.vec at hh
    rw [he,map_sub,map_smul] at hh
    rw [sub_eq_iff_eq_add] at hh
    rw [hh, add_sub_cancel_left]
  rw [hr]
  unfold R
  rw [S.resolvent_apply, S.resolvent_apply,
    ← integral_pair (S.integrableOn_resolvent_integrand (F.growth k) a ha _)
      (S.integrableOn_resolvent_integrand (F.growth k) a ha _)]
  apply closed_integral G hG ((S.integrableOn_resolvent_integrand (F.growth k) a ha _).prodMk
    (S.integrableOn_resolvent_integrand (F.growth k) a ha _))
  filter_upwards with t
  have hm := F.graphAverage k hG hg f t.toNNReal
  rw [F.graphAverage_eq] at hm
  exact G.smul_of_tower_mem (Real.exp (-(a*t))) hm

theorem generator_core (k : ℝ) {G : Submodule ℂ (SpectralL2 E × SpectralL2 E)}
    (hG : IsClosed (G : Set (SpectralL2 E × SpectralL2 E))) (hg : F.ContainsTests k G) :
    (F.generator k).graph ≤ G := by
  intro u hu
  obtain ⟨x,hx,hy⟩ := (F.generator k).mem_graph_iff.mp hu
  have hu' : u = ((x : SpectralL2 E),F.generator k x) := Prod.ext hx.symm hy.symm
  rw [hu']
  let a := 2*k^2 + 1
  have ha : 2*k^2 < a := lt_add_one _
  have h := F.resolvent_pair k hG hg ha (a • (x : SpectralL2 E) - F.generator k x)
  have hi : (F.semigroup k).resolvent (F.growth k) a ha
      (a • (x : SpectralL2 E) - F.generator k x) = x :=
    (F.semigroup k).resolventLeftInv (F.growth k) a ha ⟨x, x.property⟩
  dsimp only at h
  rw [hi,sub_sub_cancel] at h
  exact h

end Frame
end KPZJT.FK
