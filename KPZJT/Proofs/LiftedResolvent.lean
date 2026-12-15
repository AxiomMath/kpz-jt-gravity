import KPZJT.Proofs.StrongResolvent
noncomputable section
open MeasureTheory Set Filter MagneticSchrodinger
open scoped Topology LinearPMap ENNReal
namespace KPZJT.Mesh
open FK
variable {e k a : ℝ}

def shifted (e k a : ℝ) (F : Site → ℂ) (b : Site) :=
  latticeHamiltonian e k F b + (a : ℂ) * F b

theorem shifted_ae (he : 0 < e) (k a : ℝ) {x : H} {F : Site → ℂ}
    (hx : x =ᵐ[volume] cellEmbedding e F) :
    (a • x - difference e k x : H) =ᵐ[volume] cellEmbedding e (shifted e k a F) := by
  rw [difference_apply]
  filter_upwards [Lp.coeFn_sub (a • x) ((tick e)⁻¹ • (step e k x - x)),Lp.coeFn_smul a x,
    Lp.coeFn_smul (tick e)⁻¹ (step e k x - x),Lp.coeFn_sub (step e k x) x,hx,step_embed he k hx]
    with z h₁ h₂ h₃ h₄ h₅ h₆
  simp only [h₁,Pi.sub_apply,h₂,Pi.smul_apply,h₃,h₄,h₅,h₆,Complex.real_smul,cellEmbedding]
  split
  · unfold tick shifted latticeHamiltonian
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  simp

def solution (e k a : ℝ) (f : H) : Site → ℂ :=
  cellProjection e (resolvent e k a (project e f))

theorem Small.rep (h : Small e k a) (f : H) :
    resolvent e k a (project e f) =ᵐ[volume] cellEmbedding e (solution e k a f) := by
  have hh := project_ae h.pos (resolvent e k a (project e f))
  rwa [h.preserve _ (project_eq h.pos (project_ae h.pos f))] at hh

theorem Small.correct (h : Small e k a) (f : H) :
    latticeResolventAction e k a f (solution e k a f) := by
  refine ⟨(mem_embed h.pos _).mp ((Lp.memLp _).ae_eq (h.rep f)),?_⟩
  have hh := shifted_ae h.pos k a (h.rep f)
  rw [h.solve] at hh
  have he := (projection_embed h.pos hh).symm.trans (projection_embed h.pos (project_ae h.pos f))
  exact congrFun he

theorem Small.unique (h : Small e k a) (f : H) {F : Site → ℂ} (hF : latticeResolventAction e k a f F) :
    F = solution e k a f := by
  let x := ((mem_embed h.pos F).mpr hF.1).toLp _
  have hx : x =ᵐ[volume] cellEmbedding e F := MemLp.coeFn_toLp _
  have hh := shifted_ae h.pos k a hx
  rw [show shifted e k a F = cellProjection e f from funext hF.2] at hh
  have hi := Lp.ext (hh.trans (project_ae h.pos f).symm)
  have he := h.recover x
  rw [hi] at he
  rw [solution,he,projection_embed h.pos hx]

theorem elp_diff {x y : H} {f g : Plane → ℂ} (hx : x =ᵐ[volume] f) (hy : y =ᵐ[volume] g) :
    eLpNorm (fun z => f z - g z) 2 volume = ENNReal.ofReal (dist x y) := by
  rw [← edist_dist,Lp.edist_def]
  exact eLpNorm_congr_ae (hx.sub hy).symm

theorem lifted_resolvent (ha : 2*k^2 < a) : LiftedResolventClaim k a (continuumR ha) := by
  intro f
  refine ⟨fun e => solution e k a f,?_,?_⟩
  · filter_upwards [eventually_small ha] with e he
    exact ⟨he.correct f,fun _ hh => he.unique f hh,(Lp.memLp _).ae_eq (he.rep f)⟩
  have hh := (resolvent_variable ha tendsto_id (project_limit f)).dist
    (tendsto_const_nhds (x := continuumR ha f))
  rw [dist_self] at hh
  have hh' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh
  rw [ENNReal.ofReal_zero] at hh'
  refine hh'.congr' ?_
  filter_upwards [eventually_small ha] with e he
  exact (elp_diff (he.rep f) (EventuallyEq.rfl (f := (continuumR ha f : Plane → ℂ)))).symm

theorem complex_scalar (a : ℝ) (x : H) : (a : ℂ) • x = a • x :=
  IsScalarTower.algebraMap_smul ℂ a x

theorem hamiltonian_recover (ha : 2*k^2 < a) {A : H →ₗ.[ℂ] H}
    (hg : plane.generator k = -A) (x : A.domain) :
    continuumR ha (A x + (a : ℂ) • (x : H)) = (x : H) := by
  rw [complex_scalar,add_comm,← sub_neg_eq_add]
  apply continuumR_recovers
  rw [hg]
  exact (-A).mem_graph x

theorem tilted_solutions (ha : 2*k^2 < a) (f : H) :
    ∃ g : (jtTiltedHamiltonian k).domain, (g : H) = continuumR ha f ∧
      ∀ x : (jtTiltedHamiltonian k).domain,
        jtTiltedHamiltonian k x + (a : ℂ) • (x : H) = f ↔ x = g := by
  have hh := continuumR_graph ha f
  rw [plane_tilted_generator] at hh
  obtain ⟨g,hg,he⟩ := LinearPMap.mem_graph_iff _ |>.mp hh
  refine ⟨g,hg,fun x => ⟨fun hx => ?_,fun hx => ?_⟩⟩
  · apply Subtype.ext
    exact (hamiltonian_recover ha (plane_tilted_generator k) x).symm.trans
      ((congrArg (continuumR ha) hx).trans hg.symm)
  subst x
  rw [complex_scalar,hg]
  rw [LinearPMap.neg_apply] at he
  simp only at he
  rw [neg_eq_iff_eq_neg.mp he]
  abel

section
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (U : Submodule ℂ G) [CompleteSpace U] (i : U →L[ℂ] H) (r : U →L⋆[ℂ] U →L[ℂ] ℂ)
    (hinj : Function.Injective i) (hdens : DenseRange i)
    (herm : ∀ u v, starRingEnd ℂ (r u v) = r v u)
    (nonneg : ∀ u, 0 ≤ (r u u).re)
    (coer : ∃ α > 0, ∀ u, α * ‖u‖ ^ 2 ≤ (r u u).re + ‖i u‖ ^ 2)

theorem graphResolvent_eq (ha : 0 < a) (ha' : 2*k^2 < a)
    (hg : plane.generator k = -graphFormOperator U i r hinj hdens) :
    continuumR ha' = graphFormResolvent U i r herm nonneg coer a ha := by
  apply ContinuousLinearMap.ext
  intro f
  have h := formOperator_formResolvent (ι := i) (q := r) herm nonneg coer a ha hinj hdens f
  have hh := hamiltonian_recover ha' hg
    ⟨_,formResolvent_mem_domain herm nonneg coer a ha hinj hdens f⟩
  exact (congrArg (continuumR ha') h.symm).trans hh

end

theorem base_resolvent (ha : 0 < a) : LiftedResolventClaim 0 a (jtResolvent a ha) := by
  have ha' : 2*(0:ℝ)^2 < a := by simpa using ha
  have h : continuumR ha' = jtResolvent a ha := graphResolvent_eq
    (schrodingerFormDomain jtDirections jtWeight continuous_jtWeight)
    (schrodingerEmbedding jtDirections jtWeight continuous_jtWeight)
    (schrodingerForm jtDirections jtWeight continuous_jtWeight)
    (schrodingerEmbedding_injective _ _ _) (schrodingerEmbedding_dense _ _ _)
    (schrodingerForm_herm _ _ _) (schrodingerForm_nonnegative _ _ _)
    (schrodingerForm_coercive _ _ _) ha ha' plane_generator
  rw [← h]
  exact lifted_resolvent ha'

end KPZJT.Mesh
