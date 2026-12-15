import KPZJT.Proofs.MeshResolvent
noncomputable section
open MeasureTheory Set Filter TauCeti.Semigroups
open scoped Topology LinearPMap
namespace KPZJT.Mesh
open FK

variable {k a : ℝ} (ha : 2*k^2 < a)

def realR : H →L[ℝ] H := (plane.semigroup k).resolvent (plane.growth k) a ha

theorem realR_graph (y : H) :
    (realR ha y, a • realR ha y - y) ∈ (plane.generator k).graph :=
  plane.resolvent_pair k (plane.generator_closed k) (plane.generator_on_test k) ha y

theorem realR_recovers {x y : H} (h : (x,y) ∈ (plane.generator k).graph) :
    realR ha (a • x - y) = x := by
  obtain ⟨u,hx,hy⟩ := (plane.generator k).mem_graph_iff.mp h
  simp only at hx hy
  rw [← hx,← hy]
  exact (plane.semigroup k).resolventLeftInv (plane.growth k) a ha ⟨u,u.property⟩

def continuumR : H →L[ℂ] H where
  toFun := realR ha
  map_add' := (realR ha).map_add
  map_smul' c y := by
    have hh := realR_recovers ha ((plane.generator k).graph.smul_mem c (realR_graph ha y))
    change realR ha (a • c • realR ha y - c • (a • realR ha y - y)) = _ at hh
    rw [smul_sub,smul_comm a,sub_sub_cancel] at hh
    exact hh
  cont := (realR ha).continuous

theorem continuumR_graph (y : H) :
    (continuumR ha y, a • continuumR ha y - y) ∈ (plane.generator k).graph :=
  realR_graph ha y

theorem continuumR_recovers {x y : H} (h : (x,y) ∈ (plane.generator k).graph) :
    continuumR ha (a • x - y) = x := realR_recovers ha h

def sources (k a : ℝ) (f : Test Plane) := a • f.vec - plane.infinitesimal k f

include ha in
theorem sources_dense :
    Dense (Submodule.span ℂ (range (sources k a)) : Set H) := by
  let D := Submodule.span ℂ (range (sources k a))
  let A : H × H →L[ℂ] H :=
    a • ContinuousLinearMap.fst ℂ H H - ContinuousLinearMap.snd ℂ H H
  let G := D.topologicalClosure.comap A.toLinearMap
  have hc : IsClosed (G : Set (H × H)) := D.isClosed_topologicalClosure.preimage A.continuous
  have hh : plane.ContainsTests k G := by
    intro f
    exact D.le_topologicalClosure (Submodule.subset_span (mem_range_self (f := sources k a) f))
  intro y
  have h := plane.resolvent_pair k hc hh ha y
  change a • realR ha y - (a • realR ha y - y) ∈ D.topologicalClosure at h
  rw [sub_sub_cancel] at h
  exact h

include ha in
theorem vanishing {ι : Type*} {l : Filter ι} {ε : ι → ℝ} (he : Tendsto ε l (𝓝[>] 0))
    {g : ι → H} (hg : Tendsto g l (𝓝 0)) :
    Tendsto (fun i => resolvent (ε i) k a (g i)) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := hg.norm.const_mul (((a-2*k^2)/2)⁻¹)
  rw [norm_zero,mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [he.eventually (eventually_small ha)] with i hi
  exact ((resolvent _ _ _).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    hi.resolvent_bound (norm_nonneg _))

include ha in
theorem resolvent_test (f : Test Plane) :
    Tendsto (fun e => resolvent e k a (sources k a f)) (𝓝[>] 0)
      (𝓝 (continuumR ha (sources k a f))) := by
  rw [sources,continuumR_recovers ha (plane.generator_on_test k f)]
  have h1 := (consistency k f).sub_const (plane.infinitesimal k f)
  rw [sub_self] at h1
  have h2 := (vanishing ha tendsto_id h1).add_const f.vec
  rw [zero_add] at h2
  apply h2.congr'
  filter_upwards [eventually_small ha] with e he
  change resolvent e k a (difference e k f.vec - plane.infinitesimal k f) + f.vec = _
  nth_rw 1 [show a • f.vec - plane.infinitesimal k f =
    (difference e k f.vec - plane.infinitesimal k f) + (a • f.vec - difference e k f.vec) by abel]
  rw [map_add,he.recover]

theorem resolvent_limit (f : H) : Tendsto (fun e => resolvent e k a f) (𝓝[>] 0)
    (𝓝 (continuumR ha f)) := by
  refine ContinuousLinearMap.tendsto_apply_of_dense (sources_dense ha)
    (f := fun e => resolvent e k a) (g := continuumR ha)
    ((eventually_small ha).mono fun _ h => h.resolvent_bound) ?_ f
  intro x hx
  refine Submodule.span_induction (p := fun x _ =>
    Tendsto (fun e => resolvent e k a x) (𝓝[>] 0) (𝓝 (continuumR ha x)))
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨g,rfl⟩
    exact resolvent_test ha g
  · simp
  · intro x y _ _ h₁ h₂
    simpa only [map_add] using h₁.add h₂
  · intro c x _ h
    simpa only [map_smul] using h.const_smul c

theorem resolvent_variable {ι : Type*} {l : Filter ι} {ε : ι → ℝ} (he : Tendsto ε l (𝓝[>] 0))
    {g : ι → H} {x : H} (hg : Tendsto g l (𝓝 x)) :
    Tendsto (fun i => resolvent (ε i) k a (g i)) l (𝓝 (continuumR ha x)) := by
  have h := hg.sub_const x
  rw [sub_self] at h
  simpa only [map_sub,sub_add_cancel,zero_add,Function.comp_apply] using
    (vanishing ha he h).add ((resolvent_limit ha x).comp he)

end KPZJT.Mesh
