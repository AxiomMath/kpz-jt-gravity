import KPZJT.Proofs.LiftedResolvent
noncomputable section
open MeasureTheory Set Filter TauCeti.Semigroups
open scoped Topology NNReal
namespace KPZJT.Mesh
open FK

theorem compact_eventually {ι X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {l : Filter ι} {P : ι → X → Prop}
    (hp : ∀ x ∈ K, ∀ᶠ p in l ×ˢ 𝓝[K] x, P p.1 p.2) :
    ∀ᶠ i in l, ∀ x ∈ K, P i x := by
  refine hK.induction_on (p := fun s => ∀ᶠ i in l, ∀ x ∈ s, P i x) (by simp) ?_ ?_ ?_
  · intro s t hst ht
    exact ht.mono fun _ h x hx => h x (hst hx)
  · intro s t hs ht
    exact (hs.and ht).mono fun _ h x hx => hx.elim (h.1 x) (h.2 x)
  intro x hx
  obtain ⟨A,hA,B,hB,h⟩ := eventually_prod_iff.mp (hp x hx)
  exact ⟨{y | B y},hB,hA.mono fun _ hi _ hy => h hi hy⟩

variable {e k a : ℝ} (ha : 2*k^2 < a)

abbrev flow (k : ℝ) := (plane.semigroup k).realOperator

theorem commute (t : ℝ) (x : H) :
    continuumR ha (flow k t x) = flow k t (continuumR ha x) := by
  let S := plane.semigroup k
  have hmem := S.resolvent_mem_domain (plane.growth k) a ha x
  let u : S.domain := ⟨continuumR ha x,hmem⟩
  have hh : a • (u : H) - S.generator ⟨u,u.property⟩ = x :=
    S.resolventRightInv (plane.growth k) a ha x
  have h := S.resolventLeftInv (plane.growth k) a ha
    ⟨S t.toNNReal u, S.map_mem_domain t.toNNReal u.property⟩
  change continuumR ha (a • S t.toNNReal (u : H) - S.generator _) = S t.toNNReal (u : H) at h
  rw [S.generator_map _ u,← map_smul,← map_sub,hh] at h
  exact h

theorem dense_resolved :
    DenseRange (fun x : (plane.semigroup k).domain => continuumR ha (x : H)) := by
  let S := plane.semigroup k
  have hd : DenseRange (continuumR ha) := by
    apply S.dense_domain.mono
    intro x hx
    exact ⟨_, S.resolventLeftInv (plane.growth k) a ha ⟨x,hx⟩⟩
  exact hd.comp S.dense_domain.denseRange_val (continuumR ha).continuous

def curve (e k a : ℝ) (x : H) (t : ℝ) := resolvent e k a (flow k t x)

def delta (e k : ℝ) (x : H) := (1/tick e) • (flow k (tick e) x - x)

def residual (e k a : ℝ) (x : H) (t : ℝ) :=
  (a • curve e k a x t - flow k t x) - curve e k a (delta e k x) t

theorem resolver_identity (x : (plane.semigroup k).domain) (s : ℝ) :
    (a • continuumR ha (flow k s x) - flow k s x) -
      continuumR ha (flow k s ((plane.semigroup k).generator ⟨x,x.property⟩)) = 0 := by
  let S := plane.semigroup k
  have hr : a • continuumR ha (x : H) - (x : H) = continuumR ha (S.generator ⟨x,x.property⟩) := by
    have hl : continuumR ha (a • (x : H) - S.generator ⟨x,x.property⟩) = (x : H) :=
      continuumR_recovers ha ((plane.generator k).mem_graph ⟨x,x.property⟩)
    rw [map_sub,ContinuousLinearMap.map_smul_of_tower] at hl
    rw [sub_eq_iff_eq_add] at hl
    rw [hl,add_sub_cancel_left]
  rw [commute,commute,← map_smul,← map_sub,hr,sub_self]

theorem flow_tendsto {ι : Type*} {l : Filter ι} {t : ι → ℝ} {s : ℝ}
    (k : ℝ) (ht : Tendsto t l (𝓝 s)) {f : ι → H} {x : H} (hf : Tendsto f l (𝓝 x)) :
    Tendsto (fun i => flow k (t i) (f i)) l (𝓝 (flow k s x)) :=
  by
    have h := ((plane.semigroup k).continuous_realOperator_uncurry.tendsto (s,x)).comp
      (ht.prodMk_nhds hf)
    simpa only [Function.comp_def,flow] using h

theorem residual_limit (x : (plane.semigroup k).domain) {ι : Type*} {l : Filter ι}
    {ε t : ι → ℝ} {s : ℝ} (he : Tendsto ε l (𝓝[>] 0)) (ht : Tendsto t l (𝓝 s))
    (ha : 2*k^2 < a) :
    Tendsto (fun i => residual (ε i) k a x (t i)) l (𝓝 0) := by
  let S := plane.semigroup k
  have hd : Tendsto (fun i => delta (ε i) k x) l (𝓝 (S.generator ⟨x,x.property⟩)) :=
    (S.generator_tendsto x).comp (tick_limit.comp he)
  have h1 : Tendsto (fun i => flow k (t i) x) l (𝓝 (flow k s x)) :=
    (S.continuous_realOperator_apply x).continuousAt.tendsto.comp ht
  have h2 : Tendsto (fun i => flow k (t i) (delta (ε i) k x)) l
      (𝓝 (flow k s (S.generator ⟨x,x.property⟩))) :=
    flow_tendsto k ht hd
  have h := (((resolvent_variable ha he h1).const_smul a).sub h1).sub (resolvent_variable ha he h2)
  exact (resolver_identity ha x s) ▸ h

theorem residual_small (ha : 2*k^2 < a) (x : (plane.semigroup k).domain)
    (T : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ e in 𝓝[>] 0, ∀ t ∈ Icc 0 T, ‖residual e k a x t‖ ≤ δ := by
  apply compact_eventually isCompact_Icc
  intro t _
  have h := residual_limit x (tendsto_fst (g := 𝓝[Icc 0 T] t))
    (tendsto_snd.mono_right nhdsWithin_le_nhds) ha
  simpa only [dist_zero_right] using (Metric.tendsto_nhds.mp h δ hδ).mono fun _ h => h.le

theorem Small.residual_eq (h : Small e k a) (x : H) {t : ℝ} (ht : 0 ≤ t) :
    step e k (curve e k a x t) - curve e k a x (t+tick e) =
      tick e • residual e k a x t := by
  have hs := h.solve (flow k t x)
  rw [sub_eq_iff_eq_add] at hs
  have hh : a • curve e k a x t - flow k t x = difference e k (curve e k a x t) :=
    sub_eq_iff_eq_add'.mpr hs
  rw [residual,hh,difference_apply,smul_sub,smul_inv_smul₀ (tick_pos h.pos).ne']
  simp only [delta,curve,flow,StronglyContinuousSemigroup.realOperator_add _ _ _ ht (tick_pos h.pos).le,
    ContinuousLinearMap.comp_apply, map_smul,map_sub,ContinuousLinearMap.map_smul_of_tower,one_div]
  rw [smul_inv_smul₀ (tick_pos h.pos).ne']
  abel

end KPZJT.Mesh
