import KPZJT.Proofs.NoiseSpace
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

variable {T : ℝ} {s t r : U} {X Y : H T} {V Z : D T}

theorem Adapt.indep (hx : Adapt r X) (k : ℕ) (hr : r ≤ s) (hst : s ≤ t) :
    IndepFun (fun ω => X ω) (inc k s t) (noiseLaw T) := by
  obtain ⟨f,hf,he⟩ := hx.rep
  exact (past_indep T hf k hr hst).congr he.symm EventuallyEq.rfl

theorem Adapt.mul_inc (hx : Adapt s X) (k : ℕ) (hst : s ≤ t) :
    MemLp (fun ω => X ω * inc k s t ω) 2 (noiseLaw T) :=
  indep_mem_two (Lp.memLp X) (inc_mem T k s t) (hx.indep k le_rfl hst)

def tick (k : ℕ) (s t : U) (X : H T) : H T := by
  classical
  exact if h : Adapt s X ∧ s ≤ t then (h.1.mul_inc k h.2).toLp _ else 0

theorem tick_ae (hx : Adapt s X) (k : ℕ) (hst : s ≤ t) :
    tick k s t X =ᵐ[noiseLaw T] fun ω => X ω * inc k s t ω := by
  rw [tick,dite_eq_left (And.intro hx hst)]
  exact MemLp.coeFn_toLp _

theorem tick_norm (hx : Adapt s X) (k : ℕ) (hst : s ≤ t) :
    ‖tick k s t X‖ = ‖X‖ * lpNorm (inc k s t) 2 (noiseLaw T) := by
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (tick_ae hx k hst),toReal_eLpNorm,toReal_eLpNorm]
  exact indep_norm_two (Lp.memLp X) (inc_mem T k s t) (hx.indep k le_rfl hst)

theorem tick_sq (hT : 0 ≤ T) (hx : Adapt s X) (k : ℕ) (hst : s ≤ t) :
    ‖tick k s t X‖^2 = ‖X‖^2 * (T*((t:ℝ)-s)) := by
  rw [tick_norm hx k hst,mul_pow,lp_gaussian_sq (inc_law hT k hst),variance,
    Real.coe_toNNReal _ (mul_nonneg hT (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hst)))]

theorem tick_sub (hx : Adapt s X) (hy : Adapt s Y) (k : ℕ) (hst : s ≤ t) :
    tick k s t (X-Y) = tick k s t X - tick k s t Y := by
  apply Lp.ext
  filter_upwards [tick_ae (hx.sub hy) k hst,tick_ae hx k hst,tick_ae hy k hst,Lp.coeFn_sub X Y,
    Lp.coeFn_sub (tick k s t X) (tick k s t Y)] with ω h h1 h2 h3 h4
  simp only [h,h4,h3,Pi.sub_apply,h1,h2,sub_mul]

theorem tick_cont (hx : Adapt s X) {W : ℕ → H T} (hw : ∀ n, Adapt s (W n))
    (ht : Tendsto W atTop (𝓝 X)) (k : ℕ) (hst : s ≤ t) :
    Tendsto (fun n => tick k s t (W n)) atTop (𝓝 (tick k s t X)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at ht ⊢
  simp_rw [← tick_sub (hw _) hx _ hst,tick_norm ((hw _).sub hx) _ hst]
  simpa using ht.mul_const (lpNorm (inc k s t) 2 (noiseLaw T))

def kick (k : ℕ) (s t : U) (V : D T) : D T := (boost • tick k s t V.1,tick k s t V.2)

theorem simple_kick (hv : V ∈ simple T s) (k : ℕ) (hst : s < t) :
    kick k s t V ∈ simple T t := by
  obtain ⟨hX,hY⟩ := chaos_adapt ((simple T s).le_topologicalClosure hv)
  obtain ⟨S,f,g,h,hf,hg⟩ := hv
  let R := insert (k,s) (insert (k,t) S)
  have hr : Poly R s f g := h.mono le_rfl fun _ hp _ => Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem hp)
  refine ⟨R,_,_,Poly.step (k := k) (by simp [R]) (by simp [R]) hst le_rfl hr,?_,?_⟩
  · exact (Lp.coeFn_smul boost (tick k s t V.1)).trans
      (((tick_ae hX k hst.le).trans (hf.mul EventuallyEq.rfl)).const_smul _)
  exact (tick_ae hY k hst.le).trans (hg.mul EventuallyEq.rfl)

theorem chaos_kick (hv : V ∈ chaos T s) (k : ℕ) (hst : s ≤ t) :
    kick k s t V ∈ chaos T t := by
  rcases hst.eq_or_lt with rfl|hst
  · have h (X : H T) (hx : Adapt s X) : tick k s s X = 0 := by
      apply Lp.ext
      filter_upwards [tick_ae hx k le_rfl,Lp.coeFn_zero ℝ 2 (noiseLaw T)] with ω he h0
      simp [he,inc]
    rw [kick,h _ (chaos_adapt hv).1,h _ (chaos_adapt hv).2,smul_zero]
    exact (chaos T s).zero_mem
  obtain ⟨W,hW,hlim⟩ := chaos_seq hv
  have ha (n : ℕ) := chaos_adapt ((simple T s).le_topologicalClosure (hW n))
  obtain ⟨hx,hy⟩ := chaos_adapt hv
  have h1 := tick_cont hx (W := fun n => (W n).1) (fun n => (ha n).1) hlim.fst_nhds k hst.le
  have h2 := tick_cont hy (W := fun n => (W n).2) (fun n => (ha n).2) hlim.snd_nhds k hst.le
  exact mem_closure_iff_seq_limit.mpr ⟨fun n => kick k s t (W n),
    fun n => simple_kick (hW n) k hst,(h1.const_smul boost).prodMk_nhds h2⟩

end KPZJT.Robin
