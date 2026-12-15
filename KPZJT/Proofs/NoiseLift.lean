import KPZJT.Proofs.NoiseContinuous
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin

open TopologicalSpace

variable {T : ℝ}

theorem sq_int (X Y : H T) :
    Integrable (fun ω => (X ω - Y ω)^2) (noiseLaw T) ∧
    (∫ ω, (X ω-Y ω)^2 ∂noiseLaw T) = dist X Y ^2 := by
  have h : MemLp (fun ω => X ω - Y ω) 2 (noiseLaw T) :=
    (Lp.memLp _).ae_eq (Lp.coeFn_sub X Y)
  refine ⟨even_int (by decide : 2 ≠ 0) even_two (by simpa using h),?_⟩
  rw [dist_eq_norm_sub,Lp.norm_def,eLpNorm_congr_ae (Lp.coeFn_sub X Y),toReal_eLpNorm]
  exact (lp_sq h.aestronglyMeasurable).symm

theorem fast_ae {X : ℕ → H T} {Y : H T} (h : ∀ n, dist Y (X n) ≤ (1/2:ℝ)^n) :
    ∀ᵐ ω ∂noiseLaw T, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω)) := by
  have hs : Summable (fun n => ∫ ω, (X n ω-Y ω)^2 ∂noiseLaw T) := by
    simp_rw [(sq_int _ _).2]
    refine (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).of_nonneg_of_le
      (fun n => sq_nonneg _) (fun n => ?_)
    rw [dist_comm]
    exact (pow_le_pow_left₀ dist_nonneg (h n) 2).trans
      (pow_le_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (by decide))
  have ha := (Net.series (f := fun n ω => (X n ω-Y ω)^2) (fun _ _ => sq_nonneg _)
    (fun n => (sq_int _ _).1) hs).1
  filter_upwards [ha] with ω hw
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Real.sqrt_zero,Real.sqrt_sq_eq_abs,Real.dist_eq] using hw.tendsto_atTop_zero.sqrt

theorem joint_lift {G : Profile → H T} (hG : Continuous G) :
    ∃ F : Profile → Ω → ℝ, Measurable (Function.uncurry F) ∧
      ∀ f, F f =ᵐ[noiseLaw T] G f := by
  let d := denseSeq Profile
  have he (n : ℕ) (f : Profile) : ∃ i, dist (G f) (G (d i)) < (1/2:ℝ)^n := by
    have h := hG.continuousAt (x := f)
    obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp h _ (by positivity : 0 < (1/2:ℝ)^n)
    obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq Profile) f δ hδ
    exact ⟨i,by rw [dist_comm]; exact h ((dist_comm ..).trans_lt hi)⟩
  let i n f := Nat.find (he n f)
  have hm (n) : Measurable (i n) := measurable_find (he n)
    (fun j => (isOpen_lt (hG.dist continuous_const) continuous_const).measurableSet)
  let W (z : ℕ × Ω) := G (d z.1) z.2
  have hw : Measurable W := measurable_from_prod_countable_right fun j =>
    (Lp.stronglyMeasurable (G (d j))).measurable
  let V n (z : Profile × Ω) := W (i n z.1,z.2)
  have hv (n) : Measurable (V n) := hw.comp (((hm n).comp measurable_fst).prodMk measurable_snd)
  refine ⟨fun f ω => limsup (fun n => V n (f,ω)) atTop,Measurable.limsup hv,fun f => ?_⟩
  exact (fast_ae (X := fun n => G (d (i n f))) (Y := G f)
    (fun n => (Nat.find_spec (he n f)).le)).mono fun _ h => h.limsup_eq

section
variable (B : Type) [TopologicalSpace B] [CompactSpace B] [T2Space B]
    [SecondCountableTopology B] [Nonempty B]

def inspect (f : C(B,ℝ)) (n : ℕ) := f (denseSeq B n)

theorem inspect_emb : MeasurableEmbedding (inspect B) := by
  apply Measurable.measurableEmbedding (Measurable.of_eval fun n =>
    ContinuousMap.measurable_eval (denseSeq B n))
  intro f g h
  exact DFunLike.ext' ((denseRange_denseSeq B).equalizer f.continuous g.continuous h)

theorem continuous_ae_eq {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ}
    {f g : Λ → C(B,ℝ)} (h : ∀ b, (fun ω => f ω b) =ᵐ[μ] fun ω => g ω b) :
    f =ᵐ[μ] g := by
  filter_upwards [ae_all_iff.mpr (fun n => h (denseSeq B n))] with ω hω
  exact (inspect_emb B).injective (funext hω)

end

theorem path_adapt {Z : Ω → Profile} {s : U}
    (h : ∀ x, ∃ f, Measurable[noisePast s] f ∧ (fun ω => Z ω x) =ᵐ[noiseLaw T] f) :
    ∃ f : Ω → Profile, Measurable[noisePast s] f ∧ Z =ᵐ[noiseLaw T] f := by
  choose V hV he using h
  let g (ω : Ω) (n : ℕ) := V (denseSeq U n) ω
  have hm : Measurable[noisePast s] g := @Measurable.of_eval Ω ℕ (fun _ => ℝ) (noisePast s) _ g fun n => hV (denseSeq U n)
  refine ⟨(inspect_emb U).invFun ∘ g,(inspect_emb U).measurable_invFun.comp hm,?_⟩
  filter_upwards [ae_all_iff.mpr (fun n => he (denseSeq U n))] with ω hω
  rw [Function.comp_apply,show g ω = inspect U (Z ω) from (funext hω).symm,
    (inspect_emb U).leftInverse_invFun _]

end KPZJT.Robin
