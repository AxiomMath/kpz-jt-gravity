import KPZJT.Proofs.NoiseEquation
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace KPZJT.Robin


variable {L T : ℝ} {r : U}

theorem modeSum_ae (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (f : Profile) (hr : 0 < (r:ℝ))
    (x : U) (k n : ℕ) :
    approx k r ((packet hL a b (solve hL a b hT f).property r x).lo.coeff k) n =ᵐ[noiseLaw T]
      modeSum L a b T (process hL a b hT f) r x k n := by
  let F := (packet hL a b (solve hL a b hT f).property r x).lo
  let g (j : ℕ) := tick k (grid r n j) (grid r n (j+1)) (F.coeff k (grid r n j))
  have hh (j) (hj : j ∈ Finset.range n) : g j =ᵐ[noiseLaw T] fun ω =>
      component L a b T (process hL a b hT f) r x k (grid r n j) ω *
        inc k (grid r n j) (grid r n (j+1)) ω := by
    have ht : Adapt (grid r n j) (F.coeff k (grid r n j)) :=
      F.timed k _ (grid_le _ (Finset.mem_range.mp hj).le)
    exact (tick_ae ht k (grid_next ..)).trans
      ((component_ae hL a b hT f r x k _ (grid_lt hr hj)).mul EventuallyEq.rfl)
  refine (Lp.coeFn_finsetSum (Finset.range n) g).trans ?_
  filter_upwards [(eventually_all_finset (Finset.range n)).mpr hh] with ω hω
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl hω

theorem process_equation (hL : 0 < L) (a b : ℝ) (hT : 0 < T) (f : Profile) :
    Equation L a b T f (process hL a b hT f) := by
  refine ⟨process_meas ..,process_adapt hL a b hT f,process_zero ..,fun r x hr => ?_⟩
  let Z := solve hL a b hT f
  let F := packet hL a b Z.property r x
  refine ⟨fun k ω => F.lo.out k ω,fun k => ?_,?_⟩
  · exact (meanSquare (approx_limit hT.le k (F.lo.cont k) (F.lo.timed k))).congr
      (modeSum_ae hL a b hT f hr x k) EventuallyEq.rfl
  have hs := F.snd hT.le (packet_summable hL a b hT Z.property r x)
  refine (meanSquare hs.tendsto_sum_nat).congr (fun n => ?_) ?_
  · refine (Lp.coeFn_finsetSum (Finset.range n) F.lo.out).trans ?_
    filter_upwards with ω
    rw [Finset.sum_apply]
  have he : evalField hL a b hT f (r,x) = (diag T (start L a b T f (r,x))).2 + F.total.2 :=
    congrArg Prod.snd (solve_point hL a b hT f (r,x))
  have hp := process_ae hL a b hT f r x
  rw [he] at hp
  filter_upwards [hp,diag_ae T (start L a b T f (r,x)),
    Lp.coeFn_add (diag T (start L a b T f (r,x))).2 F.total.2] with ω hω hd ha
  simp only [hω,ha,Pi.add_apply,hd,add_sub_cancel_left]

end KPZJT.Robin
